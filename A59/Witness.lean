import A59.Bounds
import A59.Finite
import A59.Polar

noncomputable section
namespace A59
open Real

lemma mixer_bounds {q : ℕ} (hQ : (q:ℝ) = 1000000000000) {b x : ℝ}
    (bl : 23 < b) (bh : b < 25) (hx : 0 < x) (hp : x ≤ π/2)
    (he : b * q * sin x^2 = 1) :
    1 / 5000000 < x ∧ x < 1 / 4790000 := by
  rw [hQ] at he
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have h1 : 1/5000000 < sin x := by
    apply (sq_lt_sq₀ (by norm_num) hs.le).mp
    nlinarith [mul_lt_mul_of_pos_right bh (sq_pos_of_pos hs)]
  have h2 : sin x < 1/4795000 := by
    apply (sq_lt_sq₀ hs.le (by norm_num)).mp
    nlinarith [mul_lt_mul_of_pos_right bl (sq_pos_of_pos hs)]
  have h3 : x < 1/1000000 := by
    have h := mul_le_sin hx.le hp
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h
    nlinarith [mul_lt_mul_of_pos_right pi_lt_d2 hs]
  have h4 := pow_le_pow_left₀ hx.le h3.le 3
  exact ⟨h1.trans (sin_lt hx), by linarith [sin_gt_sub_cube hx]⟩

lemma walk_decay {q n : ℕ} (hQ : (q:ℝ) = 1000000000000) (hN : (n:ℝ) = 15400000) :
    (1 - 4/(n:ℝ))^q ≤ 1/(n:ℝ) := by
  have he : 15400000 < exp 46 := by
    rw [show (46:ℝ) = 23 + 23 by norm_num, exp_add]
    have h : 2.7^23 ≤ exp 23 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
        (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 23
      rw [← exp_nat_mul] at h
      norm_num at h ⊢
      exact h
    norm_num at h
    nlinarith
  calc
    _ ≤ exp (-(4/n))^q := by
      apply pow_le_pow_left₀ (by rw [hN]; norm_num)
      linarith [add_one_le_exp (-(4/(n:ℝ)))]
    _ = exp (-(q * (4/n))) := by rw [← exp_nat_mul, mul_neg]
    _ ≤ _ := by
      have h : (n:ℝ) ≤ exp (q * (4/n)) := by
        rw [hN, hQ]; exact he.le.trans (exp_le_exp.mpr (by norm_num))
      rw [exp_neg, one_div]
      exact inv_anti₀ (by rw [hN]; norm_num) h

lemma single_lower {q n : ℕ} (hQ : (q:ℝ) = 1000000000000) (hN : (n:ℝ) = 15400000)
    (he : Even q) (hn : 0 < n) {γ x : ℝ} (hg : 4 * γ^2 < 25)
    (xl : 1/5000000 < x) (xh : x < 1/4790000) (j : ℕ) (hj : j ≤ n) :
    0.9925 - (1/4790000:ℝ)^2 / 4 * (n - 2 * (j:ℝ))^2 ≤
      (moment (damp q n γ) x j).im := by
  have hx : 0 < x := by linarith
  have herr : exp (n * x) * (γ^2 / q * (n:ℝ)) ≤ 0.005775 := by
    have hexp := (exp_le_exp.mpr (show n*x ≤ 4 by rw [hN]; linarith)).trans
      exp_int_bounds.2.2.2.le
    refine le_trans (mul_le_mul_of_nonneg_right hexp (by positivity)) ?_
    rw [hQ,hN]; linarith
  have he' := (moment_error he hn hj γ x hx.le).trans herr
  have hphase : (n*x/2 - π/2)^2 ≤ 0.04^2 := by
    rw [hN]
    apply sq_le_sq' <;> linarith [pi_gt_d2,pi_lt_d2]
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le xh.le 2)
    (sq_nonneg ((n:ℝ) - 2*j))
  have hs := one_sub_sq_div_two_le_cos (x := j*x - π/2)
  rw [cos_sub_pi_div_two] at hs
  linarith only [he', hs, hv, hphase,
    sq_nonneg (n*x/2 - π/2 + x/2 * (n - 2*(j:ℝ)))]

lemma finite_lower {q n : ℕ} (hQ : (q:ℝ) = 1000000000000) (hN : (n:ℝ) = 15400000)
    (he : Even q) {γ β : ℝ} (hg : 0 < γ) (hg' : 4 * γ^2 < 25)
    (xl : 1/5000000 < 2 * β) (xh : 2 * β < 1/4790000) :
    2 * γ * 0.992 < q * energy q n γ β := by
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hq : (q:ℝ) ≠ 0 := by linarith
  rw [energy, ← mul_assoc, mul_div_cancel₀ _ hq]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine lt_of_lt_of_le ?_ (walk_mono hn (single_lower hQ hN he hn hg' xl xh) q 0 (Nat.zero_le _))
  rw [quadratic_walk hn]
  have hd := walk_decay hQ hN
  generalize (1 - 4 / (n:ℝ))^q = a at *
  rw [hN] at hd ⊢
  rw [Nat.cast_zero]
  linarith

end A59
