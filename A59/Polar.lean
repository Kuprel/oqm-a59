import A59.Maximum

noncomputable section
namespace A59
open Real Set

lemma polar_power (q : ℕ) {γ x r u : ℝ} (hc : r * cos u = cos x)
    (hs : r * sin u = exp (-(2 * γ^2)) * sin x) :
    (z γ x ^ q).im = r^q * sin (q * u) := by
  have hz : z γ x = (r:ℂ) * (Complex.cos u + Complex.sin u * Complex.I) := by
    rw [z, ← hc, ← hs, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [hz, mul_pow, Complex.cos_add_sin_mul_I_pow, ← Complex.ofReal_pow,
    Complex.im_ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

lemma thermo_square {q : ℕ} (hq : 0 < q) {γ β b r u : ℝ} (hb : 4 * γ^2 = b)
    (hc : r * cos u = cos (2 * β)) (hs : r * sin u = exp (-(2 * γ^2)) * sin (2 * β)) :
    ((q:ℝ) * thermo q γ β)^2 = score q b u := by
  have hD : D b u * r^2 = 1 := by
    rw [D_alt]
    calc
      _ = (r * cos u)^2 + exp b * (r * sin u)^2 := by ring
      _ = (cos (2 * β))^2 + (exp b * exp (-(2 * γ^2))^2) * sin (2 * β)^2 := by
        rw [hc, hs]; ring
      _ = 1 := by
        rw [sq (exp _), ← exp_add, ← exp_add, ← hb,
          show 4 * γ^2 + (-(2 * γ^2) + -(2 * γ^2)) = 0 by ring,
          exp_zero, one_mul, cos_sq_add_sin_sq]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  rw [thermo, polar_power q hc hs, score, ← mul_assoc, mul_div_cancel₀ _ hq',
    eq_div_iff (pow_pos (D_pos _ _) q).ne']
  calc
    _ = 4 * γ^2 * sin (q*u)^2 * (D b u * r^2)^q := by
      rw [mul_pow (D b u), ← pow_mul, mul_comm 2 q, pow_mul]; ring
    _ = _ := by rw [hD, one_pow, mul_one, hb]

lemma thermo_polar {q : ℕ} (hq : 0 < q) (γ β : ℝ) :
    ((q:ℝ) * thermo q γ β)^2 = score q (4 * γ^2) (z γ (2 * β)).arg := by
  apply thermo_square hq (r := ‖z γ (2 * β)‖) rfl
  · rw [Complex.norm_mul_cos_arg, z, Complex.add_re, Complex.mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]
  · rw [Complex.norm_mul_sin_arg, z, Complex.add_im, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add]

/-- Recover physical angles from an optimal polar pair. -/
lemma realize {q : ℕ} (hq : 0 < q) {b u : ℝ} (hb : 0 < b)
    (hu : 0 < u) (hc : u ≤ cap q) (h1 : D b u = b * q * exp b * sin u^2) :
    ∃ γ β : ℝ, 0 < γ ∧ 4 * γ^2 = b ∧ 0 < 2*β ∧ 2*β ≤ π/2 ∧
      b * q * sin (2*β)^2 = 1 ∧ 0 < thermo q γ β ∧
      ((q:ℝ) * thermo q γ β)^2 = score q b u := by
  let r := (√(D b u))⁻¹
  let γ := √b / 2
  let s := exp (b/2) * (r * sin u)
  let x := arcsin s
  have hu' := hc.trans (cap_facts hq).2.1
  have hs := sin_pos_of_pos_of_lt_pi hu (by linarith [pi_pos])
  have hcu := cos_nonneg_of_mem_Icc (x := u) ⟨by linarith [pi_pos], hu'⟩
  have hD := D_pos b u
  have hr : 0 < r := by unfold r; positivity
  have hg : 0 < γ := by unfold γ; positivity
  have hgb : 4 * γ^2 = b := by unfold γ; nlinarith [sq_sqrt hb.le]
  have hrD : D b u * r^2 = 1 := by
    unfold r
    rw [inv_pow, sq_sqrt hD.le, mul_inv_cancel₀ hD.ne']
  have hs0 : 0 < s := by unfold s; positivity
  have hs2 : s^2 = exp b * r^2 * sin u^2 := by
    unfold s
    rw [mul_pow, sq (exp _), ← exp_add, add_halves]; ring
  have hid : (r * cos u)^2 + s^2 = 1 := by
    rw [hs2]
    rw [D_alt] at hrD
    linarith
  have hx : sin x = s := sin_arcsin (by linarith)
    (by nlinarith [sq_nonneg (r * cos u)])
  have hx' : cos x = r * cos u := by
    rw [show x = arcsin s by rfl, cos_arcsin, show 1 - s^2 = (r * cos u)^2 by linarith,
      sqrt_sq (mul_nonneg hr.le hcu)]
  have hsy : r * sin u = exp (-(2 * γ^2)) * sin x := by
    rw [hx, show s = exp (b/2) * (r * sin u) by rfl, ← mul_assoc, ← exp_add,
      show -(2 * γ^2) + b/2 = 0 by linarith, exp_zero, one_mul]
  refine ⟨γ, x/2, hg, hgb, ?_⟩
  rw [mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨arcsin_pos.mpr hs0, arcsin_le_pi_div_two _, ?_, ?_, ?_⟩
  · rw [hx, hs2]; rw [h1] at hrD; linarith
  · have ht : (q:ℝ) * u ≤ π/2 := by
      rw [← (cap_facts hq).2.2]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    have ht' := sin_pos_of_pos_of_lt_pi (show 0 < q * u by positivity) (by linarith [pi_pos])
    unfold thermo
    rw [mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0), polar_power q hx'.symm hsy]
    positivity
  · apply thermo_square (r := r) hq hgb
    · rw [mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)]; exact hx'.symm
    · rw [mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)]; exact hsy

end A59
