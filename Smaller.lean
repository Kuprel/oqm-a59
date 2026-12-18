import A59

/-!
# A smaller depth-one witness for A59

The numerical scan reported by jpbruneton in issue #142 suggested this parameter pair.
https://github.com/jpbruneton/open_quantum_problems/issues/142#issuecomment-7814372387

The reviewed proof at 4978282 supplies the exact energy, the limit and the global
optimization. This separate extension keeps the leading Gaussian damping and bounds
only the remainder. In units of 2γ / q, the finite energy exceeds 0.94703 and the limit
is below 0.94325. All decimal bounds in the proof denote exact real numbers.
-/

noncomputable section
namespace A59.Smaller
open Real

private lemma exp_bounds :
    2000 < exp 8 ∧ exp 8.7 < 6500 ∧ 7600 < exp 8.94 := by
  have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 8
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182)
    (show 2.7182 ≤ exp 1 by linarith [exp_one_gt_d9]) 9
  have hhi := pow_le_pow_left₀ (exp_pos 1).le
    (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) 9
  rw [← exp_nat_mul] at h8 hlo hhi
  norm_num at h8 hlo hhi
  refine ⟨by linarith, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (add_one_le_exp 0.3) (exp_pos 8.7).le
    rw [← exp_add, show (8.7 : ℝ) + 0.3 = 9 by norm_num] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-0.06)) (exp_pos 9).le
    rw [← exp_add, show (9 : ℝ) + -0.06 = 8.94 by norm_num] at h
    linarith

private lemma phase_lower {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hc : cos t ≤ δ - δ^3 / 6) : π / 2 - δ < t := by
  by_contra! h
  have hs := sin_le_sin_of_le_of_le_pi_div_two (show -(π / 2) ≤ δ by linarith [pi_pos])
    (show π / 2 - t ≤ π / 2 by linarith) (show δ ≤ π / 2 - t by linarith)
  rw [sin_pi_div_two_sub] at hs
  linarith [sin_gt_sub_cube hδ]

/-- Enclose the optimal damping and give a lower bound on the cosine of its phase. -/
private lemma optimum {q : ℕ} (hQ : (q : ℝ) = 150000)
    {b u : ℝ} (hb : 0 < b) (hu : 0 < u) (hc : u ≤ cap q)
    (h1 : D b u = b * q * exp b * sin u ^ 2)
    (h2 : D b u * cos (q * u) = (exp b - 1) * sin u * cos u * sin (q * u)) :
    8.7 < b ∧ b < 8.94 ∧ 0.073 ≤ cos (q * u) := by
  have hq' : (0 : ℝ) < q := by linarith
  have hq : 0 < q := by exact_mod_cast hq'
  have ht : q * u ≤ π / 2 := by
    rw [← (cap_facts hq).2.2]
    exact mul_le_mul_of_nonneg_left hc hq'.le
  have ht0 : 0 < q * u := by positivity
  have hu' : u < 0.000011 := by rw [hQ] at ht; linarith [pi_lt_d4]
  have hs := sin_pos_of_pos_of_lt_pi hu (by linarith [pi_gt_d2])
  have hc0 := cos_nonneg_of_mem_Icc (x := q * u) ⟨by linarith [pi_pos], ht⟩
  have hc1 : 0.9999 ≤ cos u := by
    linarith [one_sub_sq_div_two_le_cos (x := u), pow_le_pow_left₀ hu.le hu'.le 2]
  have hy0 : 0 < q * sin u := by positivity
  have hy1 : q * sin u ≤ q * u := mul_le_mul_of_nonneg_left (sin_le hu.le) hq'.le
  have hy2 : q * u - 0.000001 ≤ q * sin u := by
    rw [hQ]
    linarith [sin_gt_sub_cube hu, pow_le_pow_left₀ hu.le hu'.le 3]
  obtain ⟨e8, e87, e894⟩ := exp_bounds
  have bl : 8.7 < b := by
    by_contra! h
    have he := (exp_le_exp.mpr h).trans e87.le
    have hsu : sin u ≤ 1.571 / 150000 := by rw [hQ] at hy1 ht; linarith [pi_lt_d4]
    have hd := D_one hb.le u
    rw [h1, hQ] at hd
    have hh : b * 150000 * exp b * sin u ^ 2 ≤
        8.7 * 150000 * 6500 * (1.571 / 150000 : ℝ) ^ 2 := by gcongr
    linarith
  have he : 2000 < exp b := e8.trans (exp_lt_exp.mpr (by linarith))
  have he' : 0.999 ≤ 1 - exp (-b) := by
    rw [exp_neg, ← one_div]
    have h : 1 / exp b ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) he.le
    linarith
  -- Eliminate D from the two stationarity equations.
  have hp : b * (q * sin u) * cos (q * u) = (1 - exp (-b)) * cos u * sin (q * u) := by
    rw [h1] at h2
    apply mul_left_cancel₀ (show exp b * sin u ≠ 0 by positivity)
    rw [exp_neg]
    field_simp
    apply mul_left_cancel₀ hs.ne'
    linarith only [h2]
  have cp := phase_bound hq hb hu hc h1 h2
  have cl : cos (q * u) ≤ 0.115 := by nlinarith only [bl, cp, hc0]
  have hl := phase_lower ht0 (show (0 : ℝ) < 0.12 by norm_num) (by linarith)
  have hy : 1.45 ≤ q * sin u := by linarith [pi_gt_d4]
  have cs := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have cb : b * (q * sin u) * cos (q * u) ≤ 1 := by
    rw [hp]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 := by
        have : 0 ≤ 1 - exp (-b) := by linarith
        have : 0 ≤ cos u := by linarith
        gcongr <;> linarith [exp_pos (-b), cos_le_one u, sin_le_one (q * u)]
      _ = _ := by norm_num
  -- If b were larger, the phase would force q sin u ≥ 1.49,
  -- contradicting cos² u = (b q - 1) exp(b) sin² u.
  have bh : b < 8.94 := by
    by_contra! h
    have hy' := mul_le_mul h hy (by norm_num) hb.le
    have cc : cos (q * u) ≤ 0.078 := by
      linarith [mul_le_mul_of_nonneg_right hy' hc0]
    have hl' := phase_lower ht0 (show (0 : ℝ) < 0.08 by norm_num) (by linarith)
    have hsu : 1.49 / 150000 ≤ sin u := by rw [hQ] at hy2 hl'; linarith [pi_gt_d4]
    have hle : (8.94 * 150000 - 1) * 7600 * (1.49 / 150000 : ℝ)^2 ≤
        (b * 150000 - 1) * exp b * sin u ^ 2 := by
      have := e894.le.trans (exp_le_exp.mpr h)
      have : 0 ≤ b * 150000 - 1 := by linarith
      gcongr
    rw [D_alt, hQ] at h1
    linarith [cos_sq_le_one u]
  have st : 0.99 ≤ sin (q * u) := by
    nlinarith only [cs, sin_sq_add_cos_sq (q * u), pow_le_pow_left₀ hc0 cl 2]
  have hh : 0.999 * 0.9999 * 0.99 ≤ b * (q * sin u) * cos (q * u) := by
    rw [hp]
    gcongr
  have hupp (v : ℝ) (hv : q * sin u ≤ v) :
      0.999 * 0.9999 * 0.99 ≤ 8.94 * v * cos (q * u) := by
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul bh.le hv hy0.le (by norm_num)) hc0)
  have cl' : 0.069 ≤ cos (q * u) := by
    linarith [hupp 1.571 (by linarith [pi_lt_d4])]
  have cs' := sin_le (show 0 ≤ π / 2 - q * u by linarith)
  rw [sin_pi_div_two_sub] at cs'
  exact ⟨bl, bh, by linarith [hupp 1.502 (by linarith [pi_lt_d4])]⟩

/-- Use log D ≥ 1 − 1 / D and the stationarity equation to avoid raising a
rational number to the 150000th power. -/
private lemma limiting_upper {q : ℕ} (hq : 0 < q) {b u : ℝ}
    (bl : 8.7 < b) (bh : b < 8.94) (hc : 0.073 ≤ cos (q * u))
    (h1 : D b u = b * q * exp b * sin u ^ 2) :
    score q b u < b * 0.94325 ^ 2 := by
  have hb : 0 < b := by linarith
  have he := exp_bounds.1.trans (exp_lt_exp.mpr (show 8 < b by linarith))
  have hd := D_pos b u
  have hle : 0.11174 * D b u ≤ q * (D b u - 1) := by
    calc
      _ = 0.11174 * (b * q * exp b * sin u ^ 2) := by rw [h1]
      _ = q * (0.11174 * b * exp b) * sin u ^ 2 := by ring
      _ ≤ q * (exp b - 1) * sin u ^ 2 := by
        have := mul_le_mul_of_nonneg_right bh.le (exp_pos b).le
        gcongr
        linarith
      _ = _ := by unfold D; ring
  -- q log D ≥ q(1 − 1 / D) = (1 − exp(-b)) / b.
  have hl : 0.11174 ≤ q * log (D b u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hd)
      (show 0 ≤ (q : ℝ) by positivity))
    apply le_of_mul_le_mul_right _ hd
    rwa [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hd.ne']
  have hpow : 1.11798 ≤ D b u ^ q := by
    have h := exp_le_exp.mpr hl
    rw [exp_nat_mul, exp_log hd] at h
    linarith only [h, quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.11174 by norm_num)]
  rw [score, div_lt_iff₀ (pow_pos hd _), mul_assoc b]
  apply mul_lt_mul_of_pos_left _ hb
  linarith [sin_sq_add_cos_sq (q * u), pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.073) hc 2]

private lemma mixer {q : ℕ} (hQ : (q : ℝ) = 150000) {b x : ℝ}
    (bl : 8.7 < b) (bh : b < 8.94) (hx : 0 < x) (hp : x ≤ π / 2)
    (he : b * q * sin x^2 = 1) :
    0.0008635 < x ∧ x < 0.00088 := by
  rw [hQ] at he
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have h1 : 0.0008635 < sin x := by
    apply (sq_lt_sq₀ (by norm_num) hs.le).mp
    linarith [mul_lt_mul_of_pos_right bh (sq_pos_of_pos hs)]
  have h2 : sin x < 0.000879 := by
    apply (sq_lt_sq₀ hs.le (by norm_num)).mp
    linarith [mul_lt_mul_of_pos_right bl (sq_pos_of_pos hs)]
  have h3 : x < 0.002 := by
    have h := mul_le_sin hx.le hp
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h
    linarith [mul_lt_mul_of_pos_right pi_lt_d2 hs]
  exact ⟨h1.trans (sin_lt hx), by
    linarith [sin_gt_sub_cube hx, pow_le_pow_left₀ hx.le h3.le 3]⟩

private lemma decay {q : ℕ} (hQ : (q : ℝ) = 150000) {r : ℝ}
    (hr : |r| ≤ 1 - 2 / 3500) : |r ^ q| ≤ 0.000000001 := by
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_gt_two.le 30
  rw [← exp_nat_mul] at he
  norm_num at he
  rw [abs_pow]
  calc
    _ ≤ (exp (-(2 / 3500))) ^ q :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith [add_one_le_exp (-(2 / 3500))]) _
    _ ≤ exp (-30) := by rw [← exp_nat_mul, exp_le_exp, hQ]; norm_num
    _ ≤ _ := by rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]; linarith

/-- At every interior distance, the damping differs from exp(-a) by at most
10⁻⁹. The two endpoints will contribute only to the real part. -/
private lemma damping {q n d : ℕ} (hQ : (q : ℝ) = 150000) (hN : (n : ℝ) = 3500)
    (evenQ : Even q) (h0 : 0 < d) (hd : d < n) {γ : ℝ} (hg : 4 * γ^2 < 8.94) :
    |exp (-(γ^2 / q * n)) - damp q n γ d| ≤ 0.000000001 := by
  let r := 1 - 2 * (d : ℝ) / n
  let a := γ^2 / q * n
  have hr : |r| ≤ 1 - 2 / 3500 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h0
    have hd2 : (d : ℝ) + 1 ≤ n := by exact_mod_cast hd
    unfold r
    rw [hN] at hd2 ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hr' := (le_abs_self _).trans (decay hQ hr)
  have hr0 := evenQ.pow_nonneg r
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by unfold a; rw [hQ, hN]; linarith
  have haz : 0 ≤ a * r^q := mul_nonneg ha hr0
  have hsmall := mul_le_mul ha' hr' hr0 (by norm_num : (0 : ℝ) ≤ 1)
  have hdef : damp q n γ d = exp (a * (r^q - 1)) := by unfold a r damp; rw [mul_assoc]
  have hle : exp (a * (r^q - 1)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha (by linarith))
  rw [hdef, abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (show -a ≤ a * (r^q - 1)
    by linarith)))]
  have hex := mul_le_mul_of_nonneg_left (add_one_le_exp (-(a * r^q)))
    (exp_pos (a * (r^q - 1))).le
  rw [← exp_add, show a * (r^q - 1) + -(a * r^q) = -a by ring] at hex
  change -(exp (-a) - _) ≤ _
  linarith only [hex, hsmall, mul_le_mul_of_nonneg_right hle haz]

private lemma even_im {d : ℕ} (hd : Even d) (x : ℝ) (j : ℕ) :
    (((sin x : ℂ) * Complex.I)^d * (cos x : ℂ)^(j-d) * (j.choose d : ℂ)).im = 0 := by
  have h : (Complex.I ^ d).im = 0 := by
    obtain ⟨m, rfl⟩ := hd
    rw [← two_mul, pow_mul, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    Complex.im_mul_ofReal, Complex.im_mul_ofReal, Complex.im_ofReal_mul, h]
  ring

/-- Only odd powers contribute to the imaginary part. Since n is even, each
such term has 0 < d < n and satisfies the interior damping estimate. -/
private lemma moment_lower {q n j : ℕ} (hQ : (q : ℝ) = 150000) (hN : (n : ℝ) = 3500)
    (evenQ : Even q) (evenN : Even n) (hj : j ≤ n)
    {γ x : ℝ} (hg : 4 * γ^2 < 8.94) (hx : 0 < x) (hx' : x < 0.00088) :
    exp (-(γ^2 / q * n)) * sin (j * x) - (moment (damp q n γ) x j).im ≤ 0.000001 := by
  rw [← raw_moment]
  unfold moment
  rw [Complex.im_sum, Complex.im_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (|sin x| + |cos x|)^j * 0.000000001 := by
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro d hd
      simp only [Complex.im_mul_ofReal, mul_one]
      by_cases he : Even d
      · rw [even_im he, mul_zero, zero_mul, sub_zero]
        positivity
      have h0 : 0 < d := Nat.pos_of_ne_zero (fun h => he (h ▸ Even.zero))
      have hd' : d < n := lt_of_le_of_ne (le_trans (Nat.le_of_lt_succ
        (Finset.mem_range.mp hd)) hj) (fun h => he (h ▸ evenN))
      rw [mul_comm (exp _), ← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (damping hQ hN evenQ h0 hd' hg) (abs_nonneg _) (by positivity)
      refine (Complex.abs_im_le_norm _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_I, mul_one, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, le_refl]
    _ ≤ exp 4 * 0.000000001 := by
      have h : |sin x| + |cos x| ≤ exp x := by
        have ha := abs_sin_le_abs (x := x)
        rw [abs_of_pos hx] at ha
        exact (add_le_add ha (abs_cos_le_one x)).trans (add_one_le_exp x)
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      refine (pow_le_pow_left₀ (by positivity) h j).trans ?_
      rw [← exp_nat_mul, exp_le_exp]
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
      rw [hN] at hj'
      linarith [mul_le_mul_of_nonneg_right hj' hx.le]
    _ ≤ _ := by linarith [exp_int_bounds.2.2.2]

/-- Keep the linear term in the phase estimate. This avoids losing a factor
of two when bounding the square of the phase error. -/
private lemma linear_walk {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (c : ℝ) (k i : ℕ) :
    walk n (fun j => f j + c * ((n : ℝ) - 2 * j)) k i =
    walk n f k i + c * (1 - 2 / (n : ℝ))^k * ((n : ℝ) - 2 * i) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  induction k generalizing i with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk, walk, ih, ih, pow_succ _ k]
    generalize (1 - 2 / (n : ℝ))^k = r
    cases i with
    | zero => simp only [Nat.cast_zero, Nat.cast_one, Nat.zero_add, Nat.zero_sub]; field_simp; ring
    | succ j =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      field_simp
      ring

private lemma damping_lower {q n : ℕ} (hQ : (q : ℝ) = 150000) (hN : (n : ℝ) = 3500)
    {γ : ℝ} (hg : 4 * γ^2 < 8.94) : 0.9491 ≤ exp (-(γ^2 / q * n)) := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ -0.05215 / 16 + 1)
    (add_one_le_exp (-0.05215 / 16)) 16
  rw [← exp_nat_mul] at hp
  norm_num at hp
  refine le_trans ?_ (exp_le_exp.mpr (show -0.05215 ≤ -(γ^2 / q * n) by
    rw [hQ, hN]; linarith))
  linarith

/-- Write jx − π / 2 as (nx / 2 − π / 2) − (x / 2)(n − 2j). The cosine lower
bound gives a quadratic in the imbalance, including its linear term. -/
private lemma phase_estimate {h x : ℝ} (hl : 0.9491 ≤ h) (hh : h ≤ 1)
    (xl : 0.0008635 < x) (xh : x < 0.00088) (j : ℕ) :
    0.94739 - 0.00088^2 / 8 * (3500 - 2 * (j : ℝ))^2 +
      h * (3500 * x / 2 - π / 2) * x / 2 * (3500 - 2 * (j : ℝ)) ≤
    h * sin (j * x) - 0.000001 := by
  have hp : 0 ≤ h := by linarith
  have hx : 0 ≤ x := by linarith
  have hphase : (3500 * x / 2 - π / 2)^2 ≤ 0.06^2 := by
    apply sq_le_sq' <;> linarith [pi_gt_d4, pi_lt_d4]
  have hv : h * x^2 ≤ 0.00088^2 := by
    calc
      _ ≤ (1 : ℝ) * 0.00088^2 := by gcongr
      _ = _ := one_mul _
  have hs := one_sub_sq_div_two_le_cos (x := j * x - π / 2)
  rw [cos_sub_pi_div_two] at hs
  have hc := mul_le_mul hl (show 1 - 0.06^2 / 2 ≤ 1 - (3500 * x / 2 - π / 2)^2 / 2 by
    linarith) (by norm_num) hp
  linarith only [hc, mul_le_mul_of_nonneg_left hs hp,
    mul_le_mul_of_nonneg_right hv (sq_nonneg (3500 - 2 * (j : ℝ)))]

private lemma finite_lower {q n : ℕ} (hQ : (q : ℝ) = 150000) (hN : (n : ℝ) = 3500)
    (evenQ : Even q) (evenN : Even n) {γ β : ℝ} (hγ : 0 < γ) (hg : 4 * γ^2 < 8.94)
    (xl : 0.0008635 < 2 * β) (xh : 2 * β < 0.00088) :
    2 * γ * 0.94703 < q * energy q n γ β := by
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hq : (q : ℝ) ≠ 0 := by linarith
  let h := exp (-(γ^2 / q * n))
  let c := h * (3500 * (2 * β) / 2 - π / 2) * (2 * β) / 2
  have hl : 0.9491 ≤ h := damping_lower hQ hN hg
  have hh : h ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hcl : -1 ≤ c := by
    have hp : 0 ≤ h := by linarith
    have h1 : 3500 * (2 * β) / 2 - π / 2 ≥ -0.06 := by linarith [pi_lt_d4]
    have h2 : h * (3500 * (2 * β) / 2 - π / 2) ≥ -0.06 := by
      linarith [mul_le_mul_of_nonneg_left h1 hp]
    unfold c
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * β by linarith)]
  have hsingle (j : ℕ) (hj : j ≤ n) :
      0.94739 - 0.00088^2 / 8 * ((n : ℝ) - 2 * j)^2 + c * ((n : ℝ) - 2 * j) ≤
      (moment (damp q n γ) (2 * β) j).im := by
    have hm := moment_lower hQ hN evenQ evenN hj hg (by linarith) xh
    rw [hN]
    exact (phase_estimate hl hh xl xh j).trans (sub_le_comm.mp hm)
  rw [energy, ← mul_assoc, mul_div_cancel₀ _ hq]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine lt_of_lt_of_le ?_ (walk_mono hn hsingle q 0 (Nat.zero_le _))
  -- Average the linear and quadratic terms exactly before estimating the powers.
  rw [linear_walk hn, quadratic_walk hn, hN, Nat.cast_zero]
  have h2 := decay hQ (r := 1 - 2 / 3500) (by norm_num)
  have h4 := decay hQ (r := 1 - 4 / 3500) (by norm_num)
  have hlin := mul_le_mul_of_nonneg_right hcl (pow_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 - 2 / 3500) q)
  linarith only [hlin, (le_abs_self _).trans h2, (le_abs_self _).trans h4]

private lemma gap {q n : ℕ} (hQ : (q : ℝ) = 150000) (hN : (n : ℝ) = 3500)
    (evenQ : Even q) (evenN : Even n) :
    ∃ γ β : ℝ, 0 < nuOne q γ β ∧
      (∀ γ' β' : ℝ, nuOne q γ' β' ≤ nuOne q γ β) ∧
      251 / 250 * nuOne q γ β < nu q n γ β := by
  have hq' : (0 : ℝ) < q := by linarith
  have hq : 0 < q := by exact_mod_cast hq'
  obtain ⟨b, u, hb, hu, hc, hm⟩ := exists_best hq
  have ht : (q : ℝ) * u ≤ π / 2 := by
    rw [← (cap_facts hq).2.2]
    exact mul_le_mul_of_nonneg_left hc hq'.le
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < q * u by positivity) (by linarith [pi_pos])
  obtain ⟨h1, h2⟩ := stationary hq hb hs hm
  obtain ⟨bl, bh, hcos⟩ := optimum hQ hb hu hc h1 h2
  obtain ⟨γ, β, hγ, hbγ, hx, hx', hstat, htp, hts⟩ := realize hq hb hu hc h1
  obtain ⟨xl, xh⟩ := mixer hQ bl bh hx hx' hstat
  refine ⟨γ, β,?_,?_,?_⟩
  · rw [nuOne_eq hq]; exact htp
  · intro γ' β'
    rw [nuOne_eq hq, nuOne_eq hq]
    apply le_of_mul_le_mul_left _ hq'
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (mul_pos hq' htp).le).mp
    rw [sq_abs, thermo_polar hq, hts]
    exact hm _ _ (by positivity)
  · -- 0.94703 > (251 / 250) * 0.94325, with the same positive factor on both sides.
    have hupp : (q : ℝ) * thermo q γ β < 2 * γ * 0.94325 := by
      apply (sq_lt_sq₀ (mul_pos hq' htp).le (by positivity)).mp
      rw [hts, mul_pow, mul_pow, show (2 : ℝ)^2 = 4 by norm_num, hbγ]
      exact limiting_upper hq bl bh hcos h1
    have hlo := finite_lower hQ hN evenQ evenN hγ (hbγ.trans_lt bh) xl xh
    rw [nuOne_eq hq, nu_eq_energy]
    apply lt_of_mul_lt_mul_left _ hq'.le
    linarith only [hupp, hlo, hγ]

/-- The suggested smaller pair gives a gain exceeding 0.4% at a global
thermodynamic maximizer. No numerical angle is supplied as a hypothesis. -/
theorem counterexample :
    ∃ γ β : ℝ, 0 < nuOne 150000 γ β ∧
      (∀ γ' β' : ℝ, nuOne 150000 γ' β' ≤ nuOne 150000 γ β) ∧
      251 / 250 * nuOne 150000 γ β < nu 150000 3500 γ β :=
  gap (by norm_num) (by norm_num) (by rw [Nat.even_iff]) (by rw [Nat.even_iff])

#check A59.Smaller.counterexample
#print axioms A59.Smaller.counterexample

end A59.Smaller
