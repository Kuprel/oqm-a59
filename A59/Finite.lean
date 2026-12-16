import A59.Limit

/-! Bounds valid without computing the enormous sums at the witness. -/
noncomputable section

namespace A59
open Real

lemma walk_mono {n : ℕ} (hn : 0 < n) {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, f i ≤ g i) (k i : ℕ) (hi : i ≤ n) :
    walk n f k i ≤ walk n g k i := by
  induction k generalizing i with
  | zero => exact h i hi
  | succ k ih =>
    rw [walk, walk]
    apply add_le_add
    · rcases hi.eq_or_lt with h' | h'
      · subst i
        simp [div_self (show (n:ℝ) ≠ 0 by positivity)]
      apply mul_le_mul_of_nonneg_left (ih (i+1) h')
      exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hi))
    · exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (by positivity)

/-- Second moment of the imbalance of odd and even occupation numbers. -/
lemma quadratic_walk {n : ℕ} (hn : 0 < n) (a b : ℝ) (k i : ℕ) :
    walk n (fun j => a - b * ((n:ℝ) - 2 * j)^2) k i =
    a - b * (n + (1 - 4 / (n:ℝ))^k * (((n:ℝ) - 2 * i)^2 - n)) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  induction k generalizing i with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk, ih, ih, pow_succ _ k]
    generalize (1 - 4 / (n:ℝ))^k = r
    cases i with
    | zero => simp only [Nat.cast_zero, Nat.cast_one, Nat.zero_add, Nat.zero_sub]; field_simp; ring
    | succ j =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      field_simp
      ring

lemma damp_error {q n d : ℕ} (hq : Even q) (hn : 0 < n) (hd : d ≤ n) (γ : ℝ) :
    |1 - damp q n γ d| ≤ γ^2 / q * (n:ℝ) := by
  let r := 1 - 2 * (d:ℝ) / n
  have hr : |r| ≤ 1 := by
    have h : 2 * (d:ℝ) / n ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
      gcongr
    unfold r
    exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ 2 * (d:ℝ) / n by positivity]⟩
  have hr1 : r^q ≤ 1 := (le_abs_self _).trans (by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hr)
  let t := γ^2 / q * (n:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have hdamp : damp q n γ d = exp (t * (r^q - 1)) := by
    unfold damp r t; rw [mul_assoc]
  rw [hdamp, abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos ht (by linarith))))]
  change _ ≤ t
  nlinarith [add_one_le_exp (t * (r^q - 1)), mul_nonneg ht (hq.pow_nonneg r)]

lemma raw_moment (x : ℝ) (j : ℕ) :
    (moment (fun _ => 1) x j).im = sin (j * x) := by
  have hu : (fun _ : ℕ => (1:ℝ)) = fun d => (1:ℝ)^d := by ext; simp
  rw [hu, moment_geom, one_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.cos_add_sin_mul_I_pow]
  simp [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_cos]

lemma moment_error {q n j : ℕ} (hq : Even q) (hn : 0 < n) (hj : j ≤ n)
    (γ x : ℝ) (hx : 0 ≤ x) :
    sin (j * x) - (moment (damp q n γ) x j).im ≤ exp (n * x) * (γ^2 / q * (n:ℝ)) := by
  rw [← raw_moment, ← Complex.sub_im]
  refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ?_)
  unfold moment
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (|sin x| + |cos x|)^j * (γ^2 / q * (n:ℝ)) := by
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro d hd
      rw [← mul_sub, ← Complex.ofReal_sub]
      simp only [norm_mul, norm_pow, Complex.norm_I, mul_one, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (damp_error hq hn (by have := Finset.mem_range.mp hd; omega) γ) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : |sin x| + |cos x| ≤ exp x := by
        have ha := abs_sin_le_abs (x := x)
        rw [abs_of_nonneg hx] at ha
        exact (add_le_add ha (abs_cos_le_one x)).trans (add_one_le_exp x)
      refine (pow_le_pow_left₀ (by positivity) h j).trans ?_
      rw [← exp_nat_mul, exp_le_exp]
      gcongr

end A59
