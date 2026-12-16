import A59.Model

/-!
# Literal depth-one formula and its backward evaluation

Equations (56) and (57) in Khan et al., arXiv:2612.19258v1, with one pure
spin order. Here w = 1/n and ξ(t) = t^q/q. The j = -1 term vanishes.
The formalization starts at these exact disorder-averaged formulas.
-/
noncomputable section
namespace A59
open Real

/-- Forward coefficients P_{k,j}(w) from (57). -/
def P (w : ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k+1, j =>
    (if j = 0 then 0 else (1 - ((j:ℝ)-1)*w) * P w k (j-1)) +
    ((j:ℝ)+1)*w * P w k (j+1)

/-- M_j(w) in the pure model. -/
def Mj (q : ℕ) (γ β w : ℝ) (j : ℕ) : ℂ :=
  ∑ d ∈ Finset.range (j+1), (j.choose d : ℂ) * (cos (2*β) : ℂ)^(j-d) *
    (-Complex.I * (sin (2*β) : ℂ))^d *
    (exp (-(γ^2 / w) * (1 / (q:ℝ) - (1 - 2 * (d:ℝ) * w)^q / q)) : ℝ)

/-- M(w) in (57), with the unique nonzero coefficient ς_q² = 1/q. -/
def M (q : ℕ) (γ β w : ℝ) : ℂ :=
  (↑(1 / (q:ℝ)) : ℂ) * ∑ j ∈ Finset.range (q+1), Mj q γ β w j * (P w q j : ℂ)

/-- Exact disorder-averaged depth-one energy density (56). -/
def nu (q n : ℕ) (γ β : ℝ) : ℝ :=
  -2 * γ * (M q γ β (1 / n)).im

lemma P_support (w : ℝ) (k j : ℕ) (h : k < j) : P w k j = 0 := by
  induction k generalizing j with
  | zero => simp [P, h.ne']
  | succ k ih =>
    rw [P, ih (j-1) (by omega), ih (j+1) (by omega)]
    simp

lemma P_step (n k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k+1+1), P (1/n) (k+1) j * f j =
    ∑ i ∈ Finset.range (k+1), P (1/n) k i *
      ((1 - (i:ℝ)/n) * f (i+1) + (i:ℝ)/n * f (i-1)) := by
  simp only [P, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.succ_sub_one, zero_mul, add_zero, Nat.cast_succ]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · have he : ∑ i ∈ Finset.range (k+1+1+1),
        P (1/n) k i * ((i:ℝ)/n * f (i-1)) =
        ∑ i ∈ Finset.range (k+1), P (1/n) k i * ((i:ℝ)/n * f (i-1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, P_support _ k (k+1) (by omega),
        P_support _ k (k+1+1) (by omega), zero_mul, zero_mul, add_zero, add_zero]
    rw [← he, Finset.sum_range_succ' _ (k+1+1)]
    simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero, Nat.cast_succ,
      Nat.succ_sub_one]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma walk_shift (n k i : ℕ) (f : ℕ → ℝ) :
    walk n f (k+1) i = walk n (fun j =>
      (1 - (j:ℝ)/n) * f (j+1) + (j:ℝ)/n * f (j-1)) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    conv => rhs; rw [walk]
    rw [walk, ih, ih]

lemma P_eval (n k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k+1), P (1/n) k j * f j = walk n f k 0 := by
  induction k generalizing f with
  | zero => simp [P,walk]
  | succ k ih => rw [P_step, ih, walk_shift]

lemma Mj_eq (q n : ℕ) (γ β : ℝ) (j : ℕ) :
    Mj q γ β (1/n) j = (starRingEnd ℂ) (moment (damp q n γ) (2*β) j) := by
  rw [Mj, moment, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have he : -(γ^2 / (1/(n:ℝ))) * (1 / (q:ℝ) - (1 - 2 * (d:ℝ) * (1/n))^q / q) =
      γ^2 / q * ((n:ℝ) * ((1 - 2 * (d:ℝ) / n)^q - 1)) := by
    simp only [div_eq_mul_inv, one_mul, inv_inv]; ring
  simp only [he, damp, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  ring

/-- The signed forward sum is exactly the function used in the analysis. -/
theorem nu_eq_energy (q n : ℕ) (γ β : ℝ) : nu q n γ β = energy q n γ β := by
  rw [nu, M, Complex.im_ofReal_mul, Complex.im_sum, energy, ← P_eval]
  simp only [Mj_eq, mul_comm _ (↑(P _ _ _) : ℂ), Complex.im_ofReal_mul,
    Complex.conj_im, mul_neg, Finset.sum_neg_distrib]
  ring

end A59
