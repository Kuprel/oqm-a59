import A59.Stationary

/-! Exact rational enclosures for optimal parameters at q = 10^12. -/
noncomputable section
namespace A59
open Real

lemma exp_int_bounds : exp 23 < 10000000000 ∧ 60000000000 < exp 25 ∧
    1000 < exp 23 ∧ exp 4 < 60 := by
  have h₁ : 2.7 < exp 1 := by linarith [exp_one_gt_d9]
  have h₂ : exp 1 < 2.72 := by linarith [exp_one_lt_d9]
  have aux (k : ℕ) : (2.7:ℝ)^k ≤ exp k ∧ exp k ≤ (2.72:ℝ)^k := by
    simpa only [← exp_nat_mul, mul_one] using
      And.intro (pow_le_pow_left₀ (by norm_num) h₁.le k)
        (pow_le_pow_left₀ (exp_pos 1).le h₂.le k)
  have h := aux 23
  have i := aux 25
  have j := aux 4
  norm_num at h i j
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma phase_bound {q : ℕ} (hq : 0 < q) {b u : ℝ} (hb : 0 < b)
    (hu : 0 < u) (hc : u ≤ cap q)
    (h1 : D b u = b * q * exp b * sin u ^ 2)
    (h2 : D b u * cos (q * u) = (exp b - 1) * sin u * cos u * sin (q * u)) :
    b * cos (q * u) ≤ 1 := by
  have hu' := hc.trans (cap_facts hq).2.1
  have ht : q * u ≤ π / 2 := by
    rw [← (cap_facts hq).2.2]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hs := sin_pos_of_pos_of_lt_pi hu (by linarith [pi_pos])
  have hst := sin_pos_of_pos_of_lt_pi (show 0 < q * u by positivity) (by linarith [pi_pos])
  have hco := cos_nonneg_of_mem_Icc (x := u) ⟨by linarith [pi_pos], hu'⟩
  have he : 0 ≤ exp b - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr hb.le)
  have hmul := multiple_sine q u
  rw [abs_of_pos hs, abs_of_pos hst] at hmul
  apply le_of_mul_le_mul_left _ (show 0 < q * exp b * sin u ^ 2 by positivity)
  calc
    _ = D b u * cos (q * u) := by rw [h1]; ring
    _ = _ := h2
    _ ≤ exp b * sin u * 1 * (q * sin u) := by
      have := cos_le_one u
      gcongr
      linarith
    _ = _ := by ring

lemma b_bounds {q : ℕ} (hQ : (q:ℝ) = 1000000000000) {b u : ℝ} (hb : 0 < b)
    (hu : 0 < u) (hc : u ≤ cap q)
    (h1 : D b u = b * q * exp b * sin u ^ 2)
    (h2 : D b u * cos (q * u) = (exp b - 1) * sin u * cos u * sin (q * u)) :
    23 < b ∧ b < 25 := by
  have hq : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have ht : q * u ≤ π / 2 := by
    rw [← (cap_facts hq).2.2]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hs := sin_pos_of_pos_of_lt_pi hu (by linarith [(cap_facts hq).2.1, pi_pos])
  have hst := sin_pos_of_pos_of_lt_pi (show 0 < q * u by positivity) (by linarith [pi_pos])
  have hco := cos_nonneg_of_mem_Icc (x := q * u) ⟨by linarith [pi_pos, show 0 < q*u by positivity], ht⟩
  obtain ⟨e23,e25,_⟩ := exp_int_bounds
  constructor
  · by_contra! he
    have hsu : sin u ≤ 2 / 1000000000000 := by
      rw [hQ] at ht
      linarith [pi_lt_d2, sin_le hu.le]
    have hd := D_one hb.le u
    rw [h1,hQ] at hd
    have hlt : b * 1000000000000 * exp b * sin u ^ 2 ≤
        23 * 1000000000000 * 10000000000 * (2 / 1000000000000 : ℝ)^2 := by
      have := (exp_le_exp.mpr he).trans e23.le
      gcongr
    linarith
  · by_contra! he
    have hc' : cos (q * u) ≤ 1/25 := by
      nlinarith [phase_bound hq hb hu hc h1 h2]
    have hmul := multiple_sine q u
    rw [abs_of_pos hs, abs_of_pos hst] at hmul
    have hs' : 9/10 ≤ (q * sin u)^2 := by
      nlinarith [sin_sq_add_cos_sq (q*u), pow_le_pow_left₀ hco hc' 2,
        pow_le_pow_left₀ hst.le hmul 2]
    have hs'' : 9/10 / (1000000000000:ℝ)^2 ≤ sin u ^ 2 := by
      rw [hQ] at hs'
      linarith
    have he' := e25.le.trans (exp_le_exp.mpr he)
    have hle : (25 * 1000000000000 - 1) * 60000000000 *
        (9/10 / (1000000000000:ℝ)^2) ≤ (b * 1000000000000 - 1) * exp b * sin u^2 := by
      have : 0 ≤ b * 1000000000000 - 1 := by linarith
      gcongr
    rw [D_alt, hQ] at h1
    linarith [cos_sq_le_one u]

lemma score_upper {q : ℕ} {b u : ℝ} (bl : 23 < b) (bh : b < 25)
    (h1 : D b u = b * q * exp b * sin u ^ 2) :
    score q b u < b * 0.981 ^ 2 := by
  have hb : 0 < b := by linarith
  have he := exp_int_bounds.2.2.1.trans (exp_lt_exp.mpr bl)
  have h0 : 0 ≤ exp b - 1 := by linarith
  have h1' := D_one hb.le u
  rw [h1] at h1'
  have h2 : 0.999 ≤ 25 * (q * ((exp b - 1) * sin u ^ 2)) := by
    calc
      _ ≤ 0.999 * (b * q * exp b * sin u ^ 2) := by linarith
      _ = b * q * (0.999 * exp b) * sin u ^ 2 := by ring
      _ ≤ 25 * q * (exp b - 1) * sin u ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hd : 1.03996 ≤ D b u ^ q := by
    refine le_trans ?_ (one_add_mul_le_pow
      (a := (exp b - 1) * sin u ^ 2) (by linarith [mul_nonneg h0 (sq_nonneg (sin u))]) q)
    linarith
  rw [score, div_lt_iff₀ (pow_pos (D_pos _ _) _), mul_assoc b]
  apply mul_lt_mul_of_pos_left _ hb
  linarith [sin_sq_le_one (q*u)]

end A59
