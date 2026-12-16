import A59.Model

/-! Compact reduction of the optimization over two unrestricted real angles. -/
noncomputable section
namespace A59
open Real Set

def D (b u : ℝ) : ℝ := 1 + (exp b - 1) * sin u ^ 2

lemma D_alt (b u : ℝ) : D b u = cos u ^ 2 + exp b * sin u ^ 2 := by
  unfold D
  linarith [sin_sq_add_cos_sq u]

lemma D_pos (b u : ℝ) : 0 < D b u := by
  rw [D_alt]
  by_cases h : sin u = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    nlinarith [sin_sq_add_cos_sq u]
  positivity

lemma D_one {b : ℝ} (hb : 0 ≤ b) (u : ℝ) : 1 ≤ D b u :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hb)) (sq_nonneg _))

/-- Square of q times the thermodynamic objective in polar coordinates. -/
def score (q : ℕ) (b u : ℝ) := b * sin (q * u) ^ 2 / D b u ^ q

def cap (q : ℕ) : ℝ := π / 2 / q

lemma cap_facts {q : ℕ} (hq : 0 < q) :
    0 < cap q ∧ cap q ≤ π / 2 ∧ (q:ℝ) * cap q = π / 2 := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold cap
  exact ⟨by positivity, div_le_self pi_div_two_pos.le hq1, mul_div_cancel₀ _ (by positivity)⟩

lemma multiple_sine (q : ℕ) (u : ℝ) : |sin (q * u)| ≤ q * |sin u| := by
  induction q with
  | zero => simp
  | succ q h =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

lemma sin_shift (x : ℝ) (m : ℤ) : sin (x - m * π) ^ 2 = sin x ^ 2 := by
  rw [sin_sq_eq_half_sub, sin_sq_eq_half_sub, show 2 * (x - (m:ℝ) * π) =
    2 * x - m * (2 * π) by ring, cos_sub_int_mul_two_pi]

lemma reduce_angle {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    ∃ v ∈ Icc 0 (cap q), score q b u ≤ score q b v := by
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos u (-(π/2))
  rw [zsmul_eq_mul] at hm
  let v := u - m * π
  have h : |v| ≤ π / 2 := abs_le.mpr ⟨hm.1, by unfold v; linarith [hm.2]⟩
  have hv : score q b u = score q b |v| := by
    have e1 : sin v ^ 2 = sin u ^ 2 := sin_shift u m
    have e2 : sin (q * v) ^ 2 = sin (q * u) ^ 2 := by
      rw [show (q:ℝ) * v = q * u - ((q:ℤ) * m : ℤ) * π by unfold v; push_cast; ring,
        sin_shift]
    rcases le_total 0 v with h' | h'
    · simp only [score, D, abs_of_nonneg h', e1, e2]
    · simp only [score, D, abs_of_nonpos h', mul_neg, sin_neg, neg_sq, e1, e2]
  rw [hv]
  rcases le_total |v| (cap q) with h' | h'
  · exact ⟨_, ⟨abs_nonneg _, h'⟩, le_rfl⟩
  obtain ⟨hc, hc', hcq⟩ := cap_facts hq
  refine ⟨_, ⟨hc.le, le_rfl⟩, ?_⟩
  have hD : D b (cap q) ≤ D b |v| := by
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h h'
    have hs' := sin_nonneg_of_nonneg_of_le_pi hc.le (by linarith)
    have he := one_le_exp_iff.mpr hb
    unfold D
    gcongr
  unfold score
  rw [hcq, sin_pi_div_two, one_pow, mul_one]
  exact div_le_div₀ hb (mul_le_of_le_one_right hb (sin_sq_le_one _))
    (pow_pos (D_pos _ _) _) (pow_le_pow_left₀ (D_pos _ _).le hD q)

lemma tail_bound {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    score q b u ≤ 4 * (q:ℝ)^2 / b := by
  have h : sin (q * u) ^ 2 ≤ (q:ℝ)^2 * sin u ^ 2 := by
    simpa only [mul_pow, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (multiple_sine q u) 2
  have he : b^2 ≤ 4 * exp b := by
    have e : exp b = exp (b/2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    rw [e]
    nlinarith [add_one_le_exp (b/2), exp_pos (b/2)]
  have hd : exp b * sin u ^ 2 ≤ D b u ^ q := by
    refine le_trans ?_ (le_self_pow₀ (D_one hb.le u) hq.ne')
    rw [D_alt]; exact le_add_of_nonneg_left (sq_nonneg _)
  unfold score
  rw [div_le_div_iff₀ (pow_pos (D_pos _ _) _) hb]
  calc
    _ = b^2 * sin (q * u)^2 := by ring
    _ ≤ (4 * exp b) * ((q:ℝ)^2 * sin u ^ 2) := by gcongr
    _ = 4 * (q:ℝ)^2 * (exp b * sin u ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- A global maximizer with positive b and phase in the first quarter-wave. -/
theorem exists_best {q : ℕ} (hq : 0 < q) :
    ∃ b u : ℝ, 0 < b ∧ 0 < u ∧ u ≤ cap q ∧
      ∀ c v : ℝ, 0 ≤ c → score q c v ≤ score q b u := by
  obtain ⟨hc, _, hcq⟩ := cap_facts hq
  let y := score q 1 (cap q)
  have hy : 0 < y := by
    unfold y score
    rw [hcq, sin_pi_div_two]; exact div_pos (by norm_num) (pow_pos (D_pos _ _) _)
  let R := 1 + 4 * (q:ℝ)^2 / y
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  let K := Icc (0:ℝ) R ×ˢ Icc 0 (cap q)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hw : ((1:ℝ), cap q) ∈ K := ⟨⟨zero_le_one, hr⟩, hc.le, le_rfl⟩
  have hcont : Continuous (fun p : ℝ × ℝ => score q p.1 p.2) := by
    unfold score
    exact Continuous.div (by fun_prop) (by unfold D; fun_prop)
      (fun p => (pow_pos (D_pos _ _) _).ne')
  obtain ⟨⟨b,u⟩, hu, hmax⟩ := hk.exists_isMaxOn ⟨_, hw⟩ hcont.continuousOn
  have hm : y ≤ score q b u := hmax hw
  have hp := hy.trans_le hm
  have hb : 0 < b := lt_of_le_of_ne hu.1.1 (by
    intro h; change (0:ℝ) = b at h; rw [← h] at hp; simp [score] at hp)
  have h0 : 0 < u := lt_of_le_of_ne hu.2.1 (by
    intro h; change (0:ℝ) = u at h; rw [← h] at hp; simp [score] at hp)
  refine ⟨b, u, hb, h0, hu.2.2, ?_⟩
  intro c v hcp
  rcases le_total c R with hcR | hcR
  · obtain ⟨w, hw', hle⟩ := reduce_angle hq hcp v
    exact hle.trans (hmax (show (c,w) ∈ K from ⟨⟨hcp,hcR⟩,hw'⟩))
  have hcp' : 0 < c := by linarith
  refine (tail_bound hq hcp' v).trans (le_trans ?_ hm)
  rw [div_le_iff₀ hcp', mul_comm y]
  apply (div_le_iff₀ hy).mp
  unfold R at hcR
  linarith

end A59
