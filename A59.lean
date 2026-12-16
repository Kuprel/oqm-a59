import A59.Witness
import A59.Formula

/-!
# Counterexample to Open Quantum Problems A59

At depth one we use the exact energy formula (56)-(57) of arXiv:2612.19258v1,
specialized to ξ(t) = t^q/q. The limit, global maximization and strict reversal
are all theorems. The terminal statement has no hypotheses.
-/

noncomputable section
namespace A59
open Real Filter Topology

theorem nu_limit {q : ℕ} (hq : 0 < q) (γ β : ℝ) :
    Tendsto (fun n => nu q n γ β) atTop (𝓝 (thermo q γ β)) := by
  simp only [nu_eq_energy]; exact thermodynamic_limit hq γ β

/-- Infinite-size energy, defined as a limit of the same finite formula. -/
def nuOne (q : ℕ) (γ β : ℝ) : ℝ :=
  limUnder atTop (fun n => nu q n γ β)

theorem nuOne_eq {q : ℕ} (hq : 0 < q) (γ β : ℝ) : nuOne q γ β = thermo q γ β :=
  (nu_limit hq γ β).limUnder_eq

theorem nuOne_limit {q : ℕ} (hq : 0 < q) (γ β : ℝ) :
    Tendsto (fun n => nu q n γ β) atTop (𝓝 (nuOne q γ β)) := by
  rw [nuOne_eq hq]; exact nu_limit hq γ β

lemma separation {q n : ℕ} (hQ : (q:ℝ) = 1000000000000)
    (hN : (n:ℝ) = 15400000) (he : Even q) :
    ∃ γ β : ℝ, 0 < nuOne q γ β ∧
      (∀ γ' β' : ℝ, nuOne q γ' β' ≤ nuOne q γ β) ∧
      101 / 100 * nuOne q γ β < nu q n γ β := by
  have hq' : (0:ℝ) < q := by linarith
  have hq : 0 < q := by exact_mod_cast hq'
  obtain ⟨b,u,hb,hu,hc,hm⟩ := exists_best hq
  have ht : (q:ℝ) * u ≤ π/2 := by
    rw [← (cap_facts hq).2.2]
    exact mul_le_mul_of_nonneg_left hc hq'.le
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < q * u by positivity) (by linarith [pi_pos])
  obtain ⟨h1,h2⟩ := stationary hq hb hs hm
  obtain ⟨bl,bh⟩ := b_bounds hQ hb hu hc h1 h2
  obtain ⟨γ,β,hγ,hbγ,hx,hx',hstat,htp,hts⟩ := realize hq hb hu hc h1
  obtain ⟨xl,xh⟩ := mixer_bounds hQ bl bh hx hx' hstat
  refine ⟨γ,β,?_,?_,?_⟩
  · rw [nuOne_eq hq]; exact htp
  · intro γ' β'
    rw [nuOne_eq hq, nuOne_eq hq]
    apply le_of_mul_le_mul_left _ hq'
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (mul_pos hq' htp).le).mp
    rw [sq_abs, thermo_polar hq, hts]
    exact hm _ _ (by positivity)
  · have hupp : (q:ℝ) * thermo q γ β < 2 * γ * 0.981 := by
      apply (sq_lt_sq₀ (mul_pos hq' htp).le (by positivity)).mp
      rw [hts, mul_pow, mul_pow, show (2:ℝ)^2 = 4 by norm_num, hbγ]
      exact score_upper bl bh h1
    have hlo := finite_lower hQ hN he hγ (hbγ.trans_lt bh) xl xh
    rw [nuOne_eq hq, nu_eq_energy]
    apply lt_of_mul_lt_mul_left _ hq'.le
    linarith only [hupp, hlo, hγ]

/-- A59, counterexample alternative. One fixed pair of globally optimal angles
beats its own thermodynamic energy by more than one percent. -/
theorem counterexample :
    ∃ γ β : ℝ, 0 < nuOne 1000000000000 γ β ∧
      (∀ γ' β' : ℝ, nuOne 1000000000000 γ' β' ≤ nuOne 1000000000000 γ β) ∧
      101 / 100 * nuOne 1000000000000 γ β < nu 1000000000000 15400000 γ β :=
  separation (by norm_num) (by norm_num) (by rw [Nat.even_iff])

/-- The universal inequality in the depth-one branch of A59 is false. -/
theorem refutation :
    ¬ (∀ q : ℕ, 3 ≤ q → ∀ γ β : ℝ,
        (∀ γ' β' : ℝ, nuOne q γ' β' ≤ nuOne q γ β) →
        ∀ n : ℕ, 1 ≤ n → nu q n γ β ≤ nuOne q γ β) := by
  intro h
  obtain ⟨γ,β,hpos,hmax,hgap⟩ := counterexample
  have hle := h 1000000000000 (by decide) γ β hmax 15400000 (by decide)
  exact (not_lt_of_ge hle) (lt_trans
    (lt_mul_of_one_lt_left hpos (show (1:ℝ) < 101/100 by norm_num)) hgap)

end A59

#print axioms A59.nuOne_limit
#print axioms A59.counterexample
#print axioms A59.refutation
