import A59.Model

noncomputable section

namespace A59
open Real Filter Topology

lemma damp_tendsto {q : ℕ} (hq : 0 < q) (γ : ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => damp q n γ d) atTop (𝓝 (exp (-(2 * γ^2)) ^ d)) := by
  have hd : HasDerivAt (fun t : ℝ => (1 - 2 * (d:ℝ) * t)^q) (q * (-(2 * (d:ℝ)))) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul (2 * (d:ℝ))).const_sub 1).pow q
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE 0)
  have hs := hd.tendsto_slope_zero.comp ht
  simp only [Function.comp_def, inv_inv, zero_add, mul_zero, sub_zero, one_pow, smul_eq_mul] at hs
  have he := (Real.continuous_exp.tendsto _).comp (hs.const_mul (γ^2 / q))
  rw [← exp_nat_mul, show (d:ℝ) * -(2 * γ^2) =
        (γ^2 / q) * (q * -(2 * (d:ℝ))) by
          have : (q:ℝ) ≠ 0 := by positivity
          field_simp]
  simpa only [damp, div_eq_mul_inv, Function.comp_def] using he

lemma moment_geom (r x : ℝ) (j : ℕ) :
    moment (fun d => r^d) x j =
      ((cos x:ℂ) + ((r * sin x:ℝ):ℂ) * Complex.I) ^ j := by
  unfold moment
  rw [add_comm (cos x : ℂ), add_pow]
  apply Finset.sum_congr rfl
  intro d _
  rw [Complex.ofReal_pow, Complex.ofReal_mul, mul_assoc (r:ℂ), mul_pow (r:ℂ)]
  ring

lemma moment_tendsto {q : ℕ} (hq : 0 < q) (γ x : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => moment (damp q n γ) x j) atTop (𝓝 (z γ x ^ j)) := by
  unfold z
  rw [← moment_geom]
  unfold moment
  apply tendsto_finsetSum
  intro i _
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (damp_tendsto hq γ i)).const_mul _

lemma walk_tendsto {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) (k i : ℕ) :
    Tendsto (fun n => walk n (f n) k i) atTop (𝓝 (g (i+k))) := by
  induction k generalizing i with
  | zero => simpa [walk] using h i
  | succ k ih =>
    have ht : Tendsto (fun n : ℕ => (i:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ha := ((ht.const_sub 1).mul (ih (i+1))).add (ht.mul (ih (i-1)))
    simpa [walk, show i + 1 + k = i + (k+1) by omega] using ha

theorem thermodynamic_limit {q : ℕ} (hq : 0 < q) (γ β : ℝ) :
    Tendsto (fun n => energy q n γ β) atTop (𝓝 (thermo q γ β)) := by
  have h : ∀ i, Tendsto (fun n => (moment (damp q n γ) (2 * β) i).im)
      atTop (𝓝 (z γ (2 * β) ^ i).im) :=
    fun i => Complex.continuous_im.continuousAt.tendsto.comp (moment_tendsto hq γ _ i)
  simpa only [Nat.zero_add, energy, thermo] using
    (walk_tendsto h q 0).const_mul (2 * γ / q)

end A59
