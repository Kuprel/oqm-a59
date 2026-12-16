import A59.Maximum

noncomputable section
namespace A59
open Real Set Filter Topology

/-- The two first-order equations follow from global optimality over real angles. -/
lemma stationary {q : ℕ} (hq : 0 < q) {b u : ℝ} (hb : 0 < b)
    (ht : 0 < sin (q * u))
    (hm : ∀ c v : ℝ, 0 ≤ c → score q c v ≤ score q b u) :
    D b u = b * q * exp b * sin u ^ 2 ∧
    D b u * cos (q * u) = (exp b - 1) * sin u * cos u * sin (q * u) := by
  have hden := D_pos b u
  have hn := (pow_pos hden q).ne'
  have hn' := (sq_pos_of_pos (pow_pos hden q)).ne'
  constructor
  · have hloc : IsLocalMax (fun c => score q c u) b :=
      (show IsMaxOn (fun c => score q c u) (Ioi 0) b from
        fun c hc => hm c u (le_of_lt hc)).isLocalMax (Ioi_mem_nhds hb)
    have hd : HasDerivAt (fun c => D c u) (exp b * sin u ^ 2) b :=
      (((hasDerivAt_exp b).sub_const 1).mul_const _).const_add 1
    have hz := hloc.hasDerivAt_eq_zero (((hasDerivAt_id' b).mul_const (sin (q * u)^2)).fun_div
      (hd.fun_pow q) hn)
    have he := (div_eq_zero_iff.mp hz).resolve_right hn'
    rw [← pow_sub_one_mul hq.ne' (D b u)] at he
    apply mul_left_cancel₀ (show sin (q * u)^2 * D b u^(q-1) ≠ 0 by positivity)
    linear_combination he
  · have hloc : IsLocalMax (score q b) u :=
      Eventually.of_forall (fun v => hm b v hb.le)
    have hd : HasDerivAt (D b) ((exp b - 1) * (2 * sin u * cos u)) u := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using! (((hasDerivAt_sin u).fun_pow 2).const_mul (exp b - 1)).const_add 1
    have ha := ((((hasDerivAt_id' u).const_mul (q:ℝ)).sin).fun_pow 2).const_mul b
    have hz := hloc.hasDerivAt_eq_zero (ha.fun_div (hd.fun_pow q) hn)
    have he := (div_eq_zero_iff.mp hz).resolve_right hn'
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at he
    rw [← pow_sub_one_mul hq.ne' (D b u)] at he
    apply mul_left_cancel₀
      (show 2 * b * q * sin (q * u) * D b u^(q-1) ≠ 0 by positivity)
    linear_combination he

end A59
