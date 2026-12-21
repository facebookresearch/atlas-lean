/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPassEq
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Subroutine

@[expose] public section

/-! # SUBROUTINE's outer loop: progress and termination (Lemma 17)

Algorithm 2 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) repeats, while the potential is
positive: `v = max {v_i : Ψ(F_i) > 0}`, `∆ = min (∆*, Ψ(v))`, select `ū`, DIMINISH, and
`R(γ̄) = R(γ) + ∆`.
We track the **active set** `s` (buyers with positive potential `Ψ_i(v_i)`), so zero buyers are
eliminated rather than carried: a buyer that reaches potential `0` leaves `s`, and in the inner
pass it is literally the zero buyer (`innerCurveEq_retired`), whose virtual CDF is `1` on
`(0, ∞)` (`virtualCDF_zero_curve`), so dropping it changes no product of virtual CDFs at
`x > 0` (`prod_virtualCDF_active`).

* `outer_step`: one iteration over the active set with `v = v_k` the largest monopoly price:
  `∆ > 0`, the potential drops by exactly `∆`, the active set does not grow, and either
  `∆ = ∆*` or (short step) `∆ = Ψ(v) < ∆*`, buyer `k` retires and the active set shrinks.
  No buyer is assumed to have `v_i < ū`; the decrement is used only at `v_i ≤ v_k ≤ ū`.
* `outer_slack_next`: `R(γ̄) + Ψ̄(p) = R(γ) + Ψ(p)` on `(0, ū]` over the new active set, so
  the slack (33) carries to the next iteration on `(1, ū]`.
* `exists_terminates`: any iteration with these properties reaches potential `0` after
  `N ≤ Ψ₀/∆* + n` steps (finite iteration existence; from `iterations_le`), and
  `R_output_eq` gives `R(γ̂) = R(γ*) + Ψ₀`.
* `innerCurveEq_decrement`, `innerCurveEq_retired`: the curve-level inputs of `outer_step` from
  the checked inner pass (all three branches, `v_i ≤ ū`); `outer_step_curves` combines them.

Not proved here (prerequisites of the next iteration's state): that each new active curve
again satisfies the per-buyer state (concave, continuous, `r 0 = 0`, monopoly price `v_i`
unchanged with (C1) below it, linear odds `p/λ̄_i` on `(0, v_i]`, `F < 1` and strict decrease
of revenue on `(v_i, ū)`, slopes `≤ γ̄`); `ū ≤ γ̄`; the new shares from a fresh selection; and
the identification of the paper's `Ψ(F_i)` with `Ψ_i(v_i)`.
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

/-! ### Finite iteration existence -/

/-- **Termination.** If every step from a state of positive potential `T` keeps `T` and the
active count `c` from increasing, and either lowers `T` by `∆* > 0` or lowers `c`, then the
iteration reaches `T = 0`, first after `N ≤ T₀/∆* + c₀` steps. -/
theorem exists_terminates {S : Type*} (step : S → S) (T : S → ℝ) (c : S → ℕ) {D : ℝ}
    (hD : 0 < D) (hT : ∀ x, 0 ≤ T x)
    (hmono : ∀ x, 0 < T x → T (step x) ≤ T x ∧ c (step x) ≤ c x)
    (hprog : ∀ x, 0 < T x → T (step x) ≤ T x - D ∨ c (step x) < c x) (x0 : S) :
    ∃ N : ℕ, T (step^[N] x0) = 0 ∧ (∀ k < N, 0 < T (step^[k] x0)) ∧
      (N : ℝ) ≤ T x0 / D + c x0 := by
  have hbound : ∀ N : ℕ, (∀ k < N, 0 < T (step^[k] x0)) → (N : ℝ) ≤ T x0 / D + c x0 := by
    intro N hpos
    have h := iterations_le (f := fun k => T (step^[k] x0)) (c := fun k => c (step^[k] x0))
      (N := N) hD (hT _)
      (fun k hk => by
        simp only [Function.iterate_succ_apply']
        exact hmono _ (hpos k hk))
      (fun k hk => by
        simp only [Function.iterate_succ_apply']
        exact hprog _ (hpos k hk))
    simpa using h
  have hex : ∃ N, T (step^[N] x0) = 0 := by
    by_contra hne
    push Not at hne
    have hb := hbound (⌈T x0 / D⌉₊ + c x0 + 1) fun k _ =>
      lt_of_le_of_ne (hT _) (Ne.symm (hne k))
    push_cast at hb
    linarith [Nat.le_ceil (T x0 / D)]
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => ?_, hbound _ fun k hk => ?_⟩ <;>
    exact lt_of_le_of_ne (hT _) (Ne.symm (Nat.find_min hex hk))

/-! ### One outer iteration -/

/-- For a finite set `s`, `k ∈ s`, functions `Ψ i, Ψb i : ℝ → ℝ` and reals `v i, d i, ub, D,
Ds`, let the following hold for `i ∈ s`: `0 < Ψ i (v i)`, `0 < v i`, `v i ≤ v k`, `0 ≤ d i`, `Ψb
i p = Ψ i p - d i` for `p ∈ (0, ub]` when `0 < d i`, `Ψb i = Ψ i` when `d i = 0`, and `0 ≤ Ψ i
p` and `0 ≤ Ψb i p` for every `p > 0`. Let also `v k ≤ ub`, `0 < Ds`, `D = min Ds (∑ i ∈ s, Ψ i
(v k))` and `∑ i ∈ s, d i = D`. Then, with `s' = s.filter (fun i => 0 < Ψb i (v i))`: `0 < D`,
`∑ i ∈ s', Ψb i (v i) = ∑ i ∈ s, Ψ i (v i) - D` and `s'.card ≤ s.card`. Moreover, either `D =
Ds`, or `D < Ds`, `D = ∑ i ∈ s, Ψ i (v k)`, `Ψb k (v k) = 0` and `s'.card < s.card`. -/
theorem outer_step {ι : Type*} (s : Finset ι) {Ψ Ψb : ι → ℝ → ℝ} {v d : ι → ℝ} {k : ι}
    {ub D Ds : ℝ} (hk : k ∈ s) (hact : ∀ i ∈ s, 0 < Ψ i (v i))
    (hvpos : ∀ i ∈ s, 0 < v i) (hvmax : ∀ i ∈ s, v i ≤ v k) (hvkub : v k ≤ ub)
    (hDs : 0 < Ds) (hD : D = min Ds (∑ i ∈ s, Ψ i (v k)))
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hsum : ∑ i ∈ s, d i = D)
    (hdec : ∀ i ∈ s, 0 < d i → ∀ p ∈ Ioc 0 ub, Ψb i p = Ψ i p - d i)
    (hkeep : ∀ i ∈ s, d i = 0 → Ψb i = Ψ i)
    (hnn : ∀ i ∈ s, ∀ p, 0 < p → 0 ≤ Ψ i p) (hnnb : ∀ i ∈ s, ∀ p, 0 < p → 0 ≤ Ψb i p) :
    0 < D ∧
      ∑ i ∈ s.filter (fun i => 0 < Ψb i (v i)), Ψb i (v i) = ∑ i ∈ s, Ψ i (v i) - D ∧
      (s.filter fun i => 0 < Ψb i (v i)).card ≤ s.card ∧
      (D = Ds ∨ (D < Ds ∧ D = ∑ i ∈ s, Ψ i (v k) ∧ Ψb k (v k) = 0 ∧
        (s.filter fun i => 0 < Ψb i (v i)).card < s.card)) := by
  -- the decrement at every price in `(0, v_k]`
  have hat : ∀ i ∈ s, ∀ p ∈ Ioc 0 (v k), Ψb i p = Ψ i p - d i := by
    intro i hi p hp
    rcases eq_or_lt_of_le (hd0 i hi) with h | h
    · rw [hkeep i hi h.symm, ← h, sub_zero]
    · exact hdec i hi h p ⟨hp.1, hp.2.trans hvkub⟩
  have hvk0 := hvpos k hk
  have hpos_sum : 0 < ∑ i ∈ s, Ψ i (v k) :=
    (hact k hk).trans_le (Finset.single_le_sum (fun i hi => hnn i hi (v k) hvk0) hk)
  have hD0 : 0 < D := by rw [hD]; exact lt_min hDs hpos_sum
  -- dropping the buyers at potential `0`
  have hdrop : ∑ i ∈ s.filter (fun i => 0 < Ψb i (v i)), Ψb i (v i) =
      ∑ i ∈ s, Ψb i (v i) :=
    Finset.sum_filter_of_ne fun i hi hne =>
      lt_of_le_of_ne (hnnb i hi (v i) (hvpos i hi)) (Ne.symm hne)
  have hloss : ∑ i ∈ s, Ψb i (v i) = ∑ i ∈ s, Ψ i (v i) - D := by
    rw [← hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => hat i hi (v i) ⟨hvpos i hi, hvmax i hi⟩
  refine ⟨hD0, hdrop.trans hloss, Finset.card_filter_le _ _, ?_⟩
  by_cases hDeq : D = Ds
  · exact Or.inl hDeq
  · right
    have hDle : D ≤ Ds := by rw [hD]; exact min_le_left _ _
    have hDΨ : D = ∑ i ∈ s, Ψ i (v k) := by
      rcases min_choice Ds (∑ i ∈ s, Ψ i (v k)) with h | h
      · exact absurd (hD.trans h) hDeq
      · exact hD.trans h
    have h1 : ∑ i ∈ s, Ψb i (v k) = ∑ i ∈ s, (Ψ i (v k) - d i) :=
      Finset.sum_congr rfl fun i hi => hat i hi (v k) ⟨hvk0, le_rfl⟩
    have hzero : ∑ i ∈ s, Ψb i (v k) = 0 := by
      rw [h1, Finset.sum_sub_distrib, hsum, ← hDΨ, sub_self]
    have hk0 : Ψb k (v k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi => hnnb i hi (v k) hvk0).1 hzero k hk
    refine ⟨lt_of_le_of_ne hDle hDeq, hDΨ, hk0, Finset.card_lt_card ?_⟩
    exact Finset.filter_ssubset.2 ⟨k, hk, by rw [hk0]; exact lt_irrefl 0⟩

/-- **The slack carries.** Over the new active set, `R(γ̄) + Ψ̄(p) = R(γ) + Ψ(p)` on `(0, ū]`,
provided a buyer at potential `0` has potential `0` at every positive price (the zero buyer). -/
theorem outer_slack_next {ι : Type*} (s : Finset ι) {Ψ Ψb : ι → ℝ → ℝ} {v d : ι → ℝ}
    {ub D γ γ' : ℝ} (hR : R γ' = R γ + D)
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hsum : ∑ i ∈ s, d i = D)
    (hdec : ∀ i ∈ s, 0 < d i → ∀ p ∈ Ioc 0 ub, Ψb i p = Ψ i p - d i)
    (hkeep : ∀ i ∈ s, d i = 0 → Ψb i = Ψ i)
    (hret : ∀ i ∈ s, ¬ 0 < Ψb i (v i) → ∀ p, 0 < p → Ψb i p = 0)
    {p : ℝ} (hp : p ∈ Ioc 0 ub) :
    R γ' + ∑ i ∈ s.filter (fun i => 0 < Ψb i (v i)), Ψb i p = R γ + ∑ i ∈ s, Ψ i p := by
  have hdrop : ∑ i ∈ s.filter (fun i => 0 < Ψb i (v i)), Ψb i p = ∑ i ∈ s, Ψb i p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs with h
    · rfl
    · exact (hret i hi h p hp.1).symm
  rw [hdrop, hR]
  have hloss : ∑ i ∈ s, Ψb i p = ∑ i ∈ s, Ψ i p - D := by
    rw [← hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases eq_or_lt_of_le (hd0 i hi) with h | h
    · rw [hkeep i hi h.symm, ← h, sub_zero]
    · exact hdec i hi h p hp
  rw [hloss]
  ring

/-! ### Curve-level inputs from the checked inner pass -/

variable {r : ℝ → ℝ}

/-- The zero buyer's virtual CDF is `1` at every positive point. -/
theorem virtualCDF_zero_curve {x : ℝ} (hx : 0 < x) : virtualCDF (fun _ => (0 : ℝ)) x = 1 := by
  have hz : ConcaveOn ℝ (Icc 0 1) (fun _ : ℝ => (0 : ℝ)) := concaveOn_const 0 (convex_Icc 0 1)
  have htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (fun _ : ℝ => (0 : ℝ)) u ≤ 0 := fun u _ => by
    have h0 : derivWithin (fun _ : ℝ => (0 : ℝ)) (Ioi u) u = 0 := by simp
    unfold rightSlope; exact h0.le
  unfold virtualCDF
  rw [virtualLaw_real_Iio hz x, virtualQuantile_eq_zero htop hx, sub_zero]

/-- **Eliminating zero buyers.** Dropping buyers whose curve is the zero buyer leaves every
product of virtual CDFs at `x > 0` unchanged. -/
theorem prod_virtualCDF_active {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) (P : ι → Prop)
    [DecidablePred P] (hzero : ∀ i ∈ s, ¬ P i → ρ i = fun _ => 0) {x : ℝ} (hx : 0 < x) :
    ∏ i ∈ s.filter P, virtualCDF (ρ i) x = ∏ i ∈ s, virtualCDF (ρ i) x := by
  refine Finset.prod_filter_of_ne fun i hi hne => ?_
  by_contra hP
  rw [hzero i hi hP, virtualCDF_zero_curve hx] at hne
  exact hne rfl

/-- For buyer `rr i` concave and continuous on `[0, 1]` with `rr i 0 = 0`, `1 < vv i ≤ ub`, `lam
> 0`, `(valueLaw (rr i)).real (Iio p) < 1` on `(0, ub)`, `odds (rr i) p = p / lam` on `(0, vv
i]`, `p / (1 + odds (rr i) p) < vv i / (1 + vv i / lam)` for `p ∈ (vv i, ub)`, `0 < d i`, and `d
i ≤ buyerPotC (rr i) (vv i) q` for all `q < ub`: every `p ∈ (0, ub]` satisfies `buyerPot
(innerCurveEq rr vv d ub i) p = buyerPot (rr i) p - d i`. -/
theorem innerCurveEq_decrement {rr : ℕ → ℝ → ℝ} {vv d : ℕ → ℝ} {lam ub : ℝ} {i : ℕ}
    (hr : ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ContinuousOn (rr i) (Icc 0 1)) (hr0 : rr i 0 = 0)
    (hv1 : 1 < vv i) (hvub : vv i ≤ ub) (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 ub, (valueLaw (rr i)).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 (vv i), odds (rr i) p = p / lam)
    (hrev : ∀ p ∈ Ioo (vv i) ub, p / (1 + odds (rr i) p) < vv i / (1 + vv i / lam))
    (hdi : 0 < d i) (hsel : ∀ q, q < ub → d i ≤ buyerPotC (rr i) (vv i) q)
    {p : ℝ} (hp : p ∈ Ioc 0 ub) :
    buyerPot (innerCurveEq rr vv d ub i) p = buyerPot (rr i) p - d i := by
  rcases lt_or_eq_of_le hvub with hlt | heq
  · rw [innerCurveEq_of_lt hdi (share_lt_pot hr hc hr0 hv1 hlt hlam hF hlin hrev hdi hsel)]
    exact buyerPot_share_Ioc hr hc hr0 hv1 hlt hlam hF hlin hrev hdi hsel hp
  · by_cases hge : buyerPot (rr i) (vv i) ≤ d i
    · rw [innerCurveEq_of_ge hdi hge]
      exact buyerPot_retire_Ioc hr hc hr0 hlam hlin
        (le_antisymm (share_le_pot hvub hsel) hge) ⟨hp.1, by rw [heq]; exact hp.2⟩
    · have hlin' : ∀ x ∈ Ioc 0 ub, odds (rr i) x = x / lam := by rw [← heq]; exact hlin
      rw [innerCurveEq_of_lt hdi (not_le.1 hge)]
      exact buyerPot_top_Ioc hr hc hr0 (hp.1.trans_le hp.2) hlam hlin'
        (by rw [← heq]; exact not_le.1 hge) hp

/-- **A retired buyer is the zero buyer.** If a buyer active before the pass (`Ψ(v) > 0`) has
potential `0` at `v` after it, its share was positive and it took the retirement branch. -/
theorem innerCurveEq_retired {rr : ℕ → ℝ → ℝ} {vv d : ℕ → ℝ} {lam ub : ℝ} {i : ℕ}
    (hr : ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ContinuousOn (rr i) (Icc 0 1)) (hr0 : rr i 0 = 0)
    (hv1 : 1 < vv i) (hvub : vv i ≤ ub) (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 ub, (valueLaw (rr i)).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 (vv i), odds (rr i) p = p / lam)
    (hrev : ∀ p ∈ Ioo (vv i) ub, p / (1 + odds (rr i) p) < vv i / (1 + vv i / lam))
    (hd0 : 0 ≤ d i) (hsel : 0 < d i → ∀ q, q < ub → d i ≤ buyerPotC (rr i) (vv i) q)
    (hact : 0 < buyerPot (rr i) (vv i))
    (hret : ¬ 0 < buyerPot (innerCurveEq rr vv d ub i) (vv i)) :
    innerCurveEq rr vv d ub i = fun _ => 0 := by
  have hv0 : 0 < vv i := by linarith
  rcases eq_or_lt_of_le hd0 with hz | hdi
  · rw [innerCurveEq_of_nonpos hz.symm.le] at hret
    exact absurd hact hret
  · refine innerCurveEq_of_ge hdi (not_lt.1 fun hlt => hret ?_)
    rw [innerCurveEq_decrement hr hc hr0 hv1 hvub hlam hF hlin hrev hdi (hsel hdi)
      ⟨hv0, hvub⟩]
    linarith

/-- For a finite set `s`, `k ∈ s`, curves `rr i`, reals `vv i, lam i, d i, ub, D, Ds, γ, γ'`:
assume for every `i ∈ s` that `rr i` is concave and continuous on `[0, 1]` with `rr i 0 = 0`, `1
< vv i ≤ ub`, `0 < lam i`, `(valueLaw (rr i)).real (Iio p) < 1` on `(0, ub)`, `odds (rr i) p = p
/ lam i` on `(0, vv i]`, `p / (1 + odds (rr i) p) < vv i / (1 + vv i / lam i)` for `p ∈ (vv i,
ub)`, `0 < buyerPot (rr i) (vv i)`, `vv i ≤ vv k`, and `0 ≤ d i`; assume `0 < Ds`, `D = min Ds
(∑ i ∈ s, buyerPot (rr i) (vv k))`, `∑ i ∈ s, d i = D`, `d i ≤ buyerPotC (rr i) (vv i) q` for `q
< ub` when `0 < d i`, and `R γ' = R γ + D`. Writing `rb i = innerCurveEq rr vv d ub i` and `s' =
s.filter (fun i => 0 < buyerPot (rb i) (vv i))`: `0 < D`, `∑ i ∈ s', buyerPot (rb i) (vv i) = ∑
i ∈ s, buyerPot (rr i) (vv i) - D`, `s'.card ≤ s.card`, either `D = Ds` or (`D < Ds`, `D = ∑ i ∈
s, buyerPot (rr i) (vv k)`, `buyerPot (rb k) (vv k) = 0`, and `s'.card < s.card`), `rb i = fun _
=> 0` for every `i ∈ s` with `¬ 0 < buyerPot (rb i) (vv i)`, and `R γ' + ∑ i ∈ s', buyerPot (rb
i) p = R γ + ∑ i ∈ s, buyerPot (rr i) p` for all `p ∈ (0, ub]`. -/
theorem outer_step_curves {s : Finset ℕ} {rr : ℕ → ℝ → ℝ} {vv d lam : ℕ → ℝ} {k : ℕ}
    {ub D Ds γ γ' : ℝ} (hk : k ∈ s)
    (hr : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i ∈ s, ContinuousOn (rr i) (Icc 0 1))
    (hr0 : ∀ i ∈ s, rr i 0 = 0) (hv1 : ∀ i ∈ s, 1 < vv i) (hvub : ∀ i ∈ s, vv i ≤ ub)
    (hlam : ∀ i ∈ s, 0 < lam i)
    (hF : ∀ i ∈ s, ∀ p ∈ Ioo 0 ub, (valueLaw (rr i)).real (Iio p) < 1)
    (hlin : ∀ i ∈ s, ∀ p ∈ Ioc 0 (vv i), odds (rr i) p = p / lam i)
    (hrev : ∀ i ∈ s, ∀ p ∈ Ioo (vv i) ub,
      p / (1 + odds (rr i) p) < vv i / (1 + vv i / lam i))
    (hact : ∀ i ∈ s, 0 < buyerPot (rr i) (vv i)) (hvmax : ∀ i ∈ s, vv i ≤ vv k)
    (hDs : 0 < Ds) (hD : D = min Ds (∑ i ∈ s, buyerPot (rr i) (vv k)))
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hsum : ∑ i ∈ s, d i = D)
    (hsel : ∀ i ∈ s, 0 < d i → ∀ q, q < ub → d i ≤ buyerPotC (rr i) (vv i) q)
    (hR : R γ' = R γ + D) :
    (0 < D ∧
      ∑ i ∈ s.filter (fun i => 0 < buyerPot (innerCurveEq rr vv d ub i) (vv i)),
          buyerPot (innerCurveEq rr vv d ub i) (vv i) = ∑ i ∈ s, buyerPot (rr i) (vv i) - D ∧
      (s.filter fun i => 0 < buyerPot (innerCurveEq rr vv d ub i) (vv i)).card ≤ s.card ∧
      (D = Ds ∨ (D < Ds ∧ D = ∑ i ∈ s, buyerPot (rr i) (vv k) ∧
        buyerPot (innerCurveEq rr vv d ub k) (vv k) = 0 ∧
        (s.filter fun i => 0 < buyerPot (innerCurveEq rr vv d ub i) (vv i)).card < s.card))) ∧
    (∀ i ∈ s, ¬ 0 < buyerPot (innerCurveEq rr vv d ub i) (vv i) →
      innerCurveEq rr vv d ub i = fun _ => 0) ∧
    (∀ p ∈ Ioc 0 ub, R γ' + ∑ i ∈ s.filter (fun i => 0 < buyerPot (innerCurveEq rr vv d ub i)
        (vv i)), buyerPot (innerCurveEq rr vv d ub i) p = R γ + ∑ i ∈ s, buyerPot (rr i) p) := by
  have hdec : ∀ i ∈ s, 0 < d i → ∀ p ∈ Ioc 0 ub,
      buyerPot (innerCurveEq rr vv d ub i) p = buyerPot (rr i) p - d i := fun i hi hdi p hp =>
    innerCurveEq_decrement (hr i hi) (hc i hi) (hr0 i hi) (hv1 i hi) (hvub i hi) (hlam i hi)
      (hF i hi) (hlin i hi) (hrev i hi) hdi (hsel i hi hdi) hp
  have hkeep : ∀ i ∈ s, d i = 0 → innerCurveEq rr vv d ub i = rr i := fun i _ h =>
    innerCurveEq_of_nonpos h.le
  have hzero : ∀ i ∈ s, ¬ 0 < buyerPot (innerCurveEq rr vv d ub i) (vv i) →
      innerCurveEq rr vv d ub i = fun _ => 0 := fun i hi h =>
    innerCurveEq_retired (hr i hi) (hc i hi) (hr0 i hi) (hv1 i hi) (hvub i hi) (hlam i hi)
      (hF i hi) (hlin i hi) (hrev i hi) (hd0 i hi) (hsel i hi) (hact i hi) h
  refine ⟨outer_step s (Ψ := fun i => buyerPot (rr i))
      (Ψb := fun i => buyerPot (innerCurveEq rr vv d ub i)) hk hact
      (fun i hi => by linarith [hv1 i hi]) hvmax (hvub k hk) hDs hD hd0 hsum hdec
      (fun i hi h => by simp only [hkeep i hi h])
      (fun i _ p hp => buyerPot_nonneg_all _ hp.le)
      (fun i _ p hp => buyerPot_nonneg_all _ hp.le), hzero, fun p hp => ?_⟩
  exact outer_slack_next s (Ψ := fun i => buyerPot (rr i))
    (Ψb := fun i => buyerPot (innerCurveEq rr vv d ub i)) hR hd0 hsum hdec
    (fun i hi h => by simp only [hkeep i hi h])
    (fun i hi h q hq => by simp only [hzero i hi h, buyerPot_zero_curve hq]) hp

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
