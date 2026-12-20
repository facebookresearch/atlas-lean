/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Consumer.Roy
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # A one-good demand with nonzero price and wealth derivatives -/

open Economics.Consumer Filter Topology

private abbrev Prices := Unit → ℝ
private abbrev Params := Prices × ℝ

private theorem one_good_max {q : Prices} {w : ℝ} (hq : 0 < q ()) :
    IsGreatest ((fun x : Prices => x ()) '' budgetSet Set.univ q w) (w / q ()) := by
  constructor
  · refine ⟨fun _ => w / q (), ⟨Set.mem_univ _, ?_⟩, rfl⟩
    simp [dotProduct]
    exact (le_of_eq (by field_simp : q () * (w / q ()) = w))
  · rintro _ ⟨x, hx, rfl⟩
    apply (le_div_iff₀ hq).2
    simpa [dotProduct, mul_comm] using hx.2

-- At price 2 and wealth 6 the indirect utility is locally w/p. Roy's derivative ratio
-- recovers the quantity 3 and makes any two maximizing bundles equal.
example {x : Prices} (hx : IsMarshallianDemand (fun y : Prices => y ()) Set.univ (fun _ => 2) 6 x) :
    x () = 3 ∧ ∀ y : Prices,
      IsMarshallianDemand (fun z : Prices => z ()) Set.univ (fun _ => 2) 6 y → y = x := by
  let z : Params := (fun _ => 2, 6)
  let P : Params →L[ℝ] ℝ := (ContinuousLinearMap.proj ()).comp (ContinuousLinearMap.fst ℝ Prices ℝ)
  let W := ContinuousLinearMap.snd ℝ Prices ℝ
  have hp : HasFDerivAt (fun v : Params => v.1 ()) P z :=
    P.hasFDerivAt
  have hpos : ∀ᶠ v : Params in 𝓝 z, 0 < v.1 () :=
    continuousAt_const.eventually_lt hp.continuousAt (by norm_num [z])
  have hi := (hasDerivAt_inv (x := z.1 ()) (by norm_num [z])).comp_hasFDerivAt z hp
  have hprod := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).mul hi
  let D : Params →L[ℝ] ℝ := z.2 • (-(z.1 () ^ 2)⁻¹ • P) + (z.1 ())⁻¹ • W
  have hD : HasFDerivAt
      (fun v : Params => indirectUtility (fun y : Prices => y ()) Set.univ v.1 v.2) D z := by
    apply hprod.congr_of_eventuallyEq
    filter_upwards [hpos] with v hv
    exact (one_good_max (w := v.2) hv).csSup_eq.trans (div_eq_mul_inv ..)
  have hbounded : ∀ᶠ v : Params in 𝓝 z,
      BddAbove ((fun y : Prices => y ()) '' budgetSet Set.univ v.1 v.2) :=
    hpos.mono fun v hv => ⟨v.2 / v.1 (), (one_good_max hv).2⟩
  have hw : D (0, 1) = 1 / 2 := by norm_num [D, P, W, z]
  have hp' : D (Pi.single () 1, 0) = -(3 / 2) := by norm_num [D, P, W, z]
  have h := roys_identity hbounded hx hD (by rw [hw]; norm_num) ()
  rw [hp', hw] at h
  norm_num at h
  constructor
  · exact h
  · intro y hy
    exact isMarshallianDemand_unique_of_hasFDerivAt hbounded hy hx hD (by rw [hw]; norm_num)

-- A nonzero wealth derivative matters: constant utility admits distinct maximizers even
-- at positive prices and with a nonnegative consumption set.
example : ∃ x y : Prices, x ≠ y ∧
    IsMarshallianDemand (fun _ => 0) {q | 0 ≤ q ()} (fun _ => 1) 1 x ∧
    IsMarshallianDemand (fun _ => 0) {q | 0 ≤ q ()} (fun _ => 1) 1 y := by
  refine ⟨0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ()
    norm_num at this
  · refine ⟨⟨by simp, by simp [dotProduct]⟩, fun _ _ => le_rfl⟩
  · refine ⟨⟨by norm_num, by norm_num [dotProduct]⟩, fun _ _ => le_rfl⟩
