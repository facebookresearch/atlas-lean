/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.WormLikeChainIntegralIntegralExpAbs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
# Rod and coil limits for the worm-like chain

## Main results

- `tendsto_meanSquareEndToEnd` proves the
  rigid-rod and random-coil limits for positive persistence length. The rod limit follows
  from two applications of l'Hôpital's rule; the coil limit follows from exponential decay.

Sources: O. Kratky and G. Porod, "Röntgenuntersuchung gelöster Fadenmoleküle", Recl. Trav.
Chim. Pays-Bas 68 (1949) 1106–1122; the derivation as stated in A. Tokmakoff, *Concepts in
Biophysical Chemistry* (open textbook, University of Chicago), Section 9.2.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.WormLikeChainTendstoMeanSquareEndToEnd
open WantedExt.Biology.Biophysics.WormLikeChainWanted

open Filter Topology

/-- **Rod and coil limits** (Kratky and Porod 1949). For `ℓ_p > 0`:
`⟨R²⟩ / L² → 1` as `L → 0⁺` (rigid rod), and `⟨R²⟩ / (2 ℓ_p L) → 1` as `L → ∞`
(random coil), where `⟨R²⟩ = meanSquareEndToEnd ℓ_p L`.

Source: Kratky and Porod (1949); Tokmakoff, Section 9.2. -/
public theorem tendsto_meanSquareEndToEnd (ℓp : ℝ) (hℓp : 0 < ℓp) :
    Tendsto (fun L => meanSquareEndToEnd ℓp L / L ^ 2) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun L => meanSquareEndToEnd ℓp L / (2 * ℓp * L)) atTop (𝓝 1) := by
  have hp : ℓp ≠ 0 := ne_of_gt hℓp
  have he (x : ℝ) : HasDerivAt (fun L : ℝ => Real.exp (-L / ℓp))
      (Real.exp (-x / ℓp) * (-1 / ℓp)) x := by
    simpa using ((hasDerivAt_id x).neg.div_const ℓp).exp
  have hd (x : ℝ) : HasDerivAt (fun L : ℝ => 2 * ℓp * (1 - Real.exp (-L / ℓp)))
      (2 * Real.exp (-x / ℓp)) x := by
    convert ((he x).const_sub 1).const_mul (2 * ℓp) using 1
    field_simp
  have hn (x : ℝ) : HasDerivAt (meanSquareEndToEnd ℓp)
      (2 * ℓp * (1 - Real.exp (-x / ℓp))) x := by
    unfold meanSquareEndToEnd
    convert ((hasDerivAt_id' x).const_mul (2 * ℓp)).fun_sub
      (((he x).const_sub 1).const_mul (2 * ℓp ^ 2)) using 1
    field_simp
  constructor
  · have hx : ∀ᶠ L : ℝ in 𝓝[>] 0, L ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with L hL
      exact ne_of_gt hL
    have hfirst : Tendsto (fun L : ℝ =>
        (2 * ℓp * (1 - Real.exp (-L / ℓp))) / (2 * L)) (𝓝[>] 0) (𝓝 1) := by
      refine HasDerivAt.lhopital_zero_nhdsGT (g' := fun _ => (2 : ℝ))
        (Eventually.of_forall hd)
        (Eventually.of_forall fun L => ?_) (Eventually.of_forall fun _ => ?_) ?_ ?_ ?_
      · simpa using (hasDerivAt_id L).const_mul (2 : ℝ)
      · norm_num
      · simpa using (hd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).continuousAt.tendsto
          |>.mono_left nhdsWithin_le_nhds
      · simpa using (((continuous_id.neg.div_const ℓp).rexp).continuousAt.tendsto
          |>.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    refine HasDerivAt.lhopital_zero_nhdsGT (g' := fun L => 2 * L)
      (Eventually.of_forall hn)
      (Eventually.of_forall fun L => ?_) ?_ ?_ ?_ hfirst
    · simpa using (hasDerivAt_id L).fun_pow 2
    · exact hx.mono fun L hL => mul_ne_zero (by norm_num) hL
    · simpa [meanSquareEndToEnd] using
        (hn 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · simpa using (hasDerivAt_pow 2 (0 : ℝ)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  · have he0 : Tendsto (fun L : ℝ => Real.exp (-L / ℓp)) atTop (𝓝 0) := by
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const hℓp)
    have hdiv : Tendsto (fun L : ℝ => ℓp / L) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop ℓp
    have hlimit : Tendsto (fun L : ℝ => 1 - (ℓp / L) * (1 - Real.exp (-L / ℓp)))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hdiv.mul (tendsto_const_nhds.sub he0))
    apply hlimit.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    unfold meanSquareEndToEnd
    field_simp

end Domains.Biology.Biophysics.WormLikeChainTendstoMeanSquareEndToEnd
