/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.KellyWhittle

/-!
# Unit-stride weights for a network with reactant gcd two

The reversible pair $0 ⇌ 2A$ has a normalized stationary law at concentration one with
quadratic association rates. Concentration zero does not give a stationary measure.
-/

open Domains.Biology.KellyWhittle
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.ProductFormStationaryWanted

namespace DomainsTest.Biology.KellyWhittle

private noncomputable def pair : Kinetics Unit Bool where
  network := ⟨fun r _ => if r then 2 else 0, fun r _ => if r then 0 else 2⟩
  κ := fun _ => 1
  θ := fun _ n => (n : ℝ) ^ 2
  rate_pos := fun _ => one_pos
  zero := by simp
  pos := fun _ _ hn => pow_pos (Nat.cast_pos.mpr hn) _

-- Three molecules allow two successive association factors, not one stride-two factor.
example : pair.toStochasticCRN.propensity true (fun _ => 3) = 36 := by
  rw [Kinetics.toStochasticCRN_propensity, Fintype.prod_unique]
  norm_num [pair, Finset.prod_range_succ]

example :
    let π := productWeight 1 pair.θ 1
    let Z := ∑' x, π x
    0 < Z ∧ IsStationaryMeasure pair.network pair.toStochasticCRN.propensity (fun x => π x / Z) ∧
      HasSum (fun x => π x / Z) 1 := by
  apply pair.normalized_stationary (fun _ => one_pos)
  · intro s
    exact (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  · intro z
    simp only [Finset.sum_filter, Fintype.sum_bool]
    simp [pair, ReactionNetwork.rate, add_comm]

example : ¬ IsStationaryMeasure pair.network pair.toStochasticCRN.propensity
    (productWeight 1 pair.θ 0) := by
  intro h
  have hz := pair.isComplexBalanced_of_stationary h 0
  simp [Finset.sum_filter, pair, ReactionNetwork.rate, funext_iff] at hz

end DomainsTest.Biology.KellyWhittle
