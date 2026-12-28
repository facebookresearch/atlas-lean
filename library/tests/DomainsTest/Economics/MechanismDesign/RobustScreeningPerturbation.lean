/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.RobustScreeningPerturbation
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for optimal screening revenue under small perturbations of the types

Two types `0` and `1`, the natural numbers of `[0, 1]` with their distance, a single allocation,
and the utility `u(a, θ) = θ`.

* The optimal revenue is a continuous function of the prior.
* Every prior is `δ`-close to itself for every `δ > 0`, through the partition into single types;
  any two priors are `2`-close, through the trivial partition.
* Charging nothing is a mechanism, and the robust replacement that `exists_robust_isMechanism` gives
  for `ε = 1` charges every type more than `-1` and earns more than `-1` under every prior.
-/

namespace DomainsTest.Economics.MechanismDesign.RobustScreeningPerturbation

open MeasureTheory Set Domains.Economics.MechanismDesign.RobustScreening

-- The two types.
private abbrev T : Type := Icc (0 : ℕ) 1

private def zero : T := ⟨0, by norm_num, by norm_num⟩

private def one : T := ⟨1, by norm_num, by norm_num⟩

private theorem eq_zero_or_eq_one (θ : T) : θ = zero ∨ θ = one := by
  obtain ⟨n, -, hn⟩ := θ
  interval_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

-- The utility `u(a, θ) = θ` is Lipschitz.
private theorem lipschitzWith_type : LipschitzWith 1 fun q : Unit × T => ((q.2 : ℕ) : ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h : dist ((p.2 : ℕ) : ℝ) ((q.2 : ℕ) : ℝ) = dist p.2 q.2 := by
    rw [Nat.dist_cast_real, Subtype.dist_eq]
  rw [h, NNReal.coe_one, one_mul, Prod.dist_eq]
  exact le_max_right _ _

-- Two types, one allocation, and the utility `u(a, θ) = θ`.
private noncomputable def twoTypes : ScreeningEnvironment T Unit where
  utility _ θ := ((θ : ℕ) : ℝ)
  exists_lipschitzWith := ⟨1, lipschitzWith_type⟩

-- The only random allocation.
private noncomputable def unitAllocation : ProbabilityMeasure Unit :=
  ⟨Measure.dirac (), inferInstance⟩

private theorem expectedUtility_twoTypes (p : ProbabilityMeasure Unit) (θ : T) :
    twoTypes.expectedUtility p θ = ((θ : ℕ) : ℝ) := by
  simp [ScreeningEnvironment.expectedUtility, twoTypes]

-- Charging nothing is a mechanism.
private theorem isMechanism_zero :
    twoTypes.IsMechanism (fun _ => unitAllocation) fun _ => 0 := by
  refine ⟨measurable_const, fun θ θ' => le_rfl, fun θ => ?_⟩
  rw [expectedUtility_twoTypes, sub_zero]
  positivity

-- The optimal revenue is a continuous function of the prior.
example : Continuous twoTypes.optimalRevenue := twoTypes.continuous_optimalRevenue

-- Every prior is `δ`-close to itself for every `δ > 0`.
example (π : ProbabilityMeasure T) {δ : ℝ} (hδ : 0 < δ) : AreDeltaClose δ π π := by
  refine areDeltaClose_iff.2 ⟨2, ![{zero}, {one}], fun k => ?_, ?_, ?_, ?_, fun k => rfl⟩
  · fin_cases k <;> exact measurableSet_singleton _
  · intro k l hkl
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · exact disjoint_singleton.2 (by decide : zero ≠ one)
    · exact disjoint_singleton.2 (by decide : one ≠ zero)
    · exact absurd rfl hkl
  · ext θ
    simp only [mem_univ, iff_true]
    rcases eq_zero_or_eq_one θ with rfl | rfl
    · exact mem_iUnion.2 ⟨0, mem_singleton _⟩
    · exact mem_iUnion.2 ⟨1, mem_singleton _⟩
  · intro k θ hθ θ' hθ'
    fin_cases k <;> simp_all

-- Any two priors are `2`-close, through the trivial partition.
example (π π' : ProbabilityMeasure T) : AreDeltaClose 2 π π' := by
  refine areDeltaClose_iff.2 ⟨1, fun _ => univ, fun _ => MeasurableSet.univ, ?_, ?_, ?_, ?_⟩
  · intro k l hkl
    exact absurd (Subsingleton.elim k l) hkl
  · exact iUnion_const univ
  · intro _ θ _ θ' _
    rcases eq_zero_or_eq_one θ with rfl | rfl <;> rcases eq_zero_or_eq_one θ' with rfl | rfl <;>
      norm_num [Subtype.dist_eq, zero, one, Nat.dist_eq]
  · intro _
    simp

-- The robust replacement of charging nothing, for `ε = 1`.
example : ∃ δ > 0, ∃ x' t', twoTypes.IsMechanism x' t' ∧
    (∀ θ θ', dist θ θ' < δ → -1 < t' θ') ∧
    ∀ π π' : ProbabilityMeasure T, AreDeltaClose δ π π' →
      -1 < ∫ θ, t' θ ∂(π' : Measure T) := by
  obtain ⟨δ, hδ, h⟩ := twoTypes.exists_robust_isMechanism one_pos
  obtain ⟨x', t', hm, h1, h2⟩ := h _ _ isMechanism_zero
  refine ⟨δ, hδ, x', t', hm, fun θ θ' hd => ?_, fun π π' hc => ?_⟩
  · simpa using h1 θ θ' hd
  · simpa using h2 π π' hc

end DomainsTest.Economics.MechanismDesign.RobustScreeningPerturbation
