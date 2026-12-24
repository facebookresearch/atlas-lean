/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.PolynomialNetworks.MassActionTiers
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for tiers along sequences and non-autonomous mass-action systems

* The inflow–outflow network `0 ⇌ A` with unit rates has bounded kinetics, rates growing like
  `t` do not, and `t ↦ 1 + 2 e^{-t}` is a trajectory of its mass-action system from `3`.
* The sequence `x_n = 1 / (n + 1)` on one species is partially monotonic and tends to `0`; along
  it the monomials of the vectors `0` and `1` lie in two tiers; the tier theorem applies to these
  data, and the conservation relation it gives, respecting the tiers with `U` and `V` the species
  along which the sequence tends to `0` and to `∞`, is positive at the species; and the constant
  vector `1` is a conservation relation respecting `(U, V, τ)` with `U` the species and `V`
  empty.

The tests import the tested module without `import all`, so they reach the definitions only
through its unfolding lemmas.
-/

open MathlibExt.Biology.Dynamics.ComplexBalanced Filter Topology

namespace MathlibExtTest.Dynamics.PolynomialNetworks.MassActionTiers

/-! ### The inflow–outflow network -/

-- The network `0 ⇌ A` on the single species `A = ()`: reaction `0` is the inflow `0 → A` and
-- reaction `1` is the outflow `A → 0`.
private def inflowOutflow : ReactionNetwork Unit (Fin 2) where
  src := ![fun _ => 0, fun _ => 1]
  prod := ![fun _ => 1, fun _ => 0]

-- With unit rates the mass-action field of `0 ⇌ A` is `1 - x_A`.
private theorem inflowOutflow_field (x : Unit → ℝ) (s : Unit) :
    inflowOutflow.massActionField (fun _ => 1) x s = 1 - x () := by
  simp [ReactionNetwork.massActionField, inflowOutflow]
  ring

/-- Unit rates are bounded kinetics, with `η = 1/2`. -/
example : HasBoundedKinetics fun (_ : ℝ) (_ : Fin 2) => (1 : ℝ) :=
  hasBoundedKinetics_iff.2 ⟨1 / 2, by norm_num, fun _ _ _ => by norm_num⟩

/-- Rates equal to the time `t` are not bounded kinetics. -/
example : ¬HasBoundedKinetics fun (t : ℝ) (_ : Fin 2) => t := by
  rintro hκ
  obtain ⟨η, hη, h⟩ := hasBoundedKinetics_iff.1 hκ
  have := (h 0 le_rfl 0).1
  linarith

/-- `t ↦ 1 + 2 e^{-t}` is a trajectory of `0 ⇌ A` with unit rates from `3`. -/
example : inflowOutflow.IsMassActionTrajectory (fun _ _ => 1) (fun _ => 3)
    (fun t _ => 1 + 2 * Real.exp (-t)) := by
  refine ReactionNetwork.isMassActionTrajectory_iff.2 ⟨by ext; norm_num, fun t _ => ?_⟩
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun s => ?_)
  rw [inflowOutflow_field]
  have h : HasDerivAt (fun t => 1 + 2 * Real.exp (-t)) (-(2 * Real.exp (-t))) t := by
    have h' := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul 2).const_add 1
    simpa [Function.comp_def] using h'
  convert h using 1
  ring

/-! ### Tiers along `1 / (n + 1)` -/

-- The sequence `x_n = 1 / (n + 1)` on one species.
private noncomputable def recipSeq (n : ℕ) : Unit → ℝ := fun _ => 1 / ((n : ℝ) + 1)

private theorem recipSeq_pos (n : ℕ) (i : Unit) : 0 < recipSeq n i := by
  unfold recipSeq
  positivity

private theorem recipSeq_tendsto : Tendsto (fun n => recipSeq n ()) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The sequence `1 / (n + 1)` is partially monotonic. -/
private theorem recipSeq_isPartiallyMonotonic : IsPartiallyMonotonic recipSeq := by
  refine isPartiallyMonotonic_iff.2 fun i => ⟨fun _ m n hmn => ?_, fun h => ?_⟩
  · unfold recipSeq
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · have hle : limsup (fun n => (recipSeq n i : EReal)) atTop ≤ ((1 : ℝ) : EReal) :=
      limsup_le_of_le (h := Eventually.of_forall fun n => by
        have h₁ : recipSeq n i ≤ 1 := by
          unfold recipSeq
          rw [div_le_one (by positivity)]
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact EReal.coe_le_coe_iff.2 h₁)
    rw [h] at hle
    exact absurd hle (not_le.2 (EReal.coe_lt_top 1))

-- The two vectors `0` and `1` of `ℝ^Unit`, labelled `0` and `1`.
private def twoVectors : Set (Unit → ℝ) := {fun _ => 0, fun _ => 1}

private noncomputable def label (y : Unit → ℝ) : ℕ := if y () = 0 then 0 else 1

private theorem eq_of_label_eq {y y' : Unit → ℝ} (hy : y ∈ twoVectors) (hy' : y' ∈ twoVectors)
    (h : label y = label y') : y = y' := by
  rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all [label]

/-- Along `1 / (n + 1)`, the vectors `0` and `1` lie in two tiers for the monomials. -/
private theorem twoVectors_isPartitionedAlong :
    IsPartitionedAlong (fun z y => ∏ i, z i ^ y i) twoVectors recipSeq label := by
  refine isPartitionedAlong_iff.2
    ⟨2, by norm_num, fun y hy y' hy' h n => ?_, fun y hy y' hy' h => ?_⟩
  · obtain rfl := eq_of_label_eq hy hy' h
    have hpos : 0 < ∏ i, recipSeq n i ^ y i :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (recipSeq_pos n i) _
    constructor <;> linarith
  · rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [label] at h
    simp only [Fintype.prod_unique, Real.rpow_zero, Real.rpow_one, recipSeq, one_div_one_div]
    exact tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))

/-- The tier theorem applied along `1 / (n + 1)` to the vectors `0` and `1`. -/
example : ∃ w, IsConservationRelationRespecting twoVectors label
    {i | Tendsto (fun n => recipSeq n i) atTop (𝓝 0)}
    {i | Tendsto (fun n => recipSeq n i) atTop atTop} w :=
  exists_isConservationRelationRespecting recipSeq_pos recipSeq_isPartiallyMonotonic
    ⟨(), Or.inl recipSeq_tendsto⟩ twoVectors_isPartitionedAlong

/-- Along `1 / (n + 1)`, the tier theorem gives a conservation relation respecting the tiers of the
vectors `0` and `1`, with `U` and `V` the species along which the sequence tends to `0` and to
`∞`, and that conservation relation is positive at the only species. -/
example : ∃ w, IsConservationRelationRespecting twoVectors label
    {i | Tendsto (fun n => recipSeq n i) atTop (𝓝 0)}
    {i | Tendsto (fun n => recipSeq n i) atTop atTop} w ∧ 0 < w () := by
  obtain ⟨w, hw⟩ := exists_isConservationRelationRespecting recipSeq_pos
    recipSeq_isPartiallyMonotonic ⟨(), Or.inl recipSeq_tendsto⟩ twoVectors_isPartitionedAlong
  exact ⟨w, hw, ((isConservationRelationRespecting_iff.1 hw).2.1 ()).2 recipSeq_tendsto⟩

/-- The constant vector `1` is a conservation relation respecting `(U, V, τ)`, with `U` the only
species, `V` empty and the labels `τ` of `0` and `1`. -/
example : IsConservationRelationRespecting twoVectors label Set.univ ∅ fun _ => 1 := by
  refine isConservationRelationRespecting_iff.2
    ⟨⟨(), Or.inl trivial⟩, fun _ => by simp, fun _ => by simp, fun y hy y' hy' h => ?_⟩
  obtain rfl := eq_of_label_eq hy hy' h
  simp

end MathlibExtTest.Dynamics.PolynomialNetworks.MassActionTiers
