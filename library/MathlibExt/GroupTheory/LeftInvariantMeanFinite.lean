/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import MathlibExt.GroupTheory.LeftInvariantMean

/-!
# Left-invariant means on finite groups

The normalized sum of a bounded real function over a finite group is a left-invariant mean.
Left multiplication by the inverse of a group element permutes the summation index. No
commutativity assumption is needed.

## References

* Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
  Example 2.1.12, p. 72.
-/

@[expose] public section

open BoundedContinuousFunction WithTopology
open scoped BigOperators

namespace MetaMathlibExt

/-- The left-invariant mean on a group with a `Fintype` structure obtained by summing the values
of a bounded real function on its discrete copy and dividing by the group cardinality. -/
noncomputable def LeftInvariantMean.ofFintype (G : Type*) [Group G] [Fintype G] :
    LeftInvariantMean G := by
  let average : (WithDiscreteTopology G →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (∑ x : G, f (toTopology _ x)) / Fintype.card G
      map_add' := fun f h ↦ by simp [Finset.sum_add_distrib, add_div]
      map_smul' := fun r f ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_sum, mul_div_assoc] }
  apply LeftInvariantMean.mk (PositiveLinearMap.mk₀ average fun f (hf : ∀ x, 0 ≤ f x) ↦
    div_nonneg (Finset.sum_nonneg fun x _ ↦ hf (toTopology _ x)) (Nat.cast_nonneg _))
  · change average 1 = 1
    simp [average, Fintype.card_ne_zero]
  · intro g f
    change (∑ x : G, f (toTopology _ (g⁻¹ * x))) / (Fintype.card G : ℝ) =
      (∑ x : G, f (toTopology _ x)) / (Fintype.card G : ℝ)
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x ↦ f (toTopology _ x))

/-- Evaluating the finite-group mean gives the normalized sum over the whole group. -/
theorem LeftInvariantMean.ofFintype_apply {G : Type*} [Group G] [Fintype G]
    (f : WithDiscreteTopology G →ᵇ ℝ) :
    (LeftInvariantMean.ofFintype G).toPositiveLinearMap f =
      (∑ x : G, f (toTopology _ x)) / (Fintype.card G : ℝ) := rfl

/-- **Finite groups admit a left-invariant mean.** An enumeration of the group is not needed
as part of the statement: the normalized sum from any `Fintype` structure supplies a mean. -/
theorem nonempty_leftInvariantMean_of_finite (G : Type*) [Group G] [Finite G] :
    Nonempty (LeftInvariantMean G) := by
  let _ : Fintype G := Fintype.ofFinite G
  exact ⟨LeftInvariantMean.ofFintype G⟩

/-- **Finite groups admit the averaging mean.** For a group `G` with a `Fintype` structure, there
is a left-invariant mean whose value on every bounded real function `f` on the discrete copy of
`G` is the uniform average `(∑ x : G, f x) / |G|`.

Source: Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019, Example 2.1.12. -/
theorem exists_leftInvariantMean_eq_average (G : Type*) [Group G] [Fintype G] :
    ∃ m : LeftInvariantMean G, ∀ f : WithDiscreteTopology G →ᵇ ℝ,
      m.toPositiveLinearMap f = (∑ x : G, f (toTopology _ x)) / (Fintype.card G : ℝ) :=
  ⟨LeftInvariantMean.ofFintype G, fun f ↦ LeftInvariantMean.ofFintype_apply f⟩

end MetaMathlibExt

end
