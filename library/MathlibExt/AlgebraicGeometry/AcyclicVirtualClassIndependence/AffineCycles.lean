/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricChowOperators
public import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.PolynomialPrimes
import MathlibExt.AlgebraicGeometry.NisnevichResidueDegreeModels

/-!
# Relabeling cycles along a closed immersion

The cone push and the point-closure pushes both relabel points along closed
immersions. A closed embedding preserves specialization height, and surjectivity
on stalks makes the residue degree one.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.GeometricChow
open MathlibExt.AlgebraicGeometry.GeometricChowOperators

namespace MathlibExt.AlgebraicGeometry.POTCylinder

variable {X Y : Scheme.{0}}

/-- The rational cycle with coefficient one at a given point and zero elsewhere. -/
@[expose] public def atom (X : Scheme.{0}) (x : X) : AlgebraicCycle X ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single x 1

/-- Send a cycle on a Noetherian scheme to the linear combination of the images
of its points under a function, retaining the coefficients. -/
@[expose] public def relabel [IsNoetherian X] (f : X → Y) :
    AlgebraicCycle X ℚ →ₗ[ℚ] AlgebraicCycle Y ℚ :=
  Finsupp.linearCombination ℚ (fun x => atom Y (f x)) ∘ₗ cycleFinsupp X

private theorem atom_finsupp [IsNoetherian X] (x : X) :
    cycleFinsupp X (atom X x) = Finsupp.single x 1 := by
  classical
  ext y
  change atom X x y = _
  simp [atom, Finsupp.single_apply, eq_comm]

/-- Relabeling a point cycle of coefficient one on a Noetherian scheme gives the
point cycle of its image. -/
public theorem relabel_atom [IsNoetherian X] (f : X → Y) (x : X) :
    relabel f (atom X x) = atom Y (f x) := by
  rw [relabel, LinearMap.comp_apply, atom_finsupp, Finsupp.linearCombination_single, one_smul]

/-- For a closed immersion, the specialization height of a point is unchanged. -/
public theorem closed_height (i : X ⟶ Y) [IsClosedImmersion i] (x : X) :
    Order.height (i x) = Order.height x := by
  have le (a b : X) : i a ≤ i b ↔ a ≤ b := i.isEmbedding.isInducing.specializes_iff
  have lt (a b : X) : i a < i b ↔ a < b := by
    rw [lt_iff_le_not_ge, le, le, lt_iff_le_not_ge]
  symm
  refine Order.height_eq_of_strictMono i (fun a b h => (lt a b).mpr h) ?_ x
  intro a b hab
  have h := (Scheme.le_iff_specializes.mp hab.le).mem_closed i.isClosedEmbedding.isClosed_range
    (Set.mem_range_self a)
  obtain ⟨a', rfl⟩ := h
  exact ⟨a', (lt _ _).mp hab, rfl⟩

/-- The height-weighted map of rational cycles along a closed immersion with
Noetherian source is relabeling on points. -/
public theorem closed_map [IsNoetherian X] (i : X ⟶ Y) [IsClosedImmersion i]
    (z : AlgebraicCycle X ℚ) : AlgebraicCycle.map i Order.height Order.height z = relabel i z := by
  classical
  have hw (x : X) : AlgebraicCycle.mapCoeff i Order.height Order.height x = 1 := by
    rw [AlgebraicCycle.mapCoeff, closed_height, ite_eq_left rfl,
      i.residueDegree_eq_one_of_surjectiveOnStalks]
  ext y
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, relabel, LinearMap.comp_apply,
    Finsupp.linearCombination_apply]
  have es (x : X) (q : ℚ) : (q • atom Y (i x)) y = if y = i x then q else 0 := by
    change q * atom Y (i x) y = _
    simp [atom, mul_ite]
  rw [Finsupp.sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  simp_rw [es]
  by_cases h : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := h
    have hi := i.isEmbedding.injective
    have he : i ⁻¹' {i x} = {x} := Set.ext fun _ => hi.eq_iff
    rw [he, finsum_mem_singleton, hw, Nat.cast_one, mul_one]
    simp_rw [hi.eq_iff]
    exact (Finsupp.sum_ite_self_eq (cycleFinsupp X z) x).symm
  · rw [Set.preimage_singleton_eq_empty.mpr h, finsum_mem_empty]
    exact (Finset.sum_eq_zero fun x _ => ite_eq_right (fun e => h ⟨x, e.symm⟩)).symm

/-- The dimension projection of a point cycle keeps the point exactly when its
height equals the specified dimension. -/
public theorem project_atom (d : ℕ) (x : X) :
    (dimensionProjection X d (atom X x)).val = if Order.height x = d then atom X x else 0 := by
  classical
  ext y
  change (if Order.height y = d then atom X x y else 0) = _
  by_cases h : y = x
  · subst y; split <;> rfl
  · split_ifs <;> simp [atom, h]

/-- On a Noetherian scheme, summing over any enumeration of the irreducible components
gives the fundamental cycle as the sum of their generic point cycles weighted by
local-ring lengths. -/
public theorem fundamental_sum (X : Scheme.{0}) [IsNoetherian X]
    [Fintype (irreducibleComponents X)] :
    fundamentalCycle X = ∑ z : irreducibleComponents X,
      ((weight X (componentPoint X z)).toNat : ℚ) • atom X (componentPoint X z) := by
  classical
  unfold fundamentalCycle
  have eq : Fintype.ofFinite (irreducibleComponents X) = ‹Fintype (irreducibleComponents X)› :=
    Subsingleton.elim _ _
  rw [eq]
  apply Finset.sum_congr rfl
  intro z _
  ext y
  change _ = (componentMultiplicity X z : ℚ) * atom X (componentPoint X z) y
  simp [atom, mul_ite]

/-- For a closed immersion of complex schemes with Noetherian source, pushing the
dimension-`d` fundamental cycle equals relabeling the full fundamental cycle and
projecting to `d`. -/
public theorem closed_fundamental {U V : ComplexScheme} [IsNoetherian U.left]
    (i : U ⟶ V) [IsClosedImmersion i.left] (d : ℕ) :
    closedCyclePush V i d (fundamentalCycleOfDimension U.left d) =
      dimensionProjection V.left d (relabel i.left (fundamentalCycle U.left)) := by
  have step (x : U.left) : closedCyclePush V i d (dimensionProjection U.left d (atom _ x)) =
      dimensionProjection V.left d (atom _ (i.left x)) := by
    rw [closedCyclePush, LinearMap.comp_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, project_atom]
    by_cases hx : Order.height x = d
    · rw [ite_eq_left hx, atom_finsupp, Finsupp.linearCombination_single, one_smul, closedPushBasis,
        i.left.residueDegree_eq_one_of_surjectiveOnStalks, Nat.cast_one]
      rfl
    · rw [ite_eq_right hx, map_zero, map_zero]
      apply Subtype.ext
      rw [project_atom, closed_height, ite_eq_right hx]
      rfl
  let : Finite (irreducibleComponents U.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents U.left)
  change closedCyclePush V i d (dimensionProjection U.left d (fundamentalCycle _)) = _
  rw [fundamental_sum]
  simp only [map_sum, map_smul, step, relabel_atom]

end MathlibExt.AlgebraicGeometry.POTCylinder
