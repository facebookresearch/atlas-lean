/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationProduct.Probes

/-!
# The weak equivalence comparing realization and binary products

For any simplicial sets `X` and `Y`, the canonical map `|X ⊗ Y| → |X| × |Y|` is a weak
homotopy equivalence for the ordinary product topology. It need not be a homeomorphism.

## References

* [J. Milnor, *The Geometric Realization of a Semi-Simplicial Complex*
  (Theorem 2)][milnor1957realization] (not read; unverified).
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

namespace SSet

/-- The canonical comparison from the realization of a product to the ordinary topological
product of the realizations is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_realizationProdComparison (X Y : SSet.{u}) :
    IsWeakHomotopyEquivalence (CartesianMonoidalCategory.prodComparison toTop X Y) := by
  have hf := bijective_realizationProdComparison X Y
  let e := Equiv.ofBijective _ hf
  have lift {K : Type} [TopologicalSpace K] [LocallyCompactSpace K] (b : C(K, |X| × |Y|)) :
      Continuous (e.symm ∘ b) := continuous_realizationProdPair b.continuous.fst b.continuous.snd
  refine ⟨?_, ?_, fun n _ x => ⟨?_, ?_⟩⟩
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, Joined.refl _⟩
  · rintro a b ⟨p⟩
    exact ⟨{ toContinuousMap := ⟨_, lift p.toContinuousMap⟩
             source' := (congrArg e.symm p.source).trans
               (Equiv.ofBijective_symm_apply_apply _ hf a)
             target' := (congrArg e.symm p.target).trans
               (Equiv.ofBijective_symm_apply_apply _ hf b) }⟩
  · intro p
    let q : GenLoop (Fin n) |X ⊗ Y| x :=
      ⟨⟨_, lift p.val⟩, fun t ht =>
        (congrArg e.symm (p.2 t ht)).trans (Equiv.ofBijective_symm_apply_apply _ hf x)⟩
    exact ⟨q, congrArg (loopClass n _) (GenLoop.ext _ _ fun t =>
      Equiv.ofBijective_apply_symm_apply _ hf (p.val t))⟩
  · intro a b h
    obtain ⟨H⟩ := Quotient.exact h
    apply Quotient.sound
    exact ⟨{ toContinuousMap := ⟨_, lift H.toContinuousMap⟩
             map_zero_left := fun t => (congrArg e.symm (H.apply_zero t)).trans
               (Equiv.ofBijective_symm_apply_apply _ hf _)
             map_one_left := fun t => (congrArg e.symm (H.apply_one t)).trans
               (Equiv.ofBijective_symm_apply_apply _ hf _)
             prop' := fun s t ht => (congrArg e.symm (H.prop' s t ht)).trans
               (Equiv.ofBijective_symm_apply_apply _ hf _) }⟩

end SSet
