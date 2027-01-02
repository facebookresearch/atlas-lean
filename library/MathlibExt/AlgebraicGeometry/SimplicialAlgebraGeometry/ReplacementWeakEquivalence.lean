/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws
public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry

/-!
# Weak equivalences and algebra replacement

Naturality of the augmentation and cancellation of its weak components show that the
replacement functor preserves algebra weak equivalences.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

/-- A weak right factor may be cancelled when testing an algebra weak equivalence. -/
theorem alg_comp_weak_iff {k : Type u} [CommRing k] {A B C : SAlg k}
    {f : A ⟶ B} (g : B ⟶ C) (hg : AlgebraWeakEquivalence g) :
    AlgebraWeakEquivalence (f ≫ g) ↔ AlgebraWeakEquivalence f := by
  unfold AlgebraWeakEquivalence WeakEquivalence at *
  rw [Functor.map_comp, Functor.map_comp, IsWeakHomotopyEquivalence.comp_weak_iff _ hg]

/-- A functorial cofibrant replacement preserves algebra weak equivalences. -/
theorem replacement_map_weak {k : Type u} [CommRing k] (Q : AlgebraReplacementFunctor k)
    {A B : SAlg k} (f : A ⟶ B) (hf : AlgebraWeakEquivalence f) :
    AlgebraWeakEquivalence (Q.functor.map f) := by
  apply (alg_comp_weak_iff _ (Q.trivialFibration B).2).mp
  rw [Q.augmentation.naturality]
  exact (alg_comp_weak_iff f hf).mpr (Q.trivialFibration A).2

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
