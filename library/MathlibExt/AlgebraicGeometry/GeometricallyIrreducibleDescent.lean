/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Geometric irreducibility descends along field extensions

* `AlgebraicGeometry.geometricallyIrreducible_iff_pullback_snd`: a scheme `X` over a field `k` is
  geometrically irreducible over `k` if and only if `X_{k'}` is geometrically irreducible over
  `k'`, for a field extension `k'/k`.

Mathlib gives the forward direction by base change. For the converse, a field extension `K/k`
and `k'` have a common extension `L`, a residue field of `K ⊗[k] k'`; then `X_L = (X_{k'})_L` is
irreducible, and it maps onto `X_K`.

Reference: the Stacks project, Varieties, Lemma 33.8.2 (Tag 054P).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry

-- Irreducibility of a base change passes down along a further base change to a field extension:
-- `X ×_k Spec L ⟶ X ×_k Spec K` is surjective for a field extension `L/K`.
private theorem irreducibleSpace_pullback_of_tower {k K L : Type u} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k))
    (h : IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  set gK := Spec.map (CommRingCat.ofHom (algebraMap k K))
  set hL := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have heq : hL ≫ gK = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h1 : IrreducibleSpace ↥(pullback f (hL ≫ gK)) :=
    ((pullback.congrHom rfl heq).hom.homeomorph.irreducibleSpace_iff).2 h
  have h2 : IrreducibleSpace ↥(pullback (pullback.snd f gK) hL) :=
    ((pullbackLeftPullbackSndIso f gK hL).hom.homeomorph.irreducibleSpace_iff).2 h1
  have hsurj : Function.Surjective (pullback.fst (pullback.snd f gK) hL) :=
    (pullback.fst (pullback.snd f gK) hL).surjective
  have := (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous
    (pullback.fst (pullback.snd f gK) hL)).continuousOn
  rw [Set.image_univ_of_surjective hsurj] at this
  exact (irreducibleSpace_def _).2 this

/-- **Geometric irreducibility descends along field extensions.** Let `X` be a scheme over a field
`k`, with structure morphism `f`, and `k'/k` a field extension. Then `X` is geometrically
irreducible over `k` if and only if its base change `X_{k'} ⟶ Spec k'` is geometrically
irreducible over `k'`. -/
theorem geometricallyIrreducible_iff_pullback_snd {k k' : Type u} [Field k] [Field k']
    [Algebra k k'] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    GeometricallyIrreducible f ↔
      GeometricallyIrreducible
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) := by
  refine ⟨fun _ => inferInstance, fun H => ?_⟩
  set g := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  rw [geometricallyIrreducible_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  obtain ⟨L, _, _, _, _, _, _⟩ : ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k' L)
      (_ : Algebra k L), IsScalarTower k K L ∧ IsScalarTower k k' L := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[k] k')
    let _ : Algebra k' (K ⊗[k] k' ⧸ m) := ((Ideal.Quotient.mk m).comp
      (Algebra.TensorProduct.includeRight : k' →ₐ[k] K ⊗[k] k').toRingHom).toAlgebra
    refine ⟨K ⊗[k] k' ⧸ m, Ideal.Quotient.field m, inferInstance, inferInstance, inferInstance,
      inferInstance, IsScalarTower.of_algebraMap_eq fun r => ?_⟩
    change Ideal.Quotient.mk m (algebraMap k (K ⊗[k] k') r) =
      Ideal.Quotient.mk m (1 ⊗ₜ algebraMap k k' r)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one r, TensorProduct.smul_tmul]
  refine irreducibleSpace_pullback_of_tower (L := L) f ?_
  have hirr : IrreducibleSpace ↥(pullback (pullback.snd f g)
      (Spec.map (CommRingCat.ofHom (algebraMap k' L)))) :=
    pullback_of_geometrically ((geometricallyIrreducible_iff _).1 H) L _
  have heq : Spec.map (CommRingCat.ofHom (algebraMap k' L)) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h1 : IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k' L)) ≫ g)) :=
    ((pullbackLeftPullbackSndIso f g _).hom.homeomorph.irreducibleSpace_iff).1 hirr
  exact ((pullback.congrHom rfl heq).hom.homeomorph.irreducibleSpace_iff).1 h1

end AlgebraicGeometry
