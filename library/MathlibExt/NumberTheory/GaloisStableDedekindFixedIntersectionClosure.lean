/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Invariant.Basic

/-! # A Galois-stable Dedekind ring as an integral closure -/

namespace MetaMathlibExt

/-- **A Galois-stable Dedekind ring is the integral closure of its intersection with the base.**
Let $L/K$ be finite Galois and let $S$ be a Dedekind subring with fraction field $L$.
If the Galois group preserves $S$, an element of $L$ lies in $S$ exactly when it is integral
over the intersection of $S$ with the image of $K$ in $L$.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 23, Lemma 23.37, p. 378. -/
public theorem galois_stable_dedekind_fixed_intersection_closure (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : Subring L) [IsDedekindDomain S]
    [IsFractionRing S L] (stable : ∀ (σ : L ≃ₐ[K] L) (x : L), x ∈ S → σ x ∈ S) (x : L) :
    x ∈ S ↔ IsIntegral (↥(S ⊓ (algebraMap K L).range)) x := by
  let R := S ⊓ (algebraMap K L).range
  let : Algebra R S := (Subring.inclusion (show R ≤ S from inf_le_left)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : MulSemiringAction (L ≃ₐ[K] L) S :=
    { smul := fun σ a ↦ ⟨σ a,stable σ a a.property⟩
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun σ ↦ Subtype.ext (map_zero σ)
      smul_add := fun σ _ _ ↦ Subtype.ext (map_add σ ..)
      smul_one := fun σ ↦ Subtype.ext (map_one σ)
      smul_mul := fun σ _ _ ↦ Subtype.ext (map_mul σ ..) }
  let : Algebra.IsInvariant R S (L ≃ₐ[K] L) := ⟨fun a ha ↦ by
    have H : (a : L) ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ ↦ congrArg Subtype.val (ha σ)
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at H
    exact ⟨⟨a, a.property, H⟩,rfl⟩⟩
  constructor
  · intro hx; have H := (Algebra.IsInvariant.isIntegral R S (L ≃ₐ[K] L)).isIntegral (⟨x,hx⟩ : S)
    exact H.algebraMap (B := L)
  · intro hx; obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := S))
    exact ha ▸ a.property

end MetaMathlibExt
