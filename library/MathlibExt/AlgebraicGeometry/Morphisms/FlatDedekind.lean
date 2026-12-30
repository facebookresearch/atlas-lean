/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Reduced schemes over a Dedekind domain with dominant components are flat

Let `R` be a Dedekind domain and `f : X ⟶ Spec R` a morphism with `X` reduced, such that the
generic point of every irreducible component of `X` maps to the generic point of `Spec R`. Then `f`
is flat
(`AlgebraicGeometry.Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents`).
Finiteness of `f` is not assumed; the case of a finite morphism, which the name records, is a
special case.

Flatness is local on the source, so it suffices to show that, for each affine open `V` of `X`,
`Γ(V, ⊤)` is a flat `R`-module. It is torsion free: every point of `V` is a specialisation of the
generic point of an irreducible component of `X`, which lies in `V` as `V` is open, and maps to the
generic point of `Spec R`. If `r ≠ 0` and `r • b = 0`, the image of `r` does not vanish at these
generic points, so `b` vanishes at each of them. Every nonempty open subset of `V` contains such a
generic point, so the open set where `b` does not vanish is empty and, as `V` is reduced, `b = 0`.
A torsion-free module over a Dedekind domain is flat (Mathlib's instance for torsion-free modules
over a Dedekind domain).

## References

* The Stacks Project, Lemma 15.22.11 (Tag 0AUW), (1): over a Dedekind domain a module is flat if and
  only if it is torsion free.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- For a domain `R` and a nonzero `r : R`, the generic point of `Spec R` lies in the basic open set
of `r`. -/
lemma genericPoint_mem_basicOpen_ΓSpecIso_inv_of_ne_zero {R : Type u} [CommRing R] [IsDomain R]
    {r : R} (hr : r ≠ 0) :
    genericPoint (Spec (.of R)) ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) := by
  rw [SetLike.mem_coe.symm, (genericPoint_spec (Spec (.of R))).mem_open_set_iff (Opens.isOpen _),
    Set.univ_inter, ← Opens.ne_bot_iff_nonempty, Ne, basicOpen_eq_bot_iff]
  intro h
  apply hr
  simpa using congrArg (Scheme.ΓSpecIso (.of R)).hom.hom h

/-- **Reduced schemes over a Dedekind domain with dominant components are flat.** Let `R` be a
Dedekind domain and `f : X ⟶ Spec R` a morphism with `X` reduced, such that every irreducible
component of `X` dominates `Spec R`: its generic point maps to the generic point of `Spec R`. Then
`f` is flat. Finiteness of `f` is not assumed: the case of a finite morphism, which the name
records, is a special case.

The proof shows that `Γ(V, ⊤)` is a torsion-free `R`-module for every affine open `V` of `X`,
which is flat over the Dedekind domain `R` (The Stacks Project, Lemma 15.22.11 (Tag 0AUW), (1)). -/
theorem Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents {R : Type u}
    [CommRing R] [IsDedekindDomain R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsReduced X]
    (hdom : ∀ Z ∈ irreducibleComponents X, ∀ x : X, IsGenericPoint x Z →
      f x = genericPoint (Spec (.of R))) :
    Flat f := by
  have core : ∀ (V : Scheme.{u}) (g : V ⟶ Spec (.of R)) [IsAffine V] [IsReduced V],
      (∀ y : V, ∃ η : V, η ⤳ y ∧ g η = genericPoint (Spec (.of R))) → Flat g := by
    intro V g _ _ hgen
    let φ : R →+* Γ(V, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom
    have key (r : R) (hr : r ≠ 0) (b : Γ(V, ⊤)) (hb : φ r * b = 0) : b = 0 := by
      rw [← basicOpen_eq_bot_iff]
      refine eq_bot_iff.mpr fun y hy ↦ ?_
      obtain ⟨η, hηy, h⟩ := hgen y
      have hηr : η ∈ V.basicOpen (φ r) := by
        change η ∈ V.basicOpen (g.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv r))
        rw [← Scheme.preimage_basicOpen]
        change g η ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r)
        rw [h]
        exact genericPoint_mem_basicOpen_ΓSpecIso_inv_of_ne_zero hr
      have hηb : η ∈ V.basicOpen b := hηy.mem_open (V.basicOpen b).isOpen hy
      have : η ∈ V.basicOpen (φ r * b) := by
        rw [Scheme.basicOpen_mul]
        exact ⟨hηr, hηb⟩
      rw [hb, Scheme.basicOpen_zero] at this
      exact this
    have hφ : φ.Flat := by
      let := φ.toAlgebra
      have : Module.IsTorsionFree R Γ(V, ⊤) := by
        refine ⟨fun r hr b c hbc ↦ ?_⟩
        have hbc' : φ r * b = φ r * c := by
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hbc
        rw [← sub_eq_zero]
        exact key r hr.ne_zero (b - c) (by rw [mul_sub, hbc', sub_self])
      exact inferInstanceAs (Module.Flat R Γ(V, ⊤))
    rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
    have hcomp : g.appTop.hom = φ.comp (Scheme.ΓSpecIso (.of R)).hom.hom := by
      ext t
      simp [φ]
    rw [hcomp]
    exact (RingHom.Flat.comp_iff_of_bijective_right
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom)).mpr hφ
  rw [HasRingHomProperty.iff_of_source_openCover (P := @Flat) X.affineCover]
  intro i
  refine (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp (core _ _ fun y ↦ ?_)
  obtain ⟨η', hη'⟩ :=
    QuasiSober.sober (isIrreducible_irreducibleComponent (x := X.affineCover.f i y))
      isClosed_irreducibleComponent
  have hsp : η' ⤳ X.affineCover.f i y := hη'.specializes mem_irreducibleComponent
  obtain ⟨η, rfl⟩ : η' ∈ Set.range (X.affineCover.f i) :=
    hsp.mem_open (X.affineCover.f i).isOpenEmbedding.isOpen_range ⟨y, rfl⟩
  refine ⟨η, (X.affineCover.f i).isOpenEmbedding.isInducing.specializes_iff.mp hsp, ?_⟩
  rw [Scheme.Hom.comp_apply]
  exact hdom _ (irreducibleComponent_mem_irreducibleComponents _) _ hη'

end AlgebraicGeometry
