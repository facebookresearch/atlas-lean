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
# Reduced schemes finite over a Dedekind domain with dominant components are flat

Let `R` be a Dedekind domain and `f : X ⟶ Spec R` a finite morphism with `X` reduced, such that the
generic point of every irreducible component of `X` maps to the generic point of `Spec R`. Then `f`
is flat
(`AlgebraicGeometry.Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents`).

The scheme `X` is affine, so `f` is flat when `Γ(X, ⊤)` is a flat `R`-module. It is torsion free:
if `r ≠ 0` and `r • b = 0`, the image of `r` does not vanish at the generic point of any irreducible
component, so `b` vanishes at each of them. Every nonempty open set contains such a generic point,
so the open set where `b` does not vanish is empty and, as `X` is reduced, `b = 0`. A torsion-free
module over a Dedekind domain is flat (Mathlib's instance for torsion-free modules over a Dedekind
domain).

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

/-- **Reduced schemes finite over a Dedekind domain with dominant components are flat.** Let `R` be
a Dedekind domain and `f : X ⟶ Spec R` a finite morphism with `X` reduced, such that every
irreducible component of `X` dominates `Spec R`: its generic point maps to the generic point of
`Spec R`. Then `f` is flat.

The proof shows that `Γ(X, ⊤)` is a torsion-free `R`-module, which is flat over the Dedekind domain
`R` (The Stacks Project, Lemma 15.22.11 (Tag 0AUW), (1)). -/
theorem Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents {R : Type u}
    [CommRing R] [IsDedekindDomain R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsFinite f]
    [IsReduced X]
    (hdom : ∀ Z ∈ irreducibleComponents X, ∀ x : X, IsGenericPoint x Z →
      f x = genericPoint (Spec (.of R))) :
    Flat f := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let φ : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  have key (r : R) (hr : r ≠ 0) (b : Γ(X, ⊤)) (hb : φ r * b = 0) : b = 0 := by
    rw [← basicOpen_eq_bot_iff]
    refine eq_bot_iff.mpr fun y hy ↦ ?_
    obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := y))
      isClosed_irreducibleComponent
    have hηr : η ∈ X.basicOpen (φ r) := by
      have h := hdom _ (irreducibleComponent_mem_irreducibleComponents y) η hη
      change η ∈ X.basicOpen (f.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv r))
      rw [← Scheme.preimage_basicOpen]
      change f η ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r)
      rw [h]
      exact genericPoint_mem_basicOpen_ΓSpecIso_inv_of_ne_zero hr
    have hηb : η ∈ X.basicOpen b :=
      (hη.specializes mem_irreducibleComponent).mem_open (X.basicOpen b).isOpen hy
    have : η ∈ X.basicOpen (φ r * b) := by
      rw [Scheme.basicOpen_mul]
      exact ⟨hηr, hηb⟩
    rw [hb, Scheme.basicOpen_zero] at this
    exact this
  have hφ : φ.Flat := by
    let := φ.toAlgebra
    have : Module.IsTorsionFree R Γ(X, ⊤) := by
      refine ⟨fun r hr b c hbc ↦ ?_⟩
      have hbc' : φ r * b = φ r * c := by
        simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hbc
      rw [← sub_eq_zero]
      exact key r hr.ne_zero (b - c) (by rw [mul_sub, hbc', sub_self])
    exact inferInstanceAs (Module.Flat R Γ(X, ⊤))
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  have hcomp : f.appTop.hom = φ.comp (Scheme.ΓSpecIso (.of R)).hom.hom := by
    ext t
    simp [φ]
  rw [hcomp]
  exact (RingHom.Flat.comp_iff_of_bijective_right
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom)).mpr hφ

end AlgebraicGeometry
