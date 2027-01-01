/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FilteredComplexSpectralSequence.PageHomology
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Comparing a complex with its successor page

Each index has a predecessor and a successor. Along a page-`r` differential the filtration index
shifts by `-r` and the total degree by `-1`. When the terms and differentials agree with the
quotient model in these coordinates, homology at each index is isomorphic to the corresponding
page-`r + 1` quotient. The isomorphism preserves representative classes.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction

open _root_.CategoryTheory

universe u v

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ} {F : Filtration C ℤ}
  {I : Type*} {c : ComplexShape I} {r : ℤ} {K : HomologicalComplex (ModuleCat.{v} R) c}

/-- Coordinate data identifying both adjacent differentials with the quotient differentials. -/
structure Coordinates (F : Filtration C ℤ) (r : ℤ)
    (K : HomologicalComplex (ModuleCat.{v} R) c) where
  /-- Filtration index. -/
  p : I → ℤ
  /-- Total degree. -/
  n : I → ℤ
  /-- Coordinate isomorphism. -/
  e (i : I) : Q F r (p i) (n i) ≃ₗ[R] K.X i
  /-- Each index has a predecessor. -/
  prev (i : I) : c.Rel (c.prev i) i
  /-- Each index has a successor. -/
  next (i : I) : c.Rel i (c.next i)
  /-- Change of filtration along a differential. -/
  hp {i j : I} (h : c.Rel i j) : p j = p i - r
  /-- Change of total degree along a differential. -/
  hn {i j : I} (h : c.Rel i j) : n j = n i - 1
  /-- Compatibility with the quotient differential in these coordinates. -/
  comm {i j : I} (h : c.Rel i j) (a : Q F r (p i) (n i)) :
    K.d i j (e i a) = e j (quotientD F r _ _ _ _ (hp h) (hn h) a)

/-- A surjection with the given page relations as its kernel computes the page quotient. -/
def quotientEquiv {p n : ℤ} {M : ModuleCat.{v} R} (f : pageCycles F r p n →ₗ[R] M)
    (hs : Function.Surjective f) (hk : f.ker = pageRelations F r p n) : Q F r p n ≃ₗ[R] M :=
  (Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hs)

namespace Coordinates

variable (P : Coordinates F r K) (i : I)

/-- Passage from a next-page representative to an abstract cycle. -/
def lift : ModuleCat.of R (pageCycles F (r + 1) (P.p i) (P.n i)) ⟶ K.cycles i :=
  K.liftCycles (ModuleCat.ofHom ((P.e i).toLinearMap ∘ₗ cl F r _ _ ∘ₗ weaken F r _ _))
    (c.next i) rfl (by
      ext x
      change K.d i _ (P.e i (cl F r _ _ (weaken F r _ _ x))) = 0
      rw [P.comm (P.next i), quotientD_weaken, map_zero])

/-- Including a lifted cycle gives the original class in the chosen coordinates. -/
lemma lift_val (x : pageCycles F (r + 1) (P.p i) (P.n i)) :
    K.iCycles i (P.lift i x) = P.e i (cl F r _ _ (weaken F r _ _ x)) := by
  have h : P.lift i ≫ K.iCycles i =
      ModuleCat.ofHom ((P.e i).toLinearMap ∘ₗ cl F r _ _ ∘ₗ weaken F r _ _) :=
    K.liftCycles_i _ _ _ _
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

/-- Every cycle has a representative whose boundary drops an extra filtration level. -/
lemma lift_surjective : Function.Surjective (P.lift i) := by
  intro z
  obtain ⟨a, ha⟩ := (P.e i).surjective (K.iCycles i z)
  obtain ⟨x, rfl⟩ := (pageRelations F r _ _).mkQ_surjective a
  have hz := K.iCycles_d_apply i (c.next i) z
  rw [← ha, P.comm (P.next i), ← (P.e _).map_zero] at hz
  obtain ⟨y, hy⟩ := adjust F _ _ x ((P.e _).injective hz)
  refine ⟨y, (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (K.iCycles i)) ?_⟩
  rw [P.lift_val, hy]
  exact ha

/-- Class map to actual homology, rather than a chosen quotient presentation of homology. -/
def classMap : pageCycles F (r + 1) (P.p i) (P.n i) →ₗ[R] K.homology i :=
  (K.homologyπ i).hom.comp (P.lift i).hom

/-- Every homology class comes from a successor-page representative. -/
lemma classMap_surjective : Function.Surjective (P.classMap i) :=
  ((ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi (K.homologyπ i))).comp
    (P.lift_surjective i)

/-- The kernel of the homology class map consists precisely of the successor relations. -/
lemma classMap_ker : (P.classMap i).ker = pageRelations F (r + 1) (P.p i) (P.n i) := by
  ext x
  let j := c.prev i
  let S := ShortComplex.mk (K.toCycles j i) (K.homologyπ i) (K.toCycles_comp_homologyπ j i)
  have he : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel j i rfl)
  rw [← incoming_iff (F := F) (P.hp (P.prev i)) (P.hn (P.prev i))]
  change K.homologyπ i (P.lift i x) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (S.moduleCat_exact_iff.1 he) _ h
    obtain ⟨a, rfl⟩ := (P.e j).surjective b
    refine ⟨a, (P.e i).injective ?_⟩
    rw [← P.comm (P.prev i), ← P.lift_val]
    exact (congrArg (fun f => ModuleCat.Hom.hom f (P.e j a)) (K.toCycles_i j i)).symm.trans
      (congrArg (fun z => K.iCycles i z) hb)
  · rintro ⟨a, ha⟩
    have hb : K.toCycles j i (P.e j a) = P.lift i x := by
      apply (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (K.iCycles i))
      calc
        _ = K.d j i (P.e j a) := congrArg (fun f => ModuleCat.Hom.hom f _) (K.toCycles_i j i)
        _ = _ := (P.comm (P.prev i) a).trans ((congrArg (P.e i) ha).trans (P.lift_val i x).symm)
    rw [← hb]
    exact congrArg (fun f => ModuleCat.Hom.hom f _) (K.toCycles_comp_homologyπ j i)

/-- Homology at the specified index, identified with the next quotient page. -/
def successor : K.homology i ≅ ModuleCat.of R (Q F (r + 1) (P.p i) (P.n i)) :=
  (quotientEquiv (P.classMap i) (P.classMap_surjective i) (P.classMap_ker i)).toModuleIso.symm

/-- The transition takes the homology class of a lifted representative to its quotient class. -/
lemma successor_class (x : pageCycles F (r + 1) (P.p i) (P.n i)) :
    (P.successor i).hom (K.homologyπ i (P.lift i x)) = cl F (r + 1) _ _ x :=
  (quotientEquiv (P.classMap i) (P.classMap_surjective i) (P.classMap_ker i)).symm_apply_apply
    (cl F (r + 1) _ _ x)

end Coordinates

end MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction
