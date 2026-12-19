/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartComposition
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeZeroDifferentialInfinity
import Mathlib.Tactic

/-!
# Genuine infinity for finite-index cohomological spectral sequences

For the page shape on integers times Fin(l), no arrow is possible once
r is at least l+2. The actual infinity construction therefore identifies
with that finite page after the existing starting-page change. The
comparison is natural for arbitrary native spectral-sequence morphisms;
its infinity object retains the intersection of cycles, supremum of
boundaries and cokernel of the original sequence.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {l : ℕ}
  {E F : SpectralSequence C (fun r => ComplexShape.spectralSequenceFin l (r, 1 - r)) 2}

/-- **Finite-index differential bound.** Every actual differential in the finite
cohomological page shape is zero for $r\ge l+2$.

Source: derived here. -/
theorem finiteIndexPage_d_eq_zero (E : SpectralSequence C
    (fun r => ComplexShape.spectralSequenceFin l (r, 1 - r)) 2)
    (r : ℤ) (hr : (l : ℤ) + 2 ≤ r) (i j : ℤ × Fin l) :
    (E.page r (by omega)).d i j = 0 := by
  apply HomologicalComplex.shape
  intro hij
  have h := (ComplexShape.spectralSequenceFin_rel_iff (r, 1 - r) i j).1 hij
  have hi : (i.2.val : ℤ) < l := by exact_mod_cast i.2.isLt
  have hj : (0 : ℤ) ≤ j.2.val := by omega
  omega

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]

/-- **Finite-index infinity comparison.** The genuine infinity term of the
original sequence is its stable page $l+2$, through the existing restart
and zero-differential infinity constructions.

Source: derived here. -/
def finiteIndexStableInfinityIso (E : SpectralSequence C
    (fun r => ComplexShape.spectralSequenceFin l (r, 1 - r)) 2) (pq : ℤ × Fin l) :
    nativeInfinityPage E pq ≅ (E.page (2 + (l : ℤ)) (by omega)).X pq := by
  let R := E.restrictStart (r₁ := 2 + (l : ℤ)) (by omega)
  have hIn : ∀ k i, (R.page (2 + (l : ℤ) + (k : ℤ)) (by omega)).d i pq = 0 := by
    intro k i
    exact finiteIndexPage_d_eq_zero E _ (by omega) i pq
  have hOut : ∀ k j, (R.page (2 + (l : ℤ) + (k : ℤ)) (by omega)).d pq j = 0 := by
    intro k j
    exact finiteIndexPage_d_eq_zero E _ (by omega) pq j
  exact nativeInfinityRestrictStartIso E pq l ≪≫
    (nativeInfinityIsoOfZeroDifferentials R pq hIn hOut ≪≫
      nativeRestartPageXIso E pq l 0)

/-- **Naturality of the finite-index infinity comparison.** Every native morphism
$\phi:E\to F$ commutes with the genuine infinity and stable finite-page readers.
The morphism may be noninvertible.

Source: derived here. -/
@[reassoc]
theorem finiteIndexStableInfinityIso_naturality (φ : E ⟶ F) (pq : ℤ × Fin l) :
    nativeInfinityMap φ pq ≫ (finiteIndexStableInfinityIso F pq).hom =
      (finiteIndexStableInfinityIso E pq).hom ≫
        (φ.hom (2 + (l : ℤ)) (by omega)).f pq := by
  let RE := E.restrictStart (r₁ := 2 + (l : ℤ)) (by omega)
  let RF := F.restrictStart (r₁ := 2 + (l : ℤ)) (by omega)
  have hInE : ∀ k i, (RE.page (2 + (l : ℤ) + (k : ℤ)) (by omega)).d i pq = 0 := by
    intro k i
    exact finiteIndexPage_d_eq_zero E _ (by omega) i pq
  have hOutE : ∀ k j, (RE.page (2 + (l : ℤ) + (k : ℤ)) (by omega)).d pq j = 0 := by
    intro k j
    exact finiteIndexPage_d_eq_zero E _ (by omega) pq j
  have hInF : ∀ k i, (RF.page (2 + (l : ℤ) + (k : ℤ)) (by omega)).d i pq = 0 := by
    intro k i
    exact finiteIndexPage_d_eq_zero F _ (by omega) i pq
  have hOutF : ∀ k j, (RF.page (2 + (l : ℤ) + (k : ℤ)) (by omega)).d pq j = 0 := by
    intro k j
    exact finiteIndexPage_d_eq_zero F _ (by omega) pq j
  have h := nativeInfinityIsoOfZeroDifferentials_naturality RE pq hInE hOutE
    (restrictStartMap (r₁ := 2 + (l : ℤ)) φ (by omega)) hInF hOutF
  have hEq : ∀ (s t : ℤ) (hs : 2 ≤ s) (ht : 2 ≤ t) (e : s = t),
      (φ.hom s hs).f pq ≫ (F.pageXIsoOfEq pq s t e hs).hom =
        (E.pageXIsoOfEq pq s t e hs).hom ≫ (φ.hom t ht).f pq := by
    intro s t hs ht e
    subst t
    simp only [pageXIsoOfEq, eqToIso_refl, Iso.refl_hom,
      Category.comp_id, Category.id_comp]
  have hChart :
      ((restrictStartMap (r₁ := 2 + (l : ℤ)) φ (by omega)).hom
          (2 + (l : ℤ) + (0 : ℕ)) (by omega)).f pq ≫
            (nativeRestartPageXIso F pq l 0).hom =
        (nativeRestartPageXIso E pq l 0).hom ≫
          (φ.hom (2 + (l : ℤ)) (by omega)).f pq := by
    simpa only [nativeRestartPageXIso, restrictStartMap] using
      hEq (2 + (l : ℤ) + (0 : ℕ)) (2 + ((l + 0 : ℕ) : ℤ))
        (by omega) (by omega) (by omega)
  change nativeInfinityMap φ pq ≫
      ((nativeInfinityRestrictStartIso F pq l).hom ≫
        ((nativeInfinityIsoOfZeroDifferentials RF pq hInF hOutF).hom ≫
          (nativeRestartPageXIso F pq l 0).hom)) =
    ((nativeInfinityRestrictStartIso E pq l).hom ≫
      ((nativeInfinityIsoOfZeroDifferentials RE pq hInE hOutE).hom ≫
        (nativeRestartPageXIso E pq l 0).hom)) ≫
        (φ.hom (2 + (l : ℤ)) (by omega)).f pq
  simp only [Category.assoc]
  calc
    _ = (nativeInfinityRestrictStartIso E pq l).hom ≫
        nativeInfinityMap (restrictStartMap (r₁ := 2 + (l : ℤ)) φ (by omega)) pq ≫
          (nativeInfinityIsoOfZeroDifferentials RF pq hInF hOutF).hom ≫
            (nativeRestartPageXIso F pq l 0).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (nativeInfinityIsoOfZeroDifferentials RF pq hInF hOutF).hom ≫
          (nativeRestartPageXIso F pq l 0).hom)
        (nativeInfinityRestrictStartIso_naturality φ pq l)
    _ = (nativeInfinityRestrictStartIso E pq l).hom ≫
        (nativeInfinityIsoOfZeroDifferentials RE pq hInE hOutE).hom ≫
          ((restrictStartMap (r₁ := 2 + (l : ℤ)) φ (by omega)).hom
            (2 + (l : ℤ) + (0 : ℕ)) (by omega)).f pq ≫
              (nativeRestartPageXIso F pq l 0).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => (nativeInfinityRestrictStartIso E pq l).hom ≫ f ≫
          (nativeRestartPageXIso F pq l 0).hom) h
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => (nativeInfinityRestrictStartIso E pq l).hom ≫
          (nativeInfinityIsoOfZeroDifferentials RE pq hInE hOutE).hom ≫ f) hChart

/-- **Stable finite-page evaluation.** A native spectral-sequence morphism acts
at $l+2$ by its actual page component at the chosen finite index.

Source: derived here. -/
def finiteIndexStablePageFunctor (pq : ℤ × Fin l) :
    SpectralSequence C (fun r => ComplexShape.spectralSequenceFin l (r, 1 - r)) 2 ⥤ C where
  obj E := (E.page (2 + (l : ℤ)) (by omega)).X pq
  map φ := (φ.hom (2 + (l : ℤ)) (by omega)).f pq
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Natural infinity-to-finite-page isomorphism.** At each index, the genuine
infinity functor is naturally isomorphic to evaluation on the stable finite page.

Source: derived here. -/
def finiteIndexInfinityNatIso (pq : ℤ × Fin l) :
    nativeInfinityPageFunctor (C := C)
        (c := fun r => ComplexShape.spectralSequenceFin l (r, 1 - r)) (r₀ := 2) pq ≅
      finiteIndexStablePageFunctor pq :=
  NatIso.ofComponents (fun E => finiteIndexStableInfinityIso E pq)
    (fun φ => finiteIndexStableInfinityIso_naturality φ pq)

end Infinity

end CategoryTheory.SpectralSequence
