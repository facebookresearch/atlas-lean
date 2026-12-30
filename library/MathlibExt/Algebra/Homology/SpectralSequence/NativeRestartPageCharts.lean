/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.RestrictStart
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFinitePageQuotient
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Page comparisons after increasing the starting index

After restricting the starting page by an offset `N`, the page at offset `k`
agrees with the page at offset `N + k` of the given sequence. The index
equalities also identify cycle inclusions, homology projections, and successor
homology isomorphisms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Equal original page indices identify the actual cycle objects. -/
def pageCyclesIsoOfEq (E : SpectralSequence C c r₀) (pq : κ)
    (r r' : ℤ) (h : r = r') (hr : r₀ ≤ r) :
    (E.page r hr).cycles pq ≅ (E.page r' (by omega)).cycles pq :=
  eqToIso (by subst r'; rfl)

/-- Equal original page indices identify their native homology objects. -/
def pageHomologyIsoOfEq (E : SpectralSequence C c r₀) (pq : κ)
    (r r' : ℤ) (h : r = r') (hr : r₀ ≤ r) :
    (E.page r hr).homology pq ≅ (E.page r' (by omega)).homology pq :=
  eqToIso (by subst r'; rfl)

/-- The identification of cycle objects for equal page indices commutes with the inclusions of
cycles. -/
@[reassoc (attr := simp)]
theorem pageCyclesIsoOfEq_hom_iCycles (E : SpectralSequence C c r₀) (pq : κ)
    (r r' : ℤ) (h : r = r') (hr : r₀ ≤ r) :
    (pageCyclesIsoOfEq E pq r r' h hr).hom ≫ (E.page r' (by omega)).iCycles pq =
      (E.page r hr).iCycles pq ≫ (E.pageXIsoOfEq pq r r' h hr).hom := by
  subst r'
  simp [pageCyclesIsoOfEq, pageXIsoOfEq]

/-- The identification of cycle objects for equal page indices commutes with the projections to
homology. -/
@[reassoc (attr := simp)]
theorem pageCyclesIsoOfEq_hom_homologyπ (E : SpectralSequence C c r₀) (pq : κ)
    (r r' : ℤ) (h : r = r') (hr : r₀ ≤ r) :
    (pageCyclesIsoOfEq E pq r r' h hr).hom ≫ (E.page r' (by omega)).homologyπ pq =
      (E.page r hr).homologyπ pq ≫ (pageHomologyIsoOfEq E pq r r' h hr).hom := by
  subst r'
  simp [pageCyclesIsoOfEq, pageHomologyIsoOfEq]

/-- Index-equality charts commute with the given successor homology isomorphism. -/
@[reassoc]
theorem pageHomologyIsoOfEq_hom_iso (E : SpectralSequence C c r₀) (pq : κ)
    (r s r' s' : ℤ) (hr : r₀ ≤ r) (hrs : r + 1 = s)
    (hrr' : r = r') (hss' : s = s') :
    (pageHomologyIsoOfEq E pq r r' hrr' hr).hom ≫
        (E.iso r' s' pq (by omega) (by omega)).hom =
      (E.iso r s pq hrs hr).hom ≫ (E.pageXIsoOfEq pq s s' hss' (by omega)).hom := by
  subst r' s'
  simp [pageHomologyIsoOfEq, pageXIsoOfEq]

/-- The actual restarted page object, read at the original offset `N + k`. -/
def nativeRestartPageXIso (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).X pq ≅
        (E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)).X pq :=
  E.pageXIsoOfEq pq _ _ (by omega) (by omega)

/-- The actual restarted cycles, with the same original page index. -/
def nativeRestartCyclesIso (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).cycles pq ≅
        (E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)).cycles pq :=
  pageCyclesIsoOfEq E pq _ _ (by omega) (by omega)

/-- The actual restarted homology, with the same original page index. -/
def nativeRestartHomologyIso (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).homology pq ≅
        (E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)).homology pq :=
  pageHomologyIsoOfEq E pq _ _ (by omega) (by omega)

/-- The identification of the restarted cycles commutes with the inclusions of cycles. -/
@[reassoc (attr := simp)]
theorem nativeRestartCyclesIso_hom_iCycles
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeRestartCyclesIso E pq N k).hom ≫
        (E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)).iCycles pq =
      ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
        ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).iCycles pq ≫
          (nativeRestartPageXIso E pq N k).hom :=
  pageCyclesIsoOfEq_hom_iCycles E pq _ _ _ _

/-- The inverse identification of the restarted cycles commutes with the inclusions of cycles. -/
@[reassoc (attr := simp)]
theorem nativeRestartCyclesIso_inv_iCycles
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeRestartCyclesIso E pq N k).inv ≫
        ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
          ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).iCycles pq =
      (E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)).iCycles pq ≫
        (nativeRestartPageXIso E pq N k).inv := by
  apply (cancel_mono (nativeRestartPageXIso E pq N k).hom).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← nativeRestartCyclesIso_hom_iCycles]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The identification of the restarted cycles commutes with the projections to homology. -/
@[reassoc (attr := simp)]
theorem nativeRestartCyclesIso_hom_homologyπ
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeRestartCyclesIso E pq N k).hom ≫
        (E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)).homologyπ pq =
      ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
        ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).homologyπ pq ≫
          (nativeRestartHomologyIso E pq N k).hom :=
  pageCyclesIsoOfEq_hom_homologyπ E pq _ _ _ _

/-- The inverse identification of the restarted cycles commutes with the projections to homology. -/
@[reassoc (attr := simp)]
theorem nativeRestartCyclesIso_inv_homologyπ
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeRestartCyclesIso E pq N k).inv ≫
        ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
          ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).homologyπ pq =
      (E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)).homologyπ pq ≫
        (nativeRestartHomologyIso E pq N k).inv := by
  apply (cancel_mono (nativeRestartHomologyIso E pq N k).hom).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← nativeRestartCyclesIso_hom_homologyπ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Restart retains the original successor isomorphism after both index charts. -/
@[reassoc]
theorem nativeRestart_iso_hom (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).iso
      ((r₀ + (N : ℤ)) + (k : ℤ)) ((r₀ + (N : ℤ)) + ((k + 1 : ℕ) : ℤ)) pq
        (by omega) (by omega)).hom ≫ (nativeRestartPageXIso E pq N (k + 1)).hom =
      (nativeRestartHomologyIso E pq N k).hom ≫
        (E.iso (r₀ + ((N + k : ℕ) : ℤ)) (r₀ + ((N + (k + 1) : ℕ) : ℤ)) pq
          (by omega) (by omega)).hom := by
  exact (pageHomologyIsoOfEq_hom_iso E pq _ _ _ _ (by omega) (by omega)
    (by omega) (by omega)).symm

end CategoryTheory.SpectralSequence
