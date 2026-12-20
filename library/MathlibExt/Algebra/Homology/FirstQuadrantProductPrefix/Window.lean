/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Filtration
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Actual finite windows of the product-prefix filtration

For two ordered cuts, the original larger prefix maps to the smaller
prefix. Its kernel is the actual finite product window. The original tail
above the smaller cut projects epically onto this window; its kernel is
the tail above the larger cut. Thus the categorical interval quotient of
the actual tails is the same finite window, with the original total maps
retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace HomologicalComplex₂.FirstQuadrantProductPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The actual finite window between two original product-prefix cuts. -/
abbrev window {p q : ℕ} (h : p ≤ q) : CochainComplex C ℕ := kernel (transition K h)

/-- The native finite-window inclusion into the original larger prefix. -/
abbrev windowι {p q : ℕ} (h : p ≤ q) : window K h ⟶ stage K q :=
  kernel.ι (transition K h)

/-- The original tail projects to the window through the next actual prefix projection. -/
def windowProjection {p q : ℕ} (h : p ≤ q) : tail K p ⟶ window K h :=
  kernel.lift (transition K h) (tailι K p ≫ projection K q) (by
    rw [Category.assoc, projection_transition, tailι_projection])

/-- The actual window projection retains the original total and prefix coordinates. -/
@[reassoc (attr := simp)]
theorem windowProjection_ι {p q : ℕ} (h : p ≤ q) :
    windowProjection K h ≫ windowι K h = tailι K p ≫ projection K q := by
  simp only [windowProjection, windowι, kernel.lift_ι]

/-- The original window is the pullback of the larger prefix projection. -/
theorem windowProjection_isPullback {p q : ℕ} (h : p ≤ q) :
    IsPullback (tailι K p) (windowProjection K h) (projection K q) (windowι K h) := by
  apply IsPullback.mk' (windowProjection_ι K h).symm
  · intro A f g hι hwindow
    exact (cancel_mono (tailι K p)).1 hι
  · intro A a b hab
    have ha : a ≫ projection K p = 0 := by
      rw [← projection_transition K h, ← Category.assoc, hab,
        Category.assoc, kernel.condition, Limits.comp_zero]
    let l : A ⟶ tail K p := kernel.lift (projection K p) a ha
    have hl : l ≫ tailι K p = a := kernel.lift_ι (projection K p) a ha
    refine ⟨l, hl, ?_⟩
    apply (cancel_mono (windowι K h)).1
    rw [Category.assoc, windowProjection_ι, ← Category.assoc, hl]
    exact hab

/-- Every original window projection is epic. -/
instance windowProjection_epi {p q : ℕ} (h : p ≤ q) : Epi (windowProjection K h) := by
  rw [← (windowProjection_isPullback K h).isoPullback_hom_snd]
  infer_instance

/-- The larger tail is killed by the actual finite-window projection. -/
@[reassoc (attr := simp)]
theorem tailMap_windowProjection {p q : ℕ} (h : p ≤ q) :
    tailMap K h ≫ windowProjection K h = 0 := by
  apply (cancel_mono (windowι K h)).1
  rw [Category.assoc, windowProjection_ι, ← Category.assoc, tailMap_ι,
    tailι_projection, Limits.zero_comp]

/-- The actual larger tail is a kernel of the original finite-window projection. -/
def tailMapIsWindowKernel {p q : ℕ} (h : p ≤ q) :
    IsLimit (KernelFork.ofι (tailMap K h) (tailMap_windowProjection K h)) := by
  apply KernelFork.IsLimit.ofι'
  intro A k hk
  have hk' : (k ≫ tailι K p) ≫ projection K q = 0 := by
    rw [Category.assoc, ← windowProjection_ι K h, ← Category.assoc, hk,
      Limits.zero_comp]
  let l : A ⟶ tail K q := kernel.lift (projection K q) (k ≫ tailι K p) hk'
  refine ⟨l, ?_⟩
  apply (cancel_mono (tailι K p)).1
  rw [Category.assoc, tailMap_ι]
  exact kernel.lift_ι (projection K q) (k ≫ tailι K p) hk'

/-- The original larger tail, smaller tail and finite window form the interval sequence. -/
def windowSequence {p q : ℕ} (h : p ≤ q) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (tailMap K h) (windowProjection K h) (tailMap_windowProjection K h)

/-- The finite-window sequence is exact by its actual kernel characteristic. -/
theorem windowSequence_exact {p q : ℕ} (h : p ≤ q) : (windowSequence K h).Exact :=
  ShortComplex.exact_of_f_is_kernel (windowSequence K h) (tailMapIsWindowKernel K h)

/-- The original finite-window sequence is short exact, with no expected-isomorphism premise. -/
theorem windowSequence_shortExact {p q : ℕ} (h : p ≤ q) :
    (windowSequence K h).ShortExact :=
  ShortComplex.ShortExact.mk' (windowSequence_exact K h) inferInstance inferInstance

/-- The actual window projection is a cokernel of the original larger-tail inclusion. -/
def windowProjectionIsCokernel {p q : ℕ} (h : p ≤ q) :
    IsColimit (CokernelCofork.ofπ (windowProjection K h) (tailMap_windowProjection K h)) :=
  (windowSequence_shortExact K h).gIsCokernel

/-- The categorical interval quotient of the actual tails is the original finite window. -/
def windowQuotientIso {p q : ℕ} (h : p ≤ q) :
    cokernel (tailMap K h) ≅ window K h :=
  (cokernelIsCokernel (tailMap K h)).coconePointUniqueUpToIso
    (windowProjectionIsCokernel K h)

/-- The finite-window quotient characteristic retains the actual tail projection. -/
@[reassoc (attr := simp)]
theorem windowQuotientIso_π_hom {p q : ℕ} (h : p ≤ q) :
    cokernel.π (tailMap K h) ≫ (windowQuotientIso K h).hom = windowProjection K h := by
  simp only [windowQuotientIso, IsColimit.comp_coconePointUniqueUpToIso_hom]

/-- The finite-window quotient reads the original inclusion into the larger product prefix. -/
@[reassoc]
theorem windowQuotientIso_original_projection {p q : ℕ} (h : p ≤ q) :
    cokernel.π (tailMap K h) ≫ (windowQuotientIso K h).hom ≫ windowι K h =
      tailι K p ≫ projection K q := by
  rw [← Category.assoc, windowQuotientIso_π_hom, windowProjection_ι]

/-- An adjacent actual window is the earned original signed-column kernel. -/
def adjacentWindowIso (p : ℕ) : window K (Nat.le_succ p) ≅ column K (p + 1) :=
  (columnKernelIso K p).symm

/-- The adjacent window chart retains the original signed-column inclusion. -/
@[reassoc (attr := simp)]
theorem adjacentWindowIso_hom_inclusion (p : ℕ) :
    (adjacentWindowIso K p).hom ≫ columnInclusion K p = windowι K (Nat.le_succ p) :=
  columnKernelIso_inv_inclusion K p

variable {K}
  {L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The original bicomplex map acts on the actual finite window through its prefix square. -/
def windowMap (φ : K ⟶ L) {p q : ℕ} (h : p ≤ q) : window L h ⟶ window K h :=
  kernel.map (transition L h) (transition K h) (map φ q) (map φ p)
    (transition_naturality φ h).symm

/-- The finite-window map retains the original map of larger prefixes. -/
@[reassoc (attr := simp)]
theorem windowMap_ι (φ : K ⟶ L) {p q : ℕ} (h : p ≤ q) :
    windowMap φ h ≫ windowι K h = windowι L h ≫ map φ q := by
  simp only [windowMap, windowι, kernel.map, kernel.lift_ι]

/-- Original bicomplex maps commute with the computed finite-window projection. -/
@[reassoc]
theorem windowProjection_naturality (φ : K ⟶ L) {p q : ℕ} (h : p ≤ q) :
    tailHom φ p ≫ windowProjection K h = windowProjection L h ≫ windowMap φ h := by
  apply (cancel_mono (windowι K h)).1
  calc
    _ = tailι L p ≫ totalMap φ ≫ projection K q := by
      rw [Category.assoc, windowProjection_ι, ← Category.assoc, tailHom_ι]
    _ = tailι L p ≫ projection L q ≫ map φ q := by
      rw [Category.assoc, projection_naturality]
    _ = windowProjection L h ≫ windowι L h ≫ map φ q := by
      rw [← Category.assoc, windowProjection_ι]
    _ = _ := by
      rw [Category.assoc, ← windowMap_ι, ← Category.assoc]

/-- The original map between interval quotients of the actual tails. -/
def windowQuotientMap (φ : K ⟶ L) {p q : ℕ} (h : p ≤ q) :
    cokernel (tailMap L h) ⟶ cokernel (tailMap K h) :=
  cokernel.map (tailMap L h) (tailMap K h) (tailHom φ q) (tailHom φ p)
    (tailMap_naturality φ h).symm

/-- The actual finite-window quotient chart is natural in the original bicomplex. -/
@[reassoc]
theorem windowQuotientIso_naturality (φ : K ⟶ L) {p q : ℕ} (h : p ≤ q) :
    windowQuotientMap φ h ≫ (windowQuotientIso K h).hom =
      (windowQuotientIso L h).hom ≫ windowMap φ h := by
  apply (cancel_epi (cokernel.π (tailMap L h))).1
  simp only [windowQuotientMap, cokernel.map, cokernel.π_desc_assoc, Category.assoc,
    windowQuotientIso_π_hom]
  rw [← Category.assoc, windowQuotientIso_π_hom]
  exact windowProjection_naturality φ h

end HomologicalComplex₂.FirstQuadrantProductPrefix
