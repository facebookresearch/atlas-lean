/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The middle short exact sequence of a five-term exact sequence

For exact consecutive pairs `A → B → M → D → E`, the original maps
induce a short exact sequence `cokernel(A → B) → M → kernel(D → E)`.
Both endpoint maps retain their native cokernel and kernel projection
equations. This is the categorical middle step used by the Milnor
homology sequence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B M D E : C}
  (a : A ⟶ B) (b : B ⟶ M) (c : M ⟶ D) (d : D ⟶ E)
  (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)

/-- The original middle maps factor through the cokernel on the left
and the kernel on the right. -/
def cokernelKernelMiddle : ShortComplex C :=
  ShortComplex.mk (cokernel.desc a b hab) (kernel.lift d c hcd) (by
    apply (cancel_epi (cokernel.π a)).1
    simp only [← Category.assoc, cokernel.π_desc, comp_zero]
    apply (cancel_mono (kernel.ι d)).1
    simp only [Category.assoc, kernel.lift_ι, zero_comp]
    exact hbc)

/-- The left middle map is the native descent of the original map b. -/
@[reassoc (attr := simp)]
theorem cokernelKernelMiddle_π_f :
    cokernel.π a ≫ (cokernelKernelMiddle a b c d hab hbc hcd).f = b :=
  cokernel.π_desc _ _ _

/-- The right middle map is the native lift of the original map c. -/
@[reassoc (attr := simp)]
theorem cokernelKernelMiddle_g_ι :
    (cokernelKernelMiddle a b c d hab hbc hcd).g ≫ kernel.ι d = c :=
  kernel.lift_ι _ _ _

/-- Exactness of the three original consecutive pairs gives exactness
of the factored middle short complex. -/
theorem cokernelKernelMiddle_exact
    (hmiddle : (ShortComplex.mk b c hbc).Exact) :
    (cokernelKernelMiddle a b c d hab hbc hcd).Exact := by
  have hz : b ≫ kernel.lift d c hcd = 0 := by
    apply (cancel_mono (kernel.ι d)).1
    simp only [Category.assoc, kernel.lift_ι, zero_comp]
    exact hbc
  let S := ShortComplex.mk b (kernel.lift d c hcd) hz
  let φ : S ⟶ ShortComplex.mk b c hbc :=
    { τ₁ := 𝟙 B
      τ₂ := 𝟙 M
      τ₃ := kernel.ι d
      comm₁₂ := by
        change 𝟙 B ≫ b = b ≫ 𝟙 M
        exact (Category.id_comp b).trans (Category.comp_id b).symm
      comm₂₃ := by
        change 𝟙 M ≫ c = kernel.lift d c hcd ≫ kernel.ι d
        exact (Category.id_comp c).trans (kernel.lift_ι d c hcd).symm }
  have hS : S.Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hmiddle
  let ψ : S ⟶ cokernelKernelMiddle a b c d hab hbc hcd :=
    { τ₁ := cokernel.π a
      τ₂ := 𝟙 M
      τ₃ := 𝟙 (kernel d)
      comm₁₂ := by
        change cokernel.π a ≫ cokernel.desc a b hab = b ≫ 𝟙 M
        exact (cokernel.π_desc a b hab).trans (Category.comp_id b).symm
      comm₂₃ := by
        change 𝟙 M ≫ kernel.lift d c hcd = kernel.lift d c hcd ≫ 𝟙 (kernel d)
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  letI : Epi ψ.τ₁ := (inferInstance : Epi (cokernel.π a))
  letI : IsIso ψ.τ₂ := (inferInstance : IsIso (𝟙 M))
  letI : Mono ψ.τ₃ := (inferInstance : Mono (𝟙 (kernel d)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 hS

/-- The original exactness at the two adjacent objects makes the
factored middle maps monic and epic. -/
theorem cokernelKernelMiddle_shortExact
    (hleft : (ShortComplex.mk a b hab).Exact)
    (hmiddle : (ShortComplex.mk b c hbc).Exact)
    (hright : (ShortComplex.mk c d hcd).Exact) :
    (cokernelKernelMiddle a b c d hab hbc hcd).ShortExact :=
  ShortExact.mk'
    (cokernelKernelMiddle_exact a b c d hab hbc hcd hmiddle)
    hleft.mono_cokernelDesc hright.epi_kernelLift

section Naturality

variable {A' B' M' D' E' : C}
  (a' : A' ⟶ B') (b' : B' ⟶ M') (c' : M' ⟶ D') (d' : D' ⟶ E')
  (hab' : a' ≫ b' = 0) (hbc' : b' ≫ c' = 0) (hcd' : c' ≫ d' = 0)
  (fA : A ⟶ A') (fB : B ⟶ B') (fM : M ⟶ M')
  (fD : D ⟶ D') (fE : E ⟶ E')
  (wa : a ≫ fB = fA ≫ a') (wb : b ≫ fM = fB ≫ b')
  (wc : c ≫ fD = fM ≫ c') (wd : d ≫ fE = fD ≫ d')

include wb in
/-- A map of original exact sequences preserves the original
cokernel descent on the left. -/
@[reassoc]
theorem cokernelKernelMiddle_left_naturality :
    cokernel.map a a' fA fB wa ≫ cokernel.desc a' b' hab' =
      cokernel.desc a b hab ≫ fM :=
  cokernel.map_desc a b hab a' b' hab' fA fB fM wa wb

include wc in
/-- A map of original exact sequences preserves the original kernel
lift on the right. -/
@[reassoc]
theorem cokernelKernelMiddle_right_naturality :
    fM ≫ kernel.lift d' c' hcd' =
      kernel.lift d c hcd ≫ kernel.map d d' fD fE wd :=
  (kernel.lift_map c d hcd c' d' hcd' fM fD fE wc wd).symm

include wb wc in
/-- The middle short-complex map consists of the original induced
cokernel map, middle map and induced kernel map. -/
def cokernelKernelMiddleMap :
    cokernelKernelMiddle a b c d hab hbc hcd ⟶
      cokernelKernelMiddle a' b' c' d' hab' hbc' hcd' :=
  { τ₁ := cokernel.map a a' fA fB wa
    τ₂ := fM
    τ₃ := kernel.map d d' fD fE wd
    comm₁₂ := cokernelKernelMiddle_left_naturality
      (a := a) (b := b) (hab := hab) (a' := a') (b' := b') (hab' := hab')
      (fA := fA) (fB := fB) (fM := fM) (wa := wa) (wb := wb)
    comm₂₃ := cokernelKernelMiddle_right_naturality
      (c := c) (d := d) (hcd := hcd) (c' := c') (d' := d') (hcd' := hcd')
      (fM := fM) (fD := fD) (fE := fE) (wc := wc) (wd := wd) }

end Naturality

end CategoryTheory.ShortComplex
