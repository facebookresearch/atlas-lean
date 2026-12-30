/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import MathlibExt.KTheory.Waldhausen.K0.Basic
import Mathlib.Tactic.Abel
import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact
import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompShortExact

/-!
# The six-term kernel–cokernel relation in Waldhausen K₀

The native exact sequence of a composite gives four short exact sequences by factoring its
three interior maps through their images. With monomorphisms as cofibrations, their native
Waldhausen cofiber relations cancel the three auxiliary image classes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits ZeroObject

namespace WaldhausenKTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [WaldhausenCategoryWithoutGluing C]

private theorem class_of_shortExact (S : ShortComplex C) (hS : S.ShortExact)
    (hi : IsCofibration S.f) : (K0.mk S.X₂ : K0 C) = K0.mk S.X₁ + K0.mk S.X₃ := by
  have hc : IsColimit (CokernelCofork.ofπ S.g S.zero) := hS.gIsCokernel
  let _ : Epi S.g := hS.epi_g
  have comm : (0 : S.X₁ ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ S.X₃) = S.f ≫ S.g := by
    rw [zero_comp, S.zero]
  have kills (s : PushoutCocone (0 : S.X₁ ⟶ (0 : C)) S.f) : S.f ≫ s.inr = 0 := by
    simpa only [zero_comp] using s.condition.symm
  have hp : IsPushout (0 : S.X₁ ⟶ (0 : C)) S.f (0 : (0 : C) ⟶ S.X₃) S.g := by
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk comm
      (fun s => hc.desc (CokernelCofork.ofπ s.inr (kills s))) ?_ ?_ ?_)
    · intro s
      exact (isZero_zero C).eq_of_src _ _
    · intro s
      exact Cofork.IsColimit.π_desc hc
    · intro s a _ ha
      apply (cancel_epi S.g).mp
      have hdesc : S.g ≫ hc.desc (CokernelCofork.ofπ s.inr (kills s)) = s.inr :=
        Cofork.IsColimit.π_desc hc
      exact ha.trans hdesc.symm
  refine K0.mk_eq_of_cofibrationSequence (f := S.f) (g := S.g) ?_
  exact ⟨hi, (0 : S.X₁ ⟶ (0 : C)), (0 : (0 : C) ⟶ S.X₃), hp⟩

/-- Use the indicated epi–mono factorizations on the two sides of one exact triple. -/
private theorem class_of_exact_cut (S : ShortComplex C) (hS : S.Exact) {A B : C}
    (e : S.X₁ ⟶ A) (i : A ⟶ S.X₂) (p : S.X₂ ⟶ B) (j : B ⟶ S.X₃)
    (hl : e ≫ i = S.f) (hr : p ≫ j = S.g)
    [Epi e] [Mono i] [Epi p] [Mono j] (hi : IsCofibration i) :
    (K0.mk S.X₂ : K0 C) = K0.mk A + K0.mk B := by
  have hz₁ : i ≫ S.g = 0 := by
    apply (cancel_epi e).mp
    rw [← Category.assoc, hl, S.zero, comp_zero]
  have hz₂ : i ≫ p = 0 := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hr, hz₁, zero_comp]
  let U := ShortComplex.mk i S.g hz₁
  let V := ShortComplex.mk i p hz₂
  let φ : S ⟶ U :=
    { τ₁ := e
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change e ≫ i = S.f ≫ 𝟙 _
        simpa only [Category.comp_id] using hl
      comm₂₃ := by simp [U] }
  let ψ : V ⟶ U :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := j
      comm₁₂ := by simp [U, V]
      comm₂₃ := by
        change 𝟙 _ ≫ S.g = p ≫ j
        simpa only [Category.id_comp] using hr.symm }
  let _ : Epi φ.τ₁ := by change Epi e; infer_instance
  let _ : IsIso φ.τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  let _ : Mono φ.τ₃ := by change Mono (𝟙 S.X₃); infer_instance
  let _ : Epi ψ.τ₁ := by change Epi (𝟙 A); infer_instance
  let _ : IsIso ψ.τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  let _ : Mono ψ.τ₃ := by change Mono j; infer_instance
  have hU : U.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hS
  have hV : V.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hU
  have hV' : V.ShortExact :=
    { exact := hV
      mono_f := by change Mono i; infer_instance
      epi_g := by change Epi p; infer_instance }
  exact class_of_shortExact V hV' hi

/-- The literal six terms of the native kernel–cokernel sequence of a composite have
alternating sum zero in the supplied Waldhausen K₀ with mono cofibrations. -/
theorem K0.mk_kernelCokernelCompSequence {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hmono : ∀ {A B : C} (i : A ⟶ B), Mono i → IsCofibration i) :
    (K0.mk (kernel f) : K0 C) - K0.mk (kernel (f ≫ g)) + K0.mk (kernel g) -
      K0.mk (cokernel f) + K0.mk (cokernel (f ≫ g)) - K0.mk (cokernel g) = 0 := by
  let hT := kernelCokernelCompSequence_exact f g
  let d₀ := (kernelCompShortComplex f g).f
  let d₁ := (kernelCompShortComplex f g).g
  -- This is the actual signed arrow, not the positive obstruction composite:
  -- `kernelCokernelCompSequence.δ_fac` writes it as `(-kernel.ι g) ≫ cokernel.π f`.
  let d₂ := kernelCokernelCompSequence.δ f g
  let d₃ := (cokernelCompShortComplex f g).f
  let d₄ := (cokernelCompShortComplex f g).g
  let _ : Mono d₀ := kernelCompShortComplex_mono_f f g
  let _ : Epi d₄ := by
    change Epi ((kernelCokernelCompSequence f g).map' 4 5)
    infer_instance
  have h₁ : (K0.mk (kernel (f ≫ g)) : K0 C) =
      K0.mk (kernel f) + K0.mk (image d₁) := by
    have hL : (𝟙 (kernel f)) ≫ d₀ = (kernelCompShortComplex f g).f :=
      Category.id_comp d₀
    have : Epi (𝟙 (kernel f)) := ⟨fun _ _ h => by simpa only [Category.id_comp] using h⟩
    exact class_of_exact_cut (kernelCompShortComplex f g) (kernelCompShortComplex_exact f g)
      (𝟙 (kernel f)) d₀ (factorThruImage d₁) (image.ι d₁)
      hL (image.fac d₁) (hmono d₀ inferInstance)
  have h₂ : (K0.mk (kernel g) : K0 C) = K0.mk (image d₁) + K0.mk (image d₂) :=
    class_of_exact_cut (hT.sc 1) (hT.exact 1) (factorThruImage d₁) (image.ι d₁)
      (factorThruImage d₂) (image.ι d₂) (image.fac d₁) (image.fac d₂)
      (hmono (image.ι d₁) inferInstance)
  have h₃ : (K0.mk (cokernel f) : K0 C) = K0.mk (image d₂) + K0.mk (image d₃) :=
    class_of_exact_cut (hT.sc 2) (hT.exact 2) (factorThruImage d₂) (image.ι d₂)
      (factorThruImage d₃) (image.ι d₃) (image.fac d₂) (image.fac d₃)
      (hmono (image.ι d₂) inferInstance)
  have h₄ : (K0.mk (cokernel (f ≫ g)) : K0 C) =
      K0.mk (image d₃) + K0.mk (cokernel g) := by
    have hR : d₄ ≫ (𝟙 (cokernel g)) = (cokernelCompShortComplex f g).g :=
      Category.comp_id d₄
    exact class_of_exact_cut (cokernelCompShortComplex f g) (cokernelCompShortComplex_exact f g)
      (factorThruImage d₃) (image.ι d₃) d₄ (𝟙 (cokernel g))
      (image.fac d₃) hR (hmono (image.ι d₃) inferInstance)
  rw [h₁, h₂, h₃, h₄]
  abel

end WaldhausenKTheory
