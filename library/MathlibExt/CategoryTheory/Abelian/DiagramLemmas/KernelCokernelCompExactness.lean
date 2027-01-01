/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompShortExact
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompNaturality

/-!
# The common exactness obstruction of the kernel and cokernel rows

For original composable maps `f` and `g`, the native connecting map is the
negative of `kernel.ι g ≫ cokernel.π f`. The first three and last three terms
of the native six-term sequence are short exact precisely when that actual
map is zero. An epimorphic first map or monomorphic second map implies this
criterion. Original pairs of commuting squares retain the connecting map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The actual common obstruction is the kernel inclusion followed by the first quotient map. -/
def kernelCokernelCompObstruction : kernel g ⟶ cokernel f :=
  kernel.ι g ≫ cokernel.π f

/-- The native connecting map retains the original negative sign on the common obstruction. -/
lemma kernelCokernelCompSequence_delta :
    kernelCokernelCompSequence.δ f g = -kernelCokernelCompObstruction f g := by
  simpa only [kernelCokernelCompSequence.δ_fac, Preadditive.neg_comp,
    kernelCokernelCompObstruction]

/-- The native connecting map vanishes precisely when the displayed obstruction vanishes. -/
lemma kernelCokernelCompSequence_delta_eq_zero_iff :
    kernelCokernelCompSequence.δ f g = 0 ↔ kernelCokernelCompObstruction f g = 0 := by
  rw [kernelCokernelCompSequence_delta, neg_eq_zero]

/-- An epimorphic first map has a zero obstruction target. -/
lemma kernelCokernelCompObstruction_eq_zero_of_epi [Epi f] :
    kernelCokernelCompObstruction f g = 0 :=
  (isZero_cokernel_of_epi f).eq_of_tgt _ _

/-- A monomorphic second map has a zero obstruction source. -/
lemma kernelCokernelCompObstruction_eq_zero_of_mono [Mono g] :
    kernelCokernelCompObstruction f g = 0 :=
  (isZero_kernel_of_mono g).eq_of_src _ _

/-- The kernel row is short exact exactly when the actual common obstruction is zero. -/
theorem kernelCompShortComplex_shortExact_iff_obstruction :
    (kernelCompShortComplex f g).ShortExact ↔ kernelCokernelCompObstruction f g = 0 := by
  constructor
  · intro h
    have hz := ((kernelCokernelCompSequence_exact f g).sc 1).zero
    change (kernelCompShortComplex f g).g ≫ kernelCokernelCompSequence.δ f g = 0 at hz
    haveI : Epi (kernelCompShortComplex f g).g := h.epi_g
    have hd : kernelCokernelCompSequence.δ f g = 0 := by
      apply (cancel_epi (kernelCompShortComplex f g).g).mp
      simpa only [comp_zero] using hz
    exact (kernelCokernelCompSequence_delta_eq_zero_iff f g).mp hd
  · intro h
    have hd : kernelCokernelCompSequence.δ f g = 0 :=
      (kernelCokernelCompSequence_delta_eq_zero_iff f g).mpr h
    refine { exact := kernelCompShortComplex_exact f g, mono_f := by infer_instance, epi_g := ?_ }
    let T := kernelCokernelCompSequence f g
    let hT := kernelCokernelCompSequence_exact f g
    have hz : T.map' 2 3 = 0 := hd
    exact (hT.exact 1).epi_f hz

/-- The cokernel row is short exact exactly when the same original obstruction is zero. -/
theorem cokernelCompShortComplex_shortExact_iff_obstruction :
    (cokernelCompShortComplex f g).ShortExact ↔ kernelCokernelCompObstruction f g = 0 := by
  constructor
  · intro h
    have hz := ((kernelCokernelCompSequence_exact f g).sc 2).zero
    change kernelCokernelCompSequence.δ f g ≫ (cokernelCompShortComplex f g).f = 0 at hz
    haveI : Mono (cokernelCompShortComplex f g).f := h.mono_f
    have hd : kernelCokernelCompSequence.δ f g = 0 := by
      apply (cancel_mono (cokernelCompShortComplex f g).f).mp
      simpa only [zero_comp] using hz
    exact (kernelCokernelCompSequence_delta_eq_zero_iff f g).mp hd
  · intro h
    have hd : kernelCokernelCompSequence.δ f g = 0 :=
      (kernelCokernelCompSequence_delta_eq_zero_iff f g).mpr h
    refine { exact := cokernelCompShortComplex_exact f g, mono_f := ?_, epi_g := ?_ }
    · let T := kernelCokernelCompSequence f g
      let hT := kernelCokernelCompSequence_exact f g
      have hz : T.map' 2 3 = 0 := hd
      exact (hT.exact 2).mono_g hz
    · change Epi ((kernelCokernelCompSequence f g).map' 4 5)
      infer_instance

/-- The two endpoint triples are short exact under precisely the same obstruction criterion. -/
theorem kernelCompShortComplex_shortExact_iff_cokernel :
    (kernelCompShortComplex f g).ShortExact ↔ (cokernelCompShortComplex f g).ShortExact := by
  rw [kernelCompShortComplex_shortExact_iff_obstruction,
    cokernelCompShortComplex_shortExact_iff_obstruction]

variable {X' Y' Z' : C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

/-- Original component squares intertwine the displayed kernel-to-cokernel obstruction. -/
lemma kernelCokernelCompObstruction_naturality (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    kernel.map g g' b c hg ≫ kernelCokernelCompObstruction f' g' =
      kernelCokernelCompObstruction f g ≫ cokernel.map f f' a b hf := by
  simp [kernelCokernelCompObstruction, kernel.map, cokernel.map, Category.assoc]

/-- The native negative connecting maps commute with the original kernel and cokernel maps. -/
lemma kernelCokernelCompSequence_delta_naturality (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    kernel.map g g' b c hg ≫ kernelCokernelCompSequence.δ f' g' =
      kernelCokernelCompSequence.δ f g ≫ cokernel.map f f' a b hf := by
  rw [kernelCokernelCompSequence_delta, kernelCokernelCompSequence_delta,
    Preadditive.comp_neg, Preadditive.neg_comp,
    kernelCokernelCompObstruction_naturality f g a b c hf hg]

end CategoryTheory
