/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalDoubleKernelCokernelBoundary
public import MathlibExt.Algebra.Homology.OriginalDoubleCoefficientRowFunctor
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Actual kernel-to-cokernel boundary naturality for original coefficient diagrams

A commuting square of original short exact coefficient rows induces an
actual native map of double rows. Native connecting-map naturality and
the constructed kernel/cokernel charts prove naturality of the original
kernel-to-cokernel boundary. The input is the original diagram square,
not an expected boundary square, and its coefficient maps need not be Isos.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₀ S₁ T₀ T₁ : ShortComplex C}
  {ψ : S₀ ⟶ S₁} {φ : T₀ ⟶ T₁}

/-- **Actual original kernel-to-cokernel boundary is natural in arbitrary coefficient diagrams.**
Local data: $C$ is abelian with independent universes and the named $S_0,S_1,T_0,T_1$
are original short complexes with short exactness proofs only where supplied.
The diagrams $\psi:S_0\to S_1$, $\phi:T_0\to T_1$ are actual; $f_i=\psi.\tau_i$.
Native double rows and the constructed degree-zero/one charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$.

Fix abelian $C$, original short exact rows $S_0,S_1,T_0,T_1$ with proofs $h_0,h_1,k_0,k_1$,
actual diagrams $\psi:S_0\to S_1$, $\phi:T_0\to T_1$ and
$\alpha:S_0\to T_0$, $\beta:S_1\to T_1$ with $\psi;\beta=\alpha;\phi$.
For the actual constructed boundaries, the original maps satisfy
$\partial_\psi;L(\alpha_1,\beta_1)=K(\alpha_3,\beta_3);\partial_\phi$.
The native double-row map and connecting naturality earn this square;
no invertibility or desired boundary equality is an input.

Source: derived here.
-/
theorem originalDoubleKernelCokernelBoundary_naturality
    (α : S₀ ⟶ T₀) (β : S₁ ⟶ T₁) (w : ψ ≫ β = α ≫ φ)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact)
    (k₀ : T₀.ShortExact) (k₁ : T₁.ShortExact) :
    originalDoubleKernelCokernelBoundary ψ h₀ h₁ ≫
        cokernel.map ψ.τ₁ φ.τ₁ α.τ₁ β.τ₁
          (by simpa only [ShortComplex.comp_τ₁] using
            congrArg (fun q : S₀ ⟶ T₁ => q.τ₁) w) =
      kernel.map ψ.τ₃ φ.τ₃ α.τ₃ β.τ₃
          (by simpa only [ShortComplex.comp_τ₃] using
            congrArg (fun q : S₀ ⟶ T₁ => q.τ₃) w) ≫
        originalDoubleKernelCokernelBoundary φ k₀ k₁ := by
  let χ := originalDoubleRowMap α β w
  let hψ := originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁
  let hφ := originalDoubleShortComplexOfHom_shortExact φ k₀ k₁
  let δψ := hψ.δ (0 : ℤ) 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let δφ := hφ.δ (0 : ℤ) 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let L := cokernel.map ψ.τ₁ φ.τ₁ α.τ₁ β.τ₁
    (by simpa only [ShortComplex.comp_τ₁] using congrArg (fun q : S₀ ⟶ T₁ => q.τ₁) w)
  let K := kernel.map ψ.τ₃ φ.τ₃ α.τ₃ β.τ₃
    (by simpa only [ShortComplex.comp_τ₃] using congrArg (fun q : S₀ ⟶ T₁ => q.τ₃) w)
  have hL : homologyMap χ.τ₁ 1 ≫ (doubleHomologyOneCokernel φ.τ₁).hom =
      (doubleHomologyOneCokernel ψ.τ₁).hom ≫ L := by
    have h := doubleHomologyOneCokernel_naturality χ.τ₁
    simpa only [χ, originalDoubleRowMap, originalDoubleRowMapOne,
      doubleOriginalArrowMap_read_cokernel, L] using h
  have hK : homologyMap χ.τ₃ 0 ≫ (doubleHomologyZeroKernel φ.τ₃).hom =
      (doubleHomologyZeroKernel ψ.τ₃).hom ≫ K := by
    have h := doubleHomologyZeroKernel_naturality χ.τ₃
    simpa only [χ, originalDoubleRowMap, originalDoubleRowMapThree,
      doubleOriginalArrowMap_read_kernel, K] using h
  have hδ : δψ ≫ homologyMap χ.τ₁ 1 = homologyMap χ.τ₃ 0 ≫ δφ :=
    HomologySequence.δ_naturality χ hψ hφ 0 1
      (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  apply (cancel_epi (doubleHomologyZeroKernel ψ.τ₃).hom).1
  change (doubleHomologyZeroKernel ψ.τ₃).hom ≫
      (originalDoubleKernelCokernelBoundary ψ h₀ h₁ ≫ L) =
    (doubleHomologyZeroKernel ψ.τ₃).hom ≫
      (K ≫ originalDoubleKernelCokernelBoundary φ k₀ k₁)
  have hs :
      (doubleHomologyZeroKernel ψ.τ₃).hom ≫
          (originalDoubleKernelCokernelBoundary ψ h₀ h₁ ≫ L) =
        δψ ≫ homologyMap χ.τ₁ 1 ≫ (doubleHomologyOneCokernel φ.τ₁).hom := by
    calc
      _ = δψ ≫ ((doubleHomologyOneCokernel ψ.τ₁).hom ≫ L) := by
        rw [← Category.assoc, originalDoubleKernelCokernelBoundary_chart, Category.assoc]
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun q => δψ ≫ q) hL.symm
  have ht :
      (doubleHomologyZeroKernel ψ.τ₃).hom ≫
          (K ≫ originalDoubleKernelCokernelBoundary φ k₀ k₁) =
        homologyMap χ.τ₃ 0 ≫ δφ ≫ (doubleHomologyOneCokernel φ.τ₁).hom := by
    calc
      _ = homologyMap χ.τ₃ 0 ≫ (doubleHomologyZeroKernel φ.τ₃).hom ≫
          originalDoubleKernelCokernelBoundary φ k₀ k₁ := by
        simpa only [Category.assoc] using
          congrArg (fun q => q ≫ originalDoubleKernelCokernelBoundary φ k₀ k₁) hK.symm
      _ = _ := by
        rw [Category.assoc, originalDoubleKernelCokernelBoundary_chart]
  have hm :
      δψ ≫ homologyMap χ.τ₁ 1 ≫ (doubleHomologyOneCokernel φ.τ₁).hom =
        homologyMap χ.τ₃ 0 ≫ δφ ≫ (doubleHomologyOneCokernel φ.τ₁).hom := by
    simpa only [Category.assoc] using
      congrArg (fun q => q ≫ (doubleHomologyOneCokernel φ.τ₁).hom) hδ
  exact hs.trans (hm.trans ht.symm)

end HomologicalComplex
