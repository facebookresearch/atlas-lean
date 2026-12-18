/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalDoubleKernelCokernelBoundary

/-!
# Actual original kernel and cokernel row exactness through native doubles

The three original component maps of two short exact rows have native
kernel and cokernel rows. Their zero composites follow from the original
row identities, and native double-row long exactness proves exactness at
the middle objects through the constructed homology charts.
No expected snake sequence or exact coefficient functor is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₀ S₁ : ShortComplex C}

/-- **Original native component-kernel row has zero composite.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix abelian $C$, original short complexes $S_0,S_1$ and actual $\psi:S_0\to S_1$.
For $f_i=\psi.\tau_i$, the native original kernel maps
$\operatorname{ker}f_1\to\operatorname{ker}f_2\to\operatorname{ker}f_3$
have zero composite by the original source-row zero identity.

Source: derived here.
-/
theorem originalComponentKernelRow_zero (ψ : S₀ ⟶ S₁) :
    kernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂ ≫
      kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃ = 0 := by
  apply (cancel_mono (kernel.ι ψ.τ₃)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    ← Category.assoc, S₀.zero, comp_zero, zero_comp]

/-- **Original native component-cokernel row has zero composite.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix $C,S_0,S_1,\psi,f_i$ as above.
The native original cokernel maps
$\operatorname{coker}f_1\to\operatorname{coker}f_2\to\operatorname{coker}f_3$
have zero composite by the original target-row zero identity.

Source: derived here.
-/
theorem originalComponentCokernelRow_zero (ψ : S₀ ⟶ S₁) :
    cokernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂ ≫
      cokernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃ = 0 := by
  apply (cancel_epi (cokernel.π ψ.τ₁)).1
  simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc,
    ← Category.assoc, S₁.zero, comp_zero, zero_comp]

/-- **Actual exactness of the original component-kernel row.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix $C,S_0,S_1,\psi,f_i$ as above and actual short exactness proofs for both rows.
The original native row
$\operatorname{ker}f_1\to\operatorname{ker}f_2\to\operatorname{ker}f_3$
is exact through the native double-row degree-zero homology charts.

Source: derived here.
-/
theorem originalComponentKernelRow_exact (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) :
    (ShortComplex.mk (kernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂)
      (kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃)
      (originalComponentKernelRow_zero ψ)).Exact := by
  let S := originalDoubleShortComplexOfHom ψ
  let hS := originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁
  have hf := doubleHomologyZeroKernel_naturality
    (doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂)
  have hg := doubleHomologyZeroKernel_naturality
    (doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃)
  rw [doubleOriginalArrowMap_read_kernel] at hf hg
  let e :
      ShortComplex.mk (homologyMap S.f 0) (homologyMap S.g 0)
          (by rw [← homologyMap_comp, S.zero, homologyMap_zero]) ≅
        ShortComplex.mk (kernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂)
          (kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃)
          (originalComponentKernelRow_zero ψ) :=
    ShortComplex.isoMk (doubleHomologyZeroKernel ψ.τ₁) (doubleHomologyZeroKernel ψ.τ₂)
      (doubleHomologyZeroKernel ψ.τ₃)
      (by simpa only [S, originalDoubleShortComplexOfHom] using hf.symm)
      (by simpa only [S, originalDoubleShortComplexOfHom] using hg.symm)
  exact ShortComplex.exact_of_iso e (hS.homology_exact₂ 0)

/-- **Actual exactness of the original component-cokernel row.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix $C,S_0,S_1,\psi,f_i,h_0,h_1$ as above.
The original native row
$\operatorname{coker}f_1\to\operatorname{coker}f_2\to\operatorname{coker}f_3$
is exact through the native double-row degree-one homology charts.

Source: derived here.
-/
theorem originalComponentCokernelRow_exact (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) :
    (ShortComplex.mk (cokernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂)
      (cokernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃)
      (originalComponentCokernelRow_zero ψ)).Exact := by
  let S := originalDoubleShortComplexOfHom ψ
  let hS := originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁
  have hf := doubleHomologyOneCokernel_naturality
    (doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂)
  have hg := doubleHomologyOneCokernel_naturality
    (doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃)
  rw [doubleOriginalArrowMap_read_cokernel] at hf hg
  let e :
      ShortComplex.mk (homologyMap S.f 1) (homologyMap S.g 1)
          (by rw [← homologyMap_comp, S.zero, homologyMap_zero]) ≅
        ShortComplex.mk (cokernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂)
          (cokernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃)
          (originalComponentCokernelRow_zero ψ) :=
    ShortComplex.isoMk (doubleHomologyOneCokernel ψ.τ₁) (doubleHomologyOneCokernel ψ.τ₂)
      (doubleHomologyOneCokernel ψ.τ₃)
      (by simpa only [S, originalDoubleShortComplexOfHom] using hf.symm)
      (by simpa only [S, originalDoubleShortComplexOfHom] using hg.symm)
  exact ShortComplex.exact_of_iso e (hS.homology_exact₂ 1)

end HomologicalComplex
