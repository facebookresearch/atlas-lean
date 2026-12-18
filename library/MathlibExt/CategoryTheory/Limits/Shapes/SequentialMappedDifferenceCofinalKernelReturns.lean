/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalKernels

/-!
# Actual finite cofinal return identities on kernels of mapped differences

The positive source and negative selected original finite returns
give inverse identities on the actual kernels of mapped differences.
The mapped source derivatives vanish after the native kernel inclusions.
This constructs a native cofinal kernel Iso without assuming exact
products, kernel preservation or a desired comparison Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual source return on the kernel of the mapped original difference.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
For monotone $s$, let $s^*A=A\circ s^{op}$, with original product/defect maps $R_s,Q_s$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$ and $t$ denotes its least upper index.
Any other upper choice $u$ is monotone and satisfies $n\le s(u(n))$.
The actual kernel maps $\lambda^0_{F,s},\mu^0_{F,s,t}$ use $F(R_s)$ and $F(R_b)$.
Only the individual kernels displayed in the statement are assumed.

Fix $C,D,F,A$ as above, monotone cofinal $s$ and its least upper index $t$,
with the two displayed mapped-difference kernels. The actual native maps satisfy
$\lambda^0_{F,s};\mu^0_{F,s,t}=1_{\operatorname{ker}(F(D_A))}$.
The positive source derivative is killed by the original mapped kernel inclusion.

Source: derived here.
-/
theorem mappedDifferenceCofinalKernel_source_return (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceCofinalKernelMap F s hs A ≫
        mappedDifferenceBackKernelMap F s (leastCofinalIndex s hc) hs
          (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A =
      𝟙 (kernel (F.map (sequentialDifference A))) := by
  apply (cancel_mono (kernel.ι (F.map (sequentialDifference A)))).1
  simp only [Category.assoc, mappedDifferenceBackKernelMap_inclusion,
    mappedDifferenceCofinalKernelMap_inclusion_assoc, Category.id_comp]
  have hreturn := nativeCofinalSourceReturn_left s hs hc A
  have hpair :
      productRestriction hs.functor.op A ≫
        cofinalProductBack s (leastCofinalIndex s hc) hs
          (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A =
      𝟙 (sequentialProduct A) +
        sequentialDifference A ≫ nativeCofinalSourceReturnHomotopy s hs hc A := by
    rw [hreturn]
    abel
  rw [← F.map_comp, hpair, F.map_add, F.map_id, Preadditive.comp_add,
    Category.comp_id, F.map_comp, ← Category.assoc, kernel.condition, zero_comp, add_zero]

/-- **Actual selected return on the kernel of the mapped cofinal difference.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
For monotone $s$, let $s^*A=A\circ s^{op}$, with original product/defect maps $R_s,Q_s$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$ and $t$ denotes its least upper index.
Any other upper choice $u$ is monotone and satisfies $n\le s(u(n))$.
The actual kernel maps $\lambda^0_{F,s},\mu^0_{F,s,t}$ use $F(R_s)$ and $F(R_b)$.
Only the individual kernels displayed in the statement are assumed.

Fix $C,D,F,A,s,t$ and the two mapped-difference kernels as above.
Then $\mu^0_{F,s,t};\lambda^0_{F,s}=1_{\operatorname{ker}(F(D_{s^*A}))}$.
The actual negative selected source derivative vanishes after the native selected kernel inclusion.

Source: derived here.
-/
theorem mappedDifferenceCofinalKernel_selected_return (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceBackKernelMap F s (leastCofinalIndex s hc) hs
        (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A ≫
      mappedDifferenceCofinalKernelMap F s hs A =
    𝟙 (kernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))) := by
  apply (cancel_mono (kernel.ι (F.map (sequentialDifference (hs.functor.op ⋙ A))))).1
  simp only [Category.assoc, mappedDifferenceCofinalKernelMap_inclusion,
    mappedDifferenceBackKernelMap_inclusion_assoc, Category.id_comp]
  have hreturn := nativeCofinalSelectedReturn_left s hs hc A
  have hpair :
      cofinalProductBack s (leastCofinalIndex s hc) hs
          (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A ≫
        productRestriction hs.functor.op A =
      𝟙 (sequentialProduct (hs.functor.op ⋙ A)) +
        sequentialDifference (hs.functor.op ⋙ A) ≫
          nativeCofinalSelectedReturnHomotopy s hs hc A := by
    rw [hreturn]
    abel
  rw [← F.map_comp, hpair, F.map_add, F.map_id, Preadditive.comp_add,
    Category.comp_id, F.map_comp, ← Category.assoc, kernel.condition, zero_comp, add_zero]

/-- **Actual native cofinal Iso of mapped original difference kernels.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
For monotone $s$, let $s^*A=A\circ s^{op}$, with original product/defect maps $R_s,Q_s$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$ and $t$ denotes its least upper index.
Any other upper choice $u$ is monotone and satisfies $n\le s(u(n))$.
The actual kernel maps $\lambda^0_{F,s},\mu^0_{F,s,t}$ use $F(R_s)$ and $F(R_b)$.
Only the individual kernels displayed in the statement are assumed.

Fix $C,D,F,A,s,t$ and the two actual mapped-difference kernels as above.
The constructed native Iso
$\operatorname{ker}(F(D_A))\cong\operatorname{ker}(F(D_{s^*A}))$
has original product-restriction forward map and least-upper product-back inverse.
Both identities come from the signed finite original returns.

Source: derived here.
-/
def mappedDifferenceCofinalKernelIso (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    kernel (F.map (sequentialDifference A)) ≅
      kernel (F.map (sequentialDifference (hs.functor.op ⋙ A))) where
  hom := mappedDifferenceCofinalKernelMap F s hs A
  inv := mappedDifferenceBackKernelMap F s (leastCofinalIndex s hc) hs
    (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A
  hom_inv_id := mappedDifferenceCofinalKernel_source_return F s hs hc A
  inv_hom_id := mappedDifferenceCofinalKernel_selected_return F s hs hc A

/-- **Every actual upper choice is the mapped cofinal kernel inverse.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
For monotone $s$, let $s^*A=A\circ s^{op}$, with original product/defect maps $R_s,Q_s$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$ and $t$ denotes its least upper index.
Any other upper choice $u$ is monotone and satisfies $n\le s(u(n))$.
The actual kernel maps $\lambda^0_{F,s},\mu^0_{F,s,t}$ use $F(R_s)$ and $F(R_b)$.
Only the individual kernels displayed in the statement are assumed.

Fix $C,D,F,A,s$ and the two mapped kernels as above, with monotone $u$
and $n\le s(u(n))$. The actual original upper-back kernel map equals
the constructed cofinal kernel Iso inverse by the native finite choice homotopy.

Source: derived here.
-/
theorem mappedDifferenceCofinalKernelIso_inv_any (s u : ℕ → ℕ)
    (hs : Monotone s) (hu : Monotone u) (hc : ∀ n, ∃ k, n ≤ s k)
    (hU : ∀ n, n ≤ s (u n)) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    (mappedDifferenceCofinalKernelIso F s hs hc A).inv =
      mappedDifferenceBackKernelMap F s u hs hu hU A :=
  mappedDifferenceBackKernelMap_choice F s (leastCofinalIndex s hc) u hs
    (leastCofinalIndex_monotone s hc) hu (leastCofinalIndex_spec s hc) hU A

end CategoryTheory.Limits
