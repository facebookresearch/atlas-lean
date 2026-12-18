/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalExchange

/-!
# Actual mapped-difference cokernel cofinal cubes for arbitrary transformations

A transformation between additive coefficient functors induces native
maps on the actual cokernels of their images of the original difference.
Naturality with the finite-defect restriction gives one face; the original
product comparison transformation and cofinal exchange give the other
faces. This retains a noninvertible transformation and all original objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **Actual mapped-difference cokernel map of an arbitrary coefficient transformation.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
For monotone $s$, put $s^*A=A\circ s^{op}$; $R_s,Q_s:P_A\to P_{s^*A}$ are the
original product/finite-defect maps. Their images give $\lambda_{F,s}$ on raw mapped cokernels.
A monotone upper $t$ satisfies $n\le s(t(n))$ and gives the original back $\mu_{F,s,t}$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$; its least upper index is denoted by $t$.
Also fix additive $G:C\to D$ and arbitrary $\theta:F\to G$;
$\Theta_A$ is its native map on $\operatorname{coker}(F(D_A))$.

Fix additive $F,G:C\to D$, arbitrary $\theta:F\to G$, inverse $A$, countable products
in the two preadditive categories, and cokernels of $F(D_A),G(D_A)$.
The native square of $\theta_{P_A}$ induces
$\Theta_A:\operatorname{coker}(F(D_A))\to\operatorname{coker}(G(D_A))$.
No invertibility or cokernel preservation is assumed.

Source: derived here.
-/
def mappedDifferenceCokernelTransformation (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (G.map (sequentialDifference A))] :
    cokernel (F.map (sequentialDifference A)) ⟶ cokernel (G.map (sequentialDifference A)) :=
  cokernel.map (F.map (sequentialDifference A)) (G.map (sequentialDifference A))
    (θ.app (sequentialProduct A)) (θ.app (sequentialProduct A))
    (θ.naturality (sequentialDifference A))

/-- **The actual coefficient-transformation map retains its native quotient readout.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
For monotone $s$, put $s^*A=A\circ s^{op}$; $R_s,Q_s:P_A\to P_{s^*A}$ are the
original product/finite-defect maps. Their images give $\lambda_{F,s}$ on raw mapped cokernels.
A monotone upper $t$ satisfies $n\le s(t(n))$ and gives the original back $\mu_{F,s,t}$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$; its least upper index is denoted by $t$.
Also fix additive $G:C\to D$ and arbitrary $\theta:F\to G$;
$\Theta_A$ is its native map on $\operatorname{coker}(F(D_A))$.

Fix $C,D,F,G,\theta,A$ and the two mapped difference cokernels as above.
Then $\pi_{F(D_A)};\Theta_A=\theta_{P_A};\pi_{G(D_A)}$.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceCokernelTransformation_projection (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (G.map (sequentialDifference A))] :
    cokernel.π (F.map (sequentialDifference A)) ≫
        mappedDifferenceCokernelTransformation θ A =
      θ.app (sequentialProduct A) ≫ cokernel.π (G.map (sequentialDifference A)) := by
  simp only [mappedDifferenceCokernelTransformation, cokernel.map, cokernel.π_desc]

/-- **Actual finite cofinal cokernel maps commute with every coefficient transformation.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
For monotone $s$, put $s^*A=A\circ s^{op}$; $R_s,Q_s:P_A\to P_{s^*A}$ are the
original product/finite-defect maps. Their images give $\lambda_{F,s}$ on raw mapped cokernels.
A monotone upper $t$ satisfies $n\le s(t(n))$ and gives the original back $\mu_{F,s,t}$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$; its least upper index is denoted by $t$.
Also fix additive $G:C\to D$ and arbitrary $\theta:F\to G$;
$\Theta_A$ is its native map on $\operatorname{coker}(F(D_A))$.

Fix $C,D,F,G,\theta,A$ as above, monotone $s$, and the four mapped difference cokernels.
The actual maps satisfy
$\Theta_A;\lambda_{G,s}=\lambda_{F,s};\Theta_{s^*A}$.
This uses native naturality of $\theta$ on the original finite-defect map $Q_s$.

Source: derived here.
-/
theorem mappedDifferenceCokernelTransformation_cofinal (θ : F ⟶ G)
    (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (G.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))]
    [HasCokernel (G.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceCokernelTransformation θ A ≫
        mappedDifferenceCofinalCokernelMap G s hs A =
      mappedDifferenceCofinalCokernelMap F s hs A ≫
        mappedDifferenceCokernelTransformation θ (hs.functor.op ⋙ A) := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
  simp only [Category.assoc, mappedDifferenceCokernelTransformation_projection_assoc,
    mappedDifferenceCokernelTransformation_projection,
    mappedDifferenceCofinalCokernelMap_projection_assoc,
      mappedDifferenceCofinalCokernelMap_projection]
  have h := congrArg
    (fun q => q ≫ cokernel.π (G.map (sequentialDifference (hs.functor.op ⋙ A))))
    (θ.naturality (defectRestriction s hs A)).symm
  simpa only [Category.assoc] using h

/-- **Actual three-face raw-cokernel cofinal transformation cube.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
For monotone $s$, put $s^*A=A\circ s^{op}$; $R_s,Q_s:P_A\to P_{s^*A}$ are the
original product/finite-defect maps. Their images give $\lambda_{F,s}$ on raw mapped cokernels.
A monotone upper $t$ satisfies $n\le s(t(n))$ and gives the original back $\mu_{F,s,t}$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$; its least upper index is denoted by $t$.
Also fix additive $G:C\to D$ and arbitrary $\theta:F\to G$;
$\Theta_A$ is its native map on $\operatorname{coker}(F(D_A))$.

Fix $C,D,F,G,\theta,A,s$ as above with the four mapped difference cokernels and
the original differences of $AF,AG,s^*(AG)$ having cokernels. Write
$\chi_{F,A}$ for the actual product-induced comparison and
$L(A\theta)$ for the original raw cokernel map of $A\theta$.
Then $\Theta_A;\lambda_{G,s};\chi_{G,s^*A}
=\chi_{F,A};L(A\theta);\lambda_s^{AG}$.
The actual cube requires no expected equality or invertible transformation premise.

Source: derived here.
-/
theorem mappedDifferenceCokernelTransformation_cube (θ : F ⟶ G)
    (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (G.map (sequentialDifference A))]
    [HasCokernel (G.map (sequentialDifference (hs.functor.op ⋙ A)))]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (A ⋙ G))]
    [HasCokernel (sequentialDifference (hs.functor.op ⋙ A ⋙ G))] :
    mappedDifferenceCokernelTransformation θ A ≫ mappedDifferenceCofinalCokernelMap G s hs A ≫
        mappedDifferenceCokernelComparison G (hs.functor.op ⋙ A) =
      mappedDifferenceCokernelComparison F A ≫
        cokernel.map (sequentialDifference (A ⋙ F)) (sequentialDifference (A ⋙ G))
          (sequentialProductMap (Functor.whiskerLeft A θ))
          (sequentialProductMap (Functor.whiskerLeft A θ))
          (sequentialDifference_naturality (Functor.whiskerLeft A θ)).symm ≫
        cokernel.map (sequentialDifference (A ⋙ G))
          (sequentialDifference (hs.functor.op ⋙ A ⋙ G))
          (productRestriction hs.functor.op (A ⋙ G)) (defectRestriction s hs (A ⋙ G))
          (difference_defectRestriction s hs (A ⋙ G)) := by
  have hG := mappedDifferenceCofinalCokernel_exchange G s hs A
  have hθ := mappedDifferenceCokernelComparison_transformation θ A
  calc
    _ = mappedDifferenceCokernelTransformation θ A ≫
        mappedDifferenceCokernelComparison G A ≫
        cokernel.map (sequentialDifference (A ⋙ G))
          (sequentialDifference (hs.functor.op ⋙ A ⋙ G))
          (productRestriction hs.functor.op (A ⋙ G)) (defectRestriction s hs (A ⋙ G))
          (difference_defectRestriction s hs (A ⋙ G)) := by
      exact congrArg (fun q => mappedDifferenceCokernelTransformation θ A ≫ q) hG
    _ = _ := by
      simpa only [mappedDifferenceCokernelTransformation, Category.assoc] using
        congrArg
          (fun q => q ≫ cokernel.map (sequentialDifference (A ⋙ G))
            (sequentialDifference (hs.functor.op ⋙ A ⋙ G))
            (productRestriction hs.functor.op (A ⋙ G)) (defectRestriction s hs (A ⋙ G))
            (difference_defectRestriction s hs (A ⋙ G))) hθ

end CategoryTheory.Limits
