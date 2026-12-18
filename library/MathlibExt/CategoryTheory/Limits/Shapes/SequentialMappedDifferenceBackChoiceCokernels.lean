/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalExchange
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalBackChoiceHomotopy

/-!
# Actual mapped-difference cokernel backs and arbitrary upper-choice coherence

The original upper product/defect backs give maps between the raw
cokernels of mapped differences. The finite difference between two upper
choices is killed by the actual target quotient, proving equality of
the native maps without identifying their product components. All maps
remain natural under the existing additive-functor product comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual upper back on cokernels of mapped original differences.**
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

Fix inverse $A:\mathbb N^{op}\to C$, additive $F:C\to D$ and monotone schedules $s,t$
with $n\le s(t(n))$. The actual product/defect backs $R_b,Q_b:P_{s^*A}\to P_A$
satisfy $D_{s^*A}Q_b=R_bD_A$. When the two mapped differences have cokernels,
their images define $\mu_{F,s,t}:\operatorname{coker}(F(D_{s^*A}))\to
\operatorname{coker}(F(D_A))$, without cofinality or preservation premises.

Source: derived here.
-/
def mappedDifferenceBackCokernelMap (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    cokernel (F.map (sequentialDifference (hs.functor.op ⋙ A))) ⟶
      cokernel (F.map (sequentialDifference A)) :=
  cokernel.map (F.map (sequentialDifference (hs.functor.op ⋙ A)))
    (F.map (sequentialDifference A))
    (F.map (cofinalProductBack s t hs ht hT A))
    (F.map (cofinalDefectBack s t hs ht hT A))
    (by simpa only [← F.map_comp] using
      F.congr_map (difference_cofinalDefectBack s t hs ht hT A))

/-- **The actual mapped back retains the original finite-defect quotient characteristic.**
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

Fix $C,D,F,A,s,t,R_b,Q_b$ and the two mapped cokernels as above.
Then $\pi_{F(D_{s^*A})};\mu_{F,s,t}=F(Q_b);\pi_{F(D_A)}$.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceBackCokernelMap_projection (s t : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    cokernel.π (F.map (sequentialDifference (hs.functor.op ⋙ A))) ≫
        mappedDifferenceBackCokernelMap F s t hs ht hT A =
      F.map (cofinalDefectBack s t hs ht hT A) ≫
        cokernel.π (F.map (sequentialDifference A)) := by
  simp only [mappedDifferenceBackCokernelMap, cokernel.map, cokernel.π_desc]

/-- **Every two actual upper choices induce the same mapped-difference cokernel back.**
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

Fix $C,D,F,A,s$ as above and monotone $t,u$ with $n\le s(t(n))$ and $n\le s(u(n))$.
Assume only the two mapped difference cokernels exist. Then
$\mu_{F,s,t}=\mu_{F,s,u}$, since the actual finite choice map $H$ satisfies
$HD_A=Q_{b,u}-Q_{b,t}$ and $F(H)F(D_A)$ is killed by the target quotient.

Source: derived here.
-/
theorem mappedDifferenceBackCokernelMap_choice (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (hT : ∀ n, n ≤ s (t n)) (hU : ∀ n, n ≤ s (u n)) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceBackCokernelMap F s t hs ht hT A =
      mappedDifferenceBackCokernelMap F s u hs hu hU A := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference (hs.functor.op ⋙ A))))).1
  rw [mappedDifferenceBackCokernelMap_projection, mappedDifferenceBackCokernelMap_projection]
  have h := congrArg
    (fun q => F.map q ≫ cokernel.π (F.map (sequentialDifference A)))
    (cofinalBackChoiceHomotopy_right s t u hs ht hu hT hU A)
  have hz :
      F.map (cofinalDefectBack s u hs hu hU A) ≫
          cokernel.π (F.map (sequentialDifference A)) -
        F.map (cofinalDefectBack s t hs ht hT A) ≫
          cokernel.π (F.map (sequentialDifference A)) = 0 := by
    simpa only [F.map_comp, F.map_sub, Preadditive.sub_comp, Category.assoc,
      cokernel.condition, comp_zero] using h.symm
  exact (sub_eq_zero.mp hz).symm

end CategoryTheory.Limits
