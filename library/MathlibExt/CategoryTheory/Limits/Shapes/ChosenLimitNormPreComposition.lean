/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitNormInitialReindexing
public import MathlibExt.CategoryTheory.Abelian.NormCompositionSequenceCoefficientComposition

/-!
# Successive native reindexing maps of actual finite norm sequences

The two original native pre maps compose to the direct pre map. Their
four adjacent norm-row maps therefore compose to the direct row maps.
The component laws use only the displayed limits; initiality is a separate
structural input that makes these already constructed maps invertible.

For each adjacent row, \(P_E\) denotes its constructed native pre-map row morphism;
\(DE\) denotes the native composite index functor \(D⋙E\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uK vK uL vL uC vC

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {L : Type uL} [Category.{vL} L] {C : Type uC} [Category.{vC} C] [Abelian C]
  (E : K ⥤ J) (D : L ⥤ K) (A : J ⥤ C)
  [HasLimit A] [HasLimit (E ⋙ A)] [HasLimit (D ⋙ (E ⋙ A))]
  [HasLimit ((D ⋙ E) ⋙ A)] (θ : A ⟶ A) (d k l : ℕ)

/-- **Successive native pre maps compose on the kernel row.**
Let \(E:K\to J\), \(D:L\to K\), \(C\) abelian, \(A:J\to C\),
\(\theta:A\to A\), and \(d,k,l\in\mathbb N\). Assume existence of
\(lim A\), \(lim(EA)\), and the displayed iterated limit.
For the adjacent finite norm sequence, the constructed row maps satisfy
\[P_E(A,\theta);P_D(EA,E\theta)=P_{DE}(A,\theta).\]
The native equality \(\operatorname{pre}_E;\operatorname{pre}_D
=\operatorname{pre}_{DE}\) identifies the actual coefficients in
ordered row-map composition. Neither reindexing functor need be initial.

Source: derived here.
-/
theorem chosenLimitPreKernelRowHom_comp :
    chosenLimitPreKernelRowHom E A θ d k l ≫
        chosenLimitPreKernelRowHom D (E ⋙ A) (whiskerLeft E θ) d k l =
      chosenLimitPreKernelRowHom (D ⋙ E) A θ d k l := by
  unfold chosenLimitPreKernelRowHom
  rw [normCompositeKernelRowHom_comp]
  rw [limit.pre_pre]

/-- **Successive native pre maps compose on the first positive obstruction row.**
Let \(E:K\to J\), \(D:L\to K\), \(C\) abelian, \(A:J\to C\),
\(\theta:A\to A\), and \(d,k,l\in\mathbb N\). Assume existence of
\(lim A\), \(lim(EA)\), and the displayed iterated limit.
For the adjacent finite norm sequence, the constructed row maps satisfy
\[P_E(A,\theta);P_D(EA,E\theta)=P_{DE}(A,\theta).\]
The native equality \(\operatorname{pre}_E;\operatorname{pre}_D
=\operatorname{pre}_{DE}\) identifies the actual coefficients in
ordered row-map composition. Neither reindexing functor need be initial.

Source: derived here.
-/
theorem chosenLimitPreFirstObstructionRowHom_comp :
    chosenLimitPreFirstObstructionRowHom E A θ d k l ≫
        chosenLimitPreFirstObstructionRowHom D (E ⋙ A) (whiskerLeft E θ) d k l =
      chosenLimitPreFirstObstructionRowHom (D ⋙ E) A θ d k l := by
  unfold chosenLimitPreFirstObstructionRowHom
  rw [normCompositeFirstObstructionRowHom_comp]
  rw [limit.pre_pre]

/-- **Successive native pre maps compose on the second positive obstruction row.**
Let \(E:K\to J\), \(D:L\to K\), \(C\) abelian, \(A:J\to C\),
\(\theta:A\to A\), and \(d,k,l\in\mathbb N\). Assume existence of
\(lim A\), \(lim(EA)\), and the displayed iterated limit.
For the adjacent finite norm sequence, the constructed row maps satisfy
\[P_E(A,\theta);P_D(EA,E\theta)=P_{DE}(A,\theta).\]
The native equality \(\operatorname{pre}_E;\operatorname{pre}_D
=\operatorname{pre}_{DE}\) identifies the actual coefficients in
ordered row-map composition. Neither reindexing functor need be initial.

Source: derived here.
-/
theorem chosenLimitPreSecondObstructionRowHom_comp :
    chosenLimitPreSecondObstructionRowHom E A θ d k l ≫
        chosenLimitPreSecondObstructionRowHom D (E ⋙ A) (whiskerLeft E θ) d k l =
      chosenLimitPreSecondObstructionRowHom (D ⋙ E) A θ d k l := by
  unfold chosenLimitPreSecondObstructionRowHom
  rw [normCompositeSecondObstructionRowHom_comp]
  rw [limit.pre_pre]

/-- **Successive native pre maps compose on the quotient row.**
Let \(E:K\to J\), \(D:L\to K\), \(C\) abelian, \(A:J\to C\),
\(\theta:A\to A\), and \(d,k,l\in\mathbb N\). Assume existence of
\(lim A\), \(lim(EA)\), and the displayed iterated limit.
For the adjacent finite norm sequence, the constructed row maps satisfy
\[P_E(A,\theta);P_D(EA,E\theta)=P_{DE}(A,\theta).\]
The native equality \(\operatorname{pre}_E;\operatorname{pre}_D
=\operatorname{pre}_{DE}\) identifies the actual coefficients in
ordered row-map composition. Neither reindexing functor need be initial.

Source: derived here.
-/
theorem chosenLimitPreCokernelRowHom_comp :
    chosenLimitPreCokernelRowHom E A θ d k l ≫
        chosenLimitPreCokernelRowHom D (E ⋙ A) (whiskerLeft E θ) d k l =
      chosenLimitPreCokernelRowHom (D ⋙ E) A θ d k l := by
  unfold chosenLimitPreCokernelRowHom
  rw [normCompositeCokernelRowHom_comp]
  rw [limit.pre_pre]

/-- **Two initial reindexing functors make the direct four norm-row maps invertible.**
Let \(E:K\to J\), \(D:L\to K\) both be initial, \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), and \(d,k,l\in\mathbb N\).
Assume the displayed original and iterated limits exist. The native maps
for \(DE\) on the kernel, two obstruction, and quotient rows are all
isomorphisms. Native initiality of the composite earns this conclusion
for the direct maps; their preceding composition laws retain the actual
ordered coefficients. No comparison isomorphism is supplied as an input.

Source: derived here.
-/
theorem chosenLimitPre_composite_allRows_isIso [E.Initial] [D.Initial] :
    IsIso (chosenLimitPreKernelRowHom (D ⋙ E) A θ d k l) ∧
      IsIso (chosenLimitPreFirstObstructionRowHom (D ⋙ E) A θ d k l) ∧
      IsIso (chosenLimitPreSecondObstructionRowHom (D ⋙ E) A θ d k l) ∧
      IsIso (chosenLimitPreCokernelRowHom (D ⋙ E) A θ d k l) :=
  chosenLimitPre_allRows_isIso (D ⋙ E) A θ d k l

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
