/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitNormReindexCoefficientSquares

/-!
# Actual comparisons between two index functors

A transformation of index functors restricts the original diagram and its
endomorphism. Native chosen-limit coefficients compare the two restrictions.
The original pre map fixes these comparisons when the source index functor
is initial, independently of the chosen index transformation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uK vK uC vC

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C] (A : J ⥤ C)
  {E₁ E₂ : K ⥤ J} [HasLimit A] [HasLimit (E₁ ⋙ A)] [HasLimit (E₂ ⋙ A)]

/-- **An actual index transformation identifies its two native pre coefficients.**
Let \(J,K,C\) be categories, \(E_1,E_2:K\to J\), \(A:J\to C\),
\(\sigma:E_1\to E_2\), and assume the three displayed diagrams have limits.
Then
\[\operatorname{pre}_{A,E_2}
 =\operatorname{pre}_{A,E_1};\lim(\sigma A).\]
Naturality of the original chosen cone at \(\sigma_k\) earns this equality.
No initiality or global limits-of-shape class is required.

Source: derived here.
-/
theorem actualLimit_pre_index_transformation (σ : E₁ ⟶ E₂) :
    limit.pre A E₂ = limit.pre A E₁ ≫ limMap (whiskerRight σ A) := by
  apply limit.hom_ext
  intro k
  rw [limit.pre_π, Category.assoc, limMap_π, ← Category.assoc, limit.pre_π]
  change limit.π A (E₂.obj k) = limit.π A (E₁.obj k) ≫ A.map (σ.app k)
  exact (limit.w A (σ.app k)).symm

/-- **The actual restricted-limit coefficient is independent of an index choice.**
Let \(E_1,E_2:K\to J\), with \(E_1\) initial, \(A:J\to C\), and
assume \(lim A,lim(E_1A),lim(E_2A)\) exist. For any two actual
transformations \(\sigma,\tau:E_1\to E_2\),
\[\lim(\sigma A)=\lim(\tau A).\]
Both maps compose with the same invertible native pre coefficient to give
\(\operatorname{pre}_{A,E_2}\). No relation between the two transformations
or initiality of \(E_2\) is required.

Source: derived here.
-/
theorem actualLimit_index_transformation_independent [E₁.Initial]
    (σ τ : E₁ ⟶ E₂) : limMap (whiskerRight σ A) = limMap (whiskerRight τ A) := by
  apply (cancel_epi (limit.pre A E₁)).1
  exact (actualLimit_pre_index_transformation A σ).symm.trans
    (actualLimit_pre_index_transformation A τ)

/-- **Two initial restrictions make every actual index coefficient invertible.**
Let \(E_1,E_2:K\to J\) both be initial, \(A:J\to C\), and assume the
original and two restricted diagrams have limits. Every actual
\(\sigma:E_1\to E_2\) gives an isomorphism
\[\lim(\sigma A):\lim(E_1A)\xrightarrow{\sim}\lim(E_2A).\]
The pre-coefficient identity and native initiality earn invertibility.
No expected endpoint isomorphism is part of the input data.

Source: derived here.
-/
theorem actualLimit_index_transformation_isIso [E₁.Initial] [E₂.Initial]
    (σ : E₁ ⟶ E₂) : IsIso (limMap (whiskerRight σ A)) := by
  letI : IsIso (limit.pre A E₁ ≫ limMap (whiskerRight σ A)) := by
    rw [← actualLimit_pre_index_transformation A σ]
    infer_instance
  exact IsIso.of_isIso_comp_left (limit.pre A E₁) (limMap (whiskerRight σ A))

/-- **An original diagram coefficient commutes with index transformations.**
Let \(J,K,C\) be categories, \(E_1,E_2:K\to J\), \(A,B:J\to C\),
\(\sigma:E_1\to E_2\), and \(\alpha:A\to B\). The actual component square is
\[(\sigma A);(E_2\alpha)=(E_1\alpha);(\sigma B).\]
This is the original naturality of \(\alpha\) at each \(\sigma_k\); it
requires no limits, exactness, or comparison outcome as a hypothesis.

Source: derived here.
-/
theorem originalDiagram_index_coefficient_square {B : J ⥤ C}
    (σ : E₁ ⟶ E₂) (α : A ⟶ B) :
    whiskerRight σ A ≫ whiskerLeft E₂ α = whiskerLeft E₁ α ≫ whiskerRight σ B := by
  apply NatTrans.ext
  funext k
  simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app] using
    α.naturality (σ.app k)

end CategoryTheory.Limits

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (A : J ⥤ C) {E₁ E₂ : K ⥤ J}
  [HasLimit A] [HasLimit (E₁ ⋙ A)] [HasLimit (E₂ ⋙ A)]
  (θ : A ⟶ A) (σ : E₁ ⟶ E₂) (d k l : ℕ)

/-- **An original endomorphism intertwines the two restricted index diagrams.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), and \(\sigma:E_1\to E_2\).
Then
\[(E_1\theta);(\sigma A)=(\sigma A);(E_2\theta).\]
The inverse orientation of the original component naturality supplies the
actual intertwiner. No restriction or limit comparison is assumed exact.

Source: derived here.
-/
theorem originalEndomorphism_index_intertwiner :
    whiskerLeft E₁ θ ≫ whiskerRight σ A = whiskerRight σ A ≫ whiskerLeft E₂ θ := by
  exact (originalDiagram_index_coefficient_square A σ θ).symm

/-- **Every finite norm inherits the actual index coefficient square.**
Let \(A:J\to C\) in an abelian category, \(\theta:A\to A\),
\(\sigma:E_1\to E_2\), and assume the two restricted limits exist.
For \(d,k\in\mathbb N\),
\[N_d^k(\lim(E_1\theta));\lim(\sigma A)
 =\lim(\sigma A);N_d^k(\lim(E_2\theta)).\]
The original component naturality earns the limit intertwiner and its norm
square, with no positive-period, initiality or expected-square premise.

Source: derived here.
-/
theorem actualLimit_index_norm_square :
    normMap (limMap (whiskerLeft E₁ θ)) d k ≫ limMap (whiskerRight σ A) =
      limMap (whiskerRight σ A) ≫ normMap (limMap (whiskerLeft E₂ θ)) d k :=
  actualLimit_norm_intertwiner (whiskerLeft E₁ θ) (whiskerLeft E₂ θ)
    (whiskerRight σ A) (originalEndomorphism_index_intertwiner A θ σ) d k

/-- **An actual index transformation transports the kernel norm row.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\). Assume only the two restricted limits exist.
The actual norm coefficient gives
\[\operatorname{row}_{E_1\theta}\longrightarrow
  \operatorname{row}_{E_2\theta}.\]
The native limit map of \(\sigma A\) supplies all three structural
coefficients; the original component equation earns both factor squares.

Source: derived here.
-/
def chosenLimitIndexKernelRowHom :
    normCompositeKernelRow (normMap (limMap (whiskerLeft E₁ θ)) d k)
        (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l) ⟶
      normCompositeKernelRow (normMap (limMap (whiskerLeft E₂ θ)) d k)
        (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l) :=
  normCompositeKernelRowHom _ _ _ _ (limMap (whiskerRight σ A))
    (limMap (whiskerRight σ A)) (limMap (whiskerRight σ A))
    (actualLimit_index_norm_square A θ σ d k)
    (actualLimit_index_norm_square A θ σ (d * k) l)

/-- **Initiality earns the kernel index-row isomorphism.**
Let \(E_1,E_2:K\to J\) both be initial, \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with the displayed limits existing. Then the
constructed kernel row map is invertible. Native initiality makes
\(\lim(\sigma A)\) an isomorphism, and the original row criterion applies
only to that actual coefficient. No result-level row isomorphism is assumed.

Source: derived here.
-/
theorem chosenLimitIndexKernelRowHom_isIso [E₁.Initial] [E₂.Initial] :
    IsIso (chosenLimitIndexKernelRowHom A θ σ d k l) := by
  letI := actualLimit_index_transformation_isIso A σ
  unfold chosenLimitIndexKernelRowHom
  exact normCompositeKernelRowHom_isIso _ _ _ _ _ _ _ _ _

/-- **The kernel row does not depend on the chosen index transformation.**
Let \(E_1:K\to J\) be initial, \(E_2:K\to J\), \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), and \(\sigma,\tau:E_1\to E_2\).
For \(d,k,l\in\mathbb N\), with the displayed limits existing,
\[\operatorname{row}(\sigma A)=\operatorname{row}(\tau A).\]
The native chosen-limit coefficients are equal by initiality. Equality
of these three actual coefficients identifies the constructed row maps;
no additional compatibility between \(\sigma\) and \(\tau\) is required.

Source: derived here.
-/
theorem chosenLimitIndexKernelRowHom_independent [E₁.Initial] (τ : E₁ ⟶ E₂) :
    chosenLimitIndexKernelRowHom A θ σ d k l = chosenLimitIndexKernelRowHom A θ τ d k l := by
  unfold chosenLimitIndexKernelRowHom
  rw [actualLimit_index_transformation_independent A σ τ]

/-- **An actual index transformation transports the first positive obstruction norm row.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\). Assume only the two restricted limits exist.
The actual norm coefficient gives
\[\operatorname{row}_{E_1\theta}\longrightarrow
  \operatorname{row}_{E_2\theta}.\]
The native limit map of \(\sigma A\) supplies all three structural
coefficients; the original component equation earns both factor squares.

Source: derived here.
-/
def chosenLimitIndexFirstObstructionRowHom :
    normCompositeFirstObstructionRow (normMap (limMap (whiskerLeft E₁ θ)) d k)
        (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l) ⟶
      normCompositeFirstObstructionRow (normMap (limMap (whiskerLeft E₂ θ)) d k)
        (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l) :=
  normCompositeFirstObstructionRowHom _ _ _ _ (limMap (whiskerRight σ A))
    (limMap (whiskerRight σ A)) (limMap (whiskerRight σ A))
    (actualLimit_index_norm_square A θ σ d k)
    (actualLimit_index_norm_square A θ σ (d * k) l)

/-- **Initiality earns the first positive obstruction index-row isomorphism.**
Let \(E_1,E_2:K\to J\) both be initial, \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with the displayed limits existing. Then the
constructed first positive obstruction row map is invertible. Native initiality makes
\(\lim(\sigma A)\) an isomorphism, and the original row criterion applies
only to that actual coefficient. No result-level row isomorphism is assumed.

Source: derived here.
-/
theorem chosenLimitIndexFirstObstructionRowHom_isIso [E₁.Initial] [E₂.Initial] :
    IsIso (chosenLimitIndexFirstObstructionRowHom A θ σ d k l) := by
  letI := actualLimit_index_transformation_isIso A σ
  unfold chosenLimitIndexFirstObstructionRowHom
  exact normCompositeFirstObstructionRowHom_isIso _ _ _ _ _ _ _ _ _

/-- **The first positive obstruction row does not depend on the chosen index transformation.**
Let \(E_1:K\to J\) be initial, \(E_2:K\to J\), \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), and \(\sigma,\tau:E_1\to E_2\).
For \(d,k,l\in\mathbb N\), with the displayed limits existing,
\[\operatorname{row}(\sigma A)=\operatorname{row}(\tau A).\]
The native chosen-limit coefficients are equal by initiality. Equality
of these three actual coefficients identifies the constructed row maps;
no additional compatibility between \(\sigma\) and \(\tau\) is required.

Source: derived here.
-/
theorem chosenLimitIndexFirstObstructionRowHom_independent [E₁.Initial] (τ : E₁ ⟶ E₂) :
    chosenLimitIndexFirstObstructionRowHom A θ σ d k l =
      chosenLimitIndexFirstObstructionRowHom A θ τ d k l := by
  unfold chosenLimitIndexFirstObstructionRowHom
  rw [actualLimit_index_transformation_independent A σ τ]

/-- **An actual index transformation transports the second positive obstruction norm row.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\). Assume only the two restricted limits exist.
The actual norm coefficient gives
\[\operatorname{row}_{E_1\theta}\longrightarrow
  \operatorname{row}_{E_2\theta}.\]
The native limit map of \(\sigma A\) supplies all three structural
coefficients; the original component equation earns both factor squares.

Source: derived here.
-/
def chosenLimitIndexSecondObstructionRowHom :
    normCompositeSecondObstructionRow (normMap (limMap (whiskerLeft E₁ θ)) d k)
        (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l) ⟶
      normCompositeSecondObstructionRow (normMap (limMap (whiskerLeft E₂ θ)) d k)
        (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l) :=
  normCompositeSecondObstructionRowHom _ _ _ _ (limMap (whiskerRight σ A))
    (limMap (whiskerRight σ A)) (limMap (whiskerRight σ A))
    (actualLimit_index_norm_square A θ σ d k)
    (actualLimit_index_norm_square A θ σ (d * k) l)

/-- **Initiality earns the second positive obstruction index-row isomorphism.**
Let \(E_1,E_2:K\to J\) both be initial, \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with the displayed limits existing. Then the
constructed second positive obstruction row map is invertible. Native initiality makes
\(\lim(\sigma A)\) an isomorphism, and the original row criterion applies
only to that actual coefficient. No result-level row isomorphism is assumed.

Source: derived here.
-/
theorem chosenLimitIndexSecondObstructionRowHom_isIso [E₁.Initial] [E₂.Initial] :
    IsIso (chosenLimitIndexSecondObstructionRowHom A θ σ d k l) := by
  letI := actualLimit_index_transformation_isIso A σ
  unfold chosenLimitIndexSecondObstructionRowHom
  exact normCompositeSecondObstructionRowHom_isIso _ _ _ _ _ _ _ _ _

/-- **The second positive obstruction row does not depend on the chosen index transformation.**
Let \(E_1:K\to J\) be initial, \(E_2:K\to J\), \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), and \(\sigma,\tau:E_1\to E_2\).
For \(d,k,l\in\mathbb N\), with the displayed limits existing,
\[\operatorname{row}(\sigma A)=\operatorname{row}(\tau A).\]
The native chosen-limit coefficients are equal by initiality. Equality
of these three actual coefficients identifies the constructed row maps;
no additional compatibility between \(\sigma\) and \(\tau\) is required.

Source: derived here.
-/
theorem chosenLimitIndexSecondObstructionRowHom_independent [E₁.Initial] (τ : E₁ ⟶ E₂) :
    chosenLimitIndexSecondObstructionRowHom A θ σ d k l =
      chosenLimitIndexSecondObstructionRowHom A θ τ d k l := by
  unfold chosenLimitIndexSecondObstructionRowHom
  rw [actualLimit_index_transformation_independent A σ τ]

/-- **An actual index transformation transports the quotient norm row.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\). Assume only the two restricted limits exist.
The actual norm coefficient gives
\[\operatorname{row}_{E_1\theta}\longrightarrow
  \operatorname{row}_{E_2\theta}.\]
The native limit map of \(\sigma A\) supplies all three structural
coefficients; the original component equation earns both factor squares.

Source: derived here.
-/
def chosenLimitIndexCokernelRowHom :
    normCompositeCokernelRow (normMap (limMap (whiskerLeft E₁ θ)) d k)
        (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l) ⟶
      normCompositeCokernelRow (normMap (limMap (whiskerLeft E₂ θ)) d k)
        (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l) :=
  normCompositeCokernelRowHom _ _ _ _ (limMap (whiskerRight σ A))
    (limMap (whiskerRight σ A)) (limMap (whiskerRight σ A))
    (actualLimit_index_norm_square A θ σ d k)
    (actualLimit_index_norm_square A θ σ (d * k) l)

/-- **Initiality earns the quotient index-row isomorphism.**
Let \(E_1,E_2:K\to J\) both be initial, \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with the displayed limits existing. Then the
constructed quotient row map is invertible. Native initiality makes
\(\lim(\sigma A)\) an isomorphism, and the original row criterion applies
only to that actual coefficient. No result-level row isomorphism is assumed.

Source: derived here.
-/
theorem chosenLimitIndexCokernelRowHom_isIso [E₁.Initial] [E₂.Initial] :
    IsIso (chosenLimitIndexCokernelRowHom A θ σ d k l) := by
  letI := actualLimit_index_transformation_isIso A σ
  unfold chosenLimitIndexCokernelRowHom
  exact normCompositeCokernelRowHom_isIso _ _ _ _ _ _ _ _ _

/-- **The quotient row does not depend on the chosen index transformation.**
Let \(E_1:K\to J\) be initial, \(E_2:K\to J\), \(C\) abelian,
\(A:J\to C\), \(\theta:A\to A\), and \(\sigma,\tau:E_1\to E_2\).
For \(d,k,l\in\mathbb N\), with the displayed limits existing,
\[\operatorname{row}(\sigma A)=\operatorname{row}(\tau A).\]
The native chosen-limit coefficients are equal by initiality. Equality
of these three actual coefficients identifies the constructed row maps;
no additional compatibility between \(\sigma\) and \(\tau\) is required.

Source: derived here.
-/
theorem chosenLimitIndexCokernelRowHom_independent [E₁.Initial] (τ : E₁ ⟶ E₂) :
    chosenLimitIndexCokernelRowHom A θ σ d k l = chosenLimitIndexCokernelRowHom A θ τ d k l := by
  unfold chosenLimitIndexCokernelRowHom
  rw [actualLimit_index_transformation_independent A σ τ]

/-- **The actual pre map fixes the kernel index comparison.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with all three displayed limits existing.
The constructed adjacent row maps satisfy
\[\operatorname{row}(\operatorname{pre}_{E_1});
  \operatorname{row}(\sigma A)
 =\operatorname{row}(\operatorname{pre}_{E_2}).\]
The original pre-coefficient identity supplies the ordered coefficient in
native row-map composition. No initiality or expected row equation is assumed.

Source: derived here.
-/
theorem chosenLimitIndexKernelRowHom_pre :
    chosenLimitPreKernelRowHom E₁ A θ d k l ≫ chosenLimitIndexKernelRowHom A θ σ d k l =
      chosenLimitPreKernelRowHom E₂ A θ d k l := by
  unfold chosenLimitPreKernelRowHom chosenLimitIndexKernelRowHom
  rw [normCompositeKernelRowHom_comp]
  rw [← actualLimit_pre_index_transformation A σ]

/-- **The actual pre map fixes the first positive obstruction index comparison.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with all three displayed limits existing.
The constructed adjacent row maps satisfy
\[\operatorname{row}(\operatorname{pre}_{E_1});
  \operatorname{row}(\sigma A)
 =\operatorname{row}(\operatorname{pre}_{E_2}).\]
The original pre-coefficient identity supplies the ordered coefficient in
native row-map composition. No initiality or expected row equation is assumed.

Source: derived here.
-/
theorem chosenLimitIndexFirstObstructionRowHom_pre :
    chosenLimitPreFirstObstructionRowHom E₁ A θ d k l ≫
        chosenLimitIndexFirstObstructionRowHom A θ σ d k l =
      chosenLimitPreFirstObstructionRowHom E₂ A θ d k l := by
  unfold chosenLimitPreFirstObstructionRowHom chosenLimitIndexFirstObstructionRowHom
  rw [normCompositeFirstObstructionRowHom_comp]
  rw [← actualLimit_pre_index_transformation A σ]

/-- **The actual pre map fixes the second positive obstruction index comparison.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with all three displayed limits existing.
The constructed adjacent row maps satisfy
\[\operatorname{row}(\operatorname{pre}_{E_1});
  \operatorname{row}(\sigma A)
 =\operatorname{row}(\operatorname{pre}_{E_2}).\]
The original pre-coefficient identity supplies the ordered coefficient in
native row-map composition. No initiality or expected row equation is assumed.

Source: derived here.
-/
theorem chosenLimitIndexSecondObstructionRowHom_pre :
    chosenLimitPreSecondObstructionRowHom E₁ A θ d k l ≫
        chosenLimitIndexSecondObstructionRowHom A θ σ d k l =
      chosenLimitPreSecondObstructionRowHom E₂ A θ d k l := by
  unfold chosenLimitPreSecondObstructionRowHom chosenLimitIndexSecondObstructionRowHom
  rw [normCompositeSecondObstructionRowHom_comp]
  rw [← actualLimit_pre_index_transformation A σ]

/-- **The actual pre map fixes the quotient index comparison.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with all three displayed limits existing.
The constructed adjacent row maps satisfy
\[\operatorname{row}(\operatorname{pre}_{E_1});
  \operatorname{row}(\sigma A)
 =\operatorname{row}(\operatorname{pre}_{E_2}).\]
The original pre-coefficient identity supplies the ordered coefficient in
native row-map composition. No initiality or expected row equation is assumed.

Source: derived here.
-/
theorem chosenLimitIndexCokernelRowHom_pre :
    chosenLimitPreCokernelRowHom E₁ A θ d k l ≫ chosenLimitIndexCokernelRowHom A θ σ d k l =
      chosenLimitPreCokernelRowHom E₂ A θ d k l := by
  unfold chosenLimitPreCokernelRowHom chosenLimitIndexCokernelRowHom
  rw [normCompositeCokernelRowHom_comp]
  rw [← actualLimit_pre_index_transformation A σ]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
