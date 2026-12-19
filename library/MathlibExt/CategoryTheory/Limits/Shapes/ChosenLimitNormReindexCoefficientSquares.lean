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
# Coefficient naturality of actual reindexed norm sequences

Only the four displayed original and reindexed diagrams need limits.
An original intertwiner gives the finite norm squares, and native pre-map
naturality identifies the two ordered routes through each adjacent row.
The positive connecting map is retained by the original row morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uK vK uC vC

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (E : K ⥤ J) {A B : J ⥤ C} [HasLimit A] [HasLimit B]
  [HasLimit (E ⋙ A)] [HasLimit (E ⋙ B)]
  (θ : A ⟶ A) (ψ : B ⟶ B) (α : A ⟶ B) (hα : θ ≫ α = α ≫ ψ)
  (d k l : ℕ)

include hα in
/-- **An original intertwiner gives the actual chosen-limit endomorphism square.**
Let \(J,C\) be categories, \(A,B:J\to C\) have limits, and
\(\theta:A\to A\), \(\psi:B\to B\), \(\alpha:A\to B\) satisfy
\(\theta;\alpha=\alpha;\psi\). Then
\[\lim\theta;\lim\alpha=\lim\alpha;\lim\psi.\]
The proof uses the original intertwining equation at each object of \(J\).
Only these two actual limits are required, with no limits-of-shape class.

Source: derived here.
-/
theorem actualLimit_endomorphism_intertwiner :
    limMap θ ≫ limMap α = limMap α ≫ limMap ψ := by
  apply limit.hom_ext
  intro j
  have hj : θ.app j ≫ α.app j = α.app j ≫ ψ.app j := by
    simpa only [NatTrans.comp_app] using congrArg (fun τ : A ⟶ B => τ.app j) hα
  calc
    (limMap θ ≫ limMap α) ≫ limit.π B j =
        limit.π A j ≫ (θ.app j ≫ α.app j) := by
      simp only [Category.assoc, limMap_π_assoc, limMap_π]
    _ = limit.π A j ≫ (α.app j ≫ ψ.app j) := by rw [hj]
    _ = (limMap α ≫ limMap ψ) ≫ limit.π B j := by
      simp only [Category.assoc, limMap_π_assoc, limMap_π]

include hα in
/-- **Finite norms inherit the actual two-limit coefficient square.**
Let \(C\) be abelian, \(A,B:J\to C\) have limits, and
\(\theta;\alpha=\alpha;\psi\) for the original diagram coefficient.
For \(d,k\in\mathbb N\), the existing norm satisfies
\[N_d^k(\lim\theta);\lim\alpha=\lim\alpha;N_d^k(\lim\psi).\]
The two-limit endomorphism square earns this equality. No initiality,
exact limit functor, finite-period premise or expected norm square is used.

Source: derived here.
-/
theorem actualLimit_norm_intertwiner :
    normMap (limMap θ) d k ≫ limMap α = limMap α ≫ normMap (limMap ψ) d k :=
  normMap_naturality _ _ _ (actualLimit_endomorphism_intertwiner θ ψ α hα) d k

include hα in
/-- **The original intertwiner restricts to the actual reindexed diagrams.**
Let \(E:K\to J\) and \(\theta;\alpha=\alpha;\psi\) for diagrams
\(A,B:J\to C\). Whiskering the original equation gives
\[(E\theta);(E\alpha)=(E\alpha);(E\psi).\]
This is a componentwise equality of the actual restricted transformations.
It does not require a limit, initiality, or an independent output square.

Source: derived here.
-/
theorem reindexed_endomorphism_intertwiner :
    whiskerLeft E θ ≫ whiskerLeft E α = whiskerLeft E α ≫ whiskerLeft E ψ := by
  apply NatTrans.ext
  funext j
  simpa only [NatTrans.comp_app, whiskerLeft_app] using
    congrArg (fun τ : A ⟶ B => τ.app (E.obj j)) hα

/-- **Actual reindexing is natural on the kernel row.**
Let \(J,K\) be categories, \(C\) abelian, \(E:K\to J\), and
\(A,B:J\to C\). Assume only their four original and restricted limits.
Let \(\theta;\alpha=\alpha;\psi\), and \(d,k,l\in\mathbb N\).
For \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), use the row
\([\ker a\to\ker(ab)\to\ker b]\);
the other diagrams use their actual endomorphisms.
The two coefficient routes agree:
\[\operatorname{row}(\lim\alpha);\operatorname{row}(\operatorname{pre}_B)
 =\operatorname{row}(\operatorname{pre}_A);\operatorname{row}(\lim(E\alpha)).\]
Ordered row-map composition and the native pre coefficient square prove this
identity. No isomorphism, exactness or result-level square is assumed.

Source: derived here.
-/
theorem chosenLimitPreKernelRowHom_coefficient :
    normCompositeKernelRowHom
        (normMap (limMap θ) d k) (normMap (limMap θ) (d * k) l)
        (normMap (limMap ψ) d k) (normMap (limMap ψ) (d * k) l)
        (limMap α) (limMap α) (limMap α)
        (actualLimit_norm_intertwiner θ ψ α hα d k)
        (actualLimit_norm_intertwiner θ ψ α hα (d * k) l) ≫
      chosenLimitPreKernelRowHom E B ψ d k l =
    chosenLimitPreKernelRowHom E A θ d k l ≫
      normCompositeKernelRowHom
        (normMap (limMap (whiskerLeft E θ)) d k)
        (normMap (limMap (whiskerLeft E θ)) (d * k) l)
        (normMap (limMap (whiskerLeft E ψ)) d k)
        (normMap (limMap (whiskerLeft E ψ)) (d * k) l)
        (limMap (whiskerLeft E α)) (limMap (whiskerLeft E α))
        (limMap (whiskerLeft E α))
        (actualLimit_norm_intertwiner (whiskerLeft E θ) (whiskerLeft E ψ)
          (whiskerLeft E α) (reindexed_endomorphism_intertwiner E θ ψ α hα) d k)
        (actualLimit_norm_intertwiner (whiskerLeft E θ) (whiskerLeft E ψ)
          (whiskerLeft E α) (reindexed_endomorphism_intertwiner E θ ψ α hα) (d * k) l) := by
  unfold chosenLimitPreKernelRowHom
  rw [normCompositeKernelRowHom_comp, normCompositeKernelRowHom_comp]
  rw [limit_pre_diagram_coefficient E α]

/-- **Actual reindexing is natural on the first positive obstruction row.**
Let \(J,K\) be categories, \(C\) abelian, \(E:K\to J\), and
\(A,B:J\to C\). Assume only their four original and restricted limits.
Let \(\theta;\alpha=\alpha;\psi\), and \(d,k,l\in\mathbb N\).
For \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), use the row
\([\ker(ab)\to\ker b\to\operatorname{coker}a]\);
the other diagrams use their actual endomorphisms.
The two coefficient routes agree:
\[\operatorname{row}(\lim\alpha);\operatorname{row}(\operatorname{pre}_B)
 =\operatorname{row}(\operatorname{pre}_A);\operatorname{row}(\lim(E\alpha)).\]
Ordered row-map composition and the native pre coefficient square prove this
identity. No isomorphism, exactness or result-level square is assumed.

Source: derived here.
-/
theorem chosenLimitPreFirstObstructionRowHom_coefficient :
    normCompositeFirstObstructionRowHom
        (normMap (limMap θ) d k) (normMap (limMap θ) (d * k) l)
        (normMap (limMap ψ) d k) (normMap (limMap ψ) (d * k) l)
        (limMap α) (limMap α) (limMap α)
        (actualLimit_norm_intertwiner θ ψ α hα d k)
        (actualLimit_norm_intertwiner θ ψ α hα (d * k) l) ≫
      chosenLimitPreFirstObstructionRowHom E B ψ d k l =
    chosenLimitPreFirstObstructionRowHom E A θ d k l ≫
      normCompositeFirstObstructionRowHom
        (normMap (limMap (whiskerLeft E θ)) d k)
        (normMap (limMap (whiskerLeft E θ)) (d * k) l)
        (normMap (limMap (whiskerLeft E ψ)) d k)
        (normMap (limMap (whiskerLeft E ψ)) (d * k) l)
        (limMap (whiskerLeft E α)) (limMap (whiskerLeft E α))
        (limMap (whiskerLeft E α))
        (actualLimit_norm_intertwiner (whiskerLeft E θ) (whiskerLeft E ψ)
          (whiskerLeft E α) (reindexed_endomorphism_intertwiner E θ ψ α hα) d k)
        (actualLimit_norm_intertwiner (whiskerLeft E θ) (whiskerLeft E ψ)
          (whiskerLeft E α) (reindexed_endomorphism_intertwiner E θ ψ α hα) (d * k) l) := by
  unfold chosenLimitPreFirstObstructionRowHom
  rw [normCompositeFirstObstructionRowHom_comp, normCompositeFirstObstructionRowHom_comp]
  rw [limit_pre_diagram_coefficient E α]

/-- **Actual reindexing is natural on the second positive obstruction row.**
Let \(J,K\) be categories, \(C\) abelian, \(E:K\to J\), and
\(A,B:J\to C\). Assume only their four original and restricted limits.
Let \(\theta;\alpha=\alpha;\psi\), and \(d,k,l\in\mathbb N\).
For \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), use the row
\([\ker b\to\operatorname{coker}a\to\operatorname{coker}(ab)]\);
the other diagrams use their actual endomorphisms.
The two coefficient routes agree:
\[\operatorname{row}(\lim\alpha);\operatorname{row}(\operatorname{pre}_B)
 =\operatorname{row}(\operatorname{pre}_A);\operatorname{row}(\lim(E\alpha)).\]
Ordered row-map composition and the native pre coefficient square prove this
identity. No isomorphism, exactness or result-level square is assumed.

Source: derived here.
-/
theorem chosenLimitPreSecondObstructionRowHom_coefficient :
    normCompositeSecondObstructionRowHom
        (normMap (limMap θ) d k) (normMap (limMap θ) (d * k) l)
        (normMap (limMap ψ) d k) (normMap (limMap ψ) (d * k) l)
        (limMap α) (limMap α) (limMap α)
        (actualLimit_norm_intertwiner θ ψ α hα d k)
        (actualLimit_norm_intertwiner θ ψ α hα (d * k) l) ≫
      chosenLimitPreSecondObstructionRowHom E B ψ d k l =
    chosenLimitPreSecondObstructionRowHom E A θ d k l ≫
      normCompositeSecondObstructionRowHom
        (normMap (limMap (whiskerLeft E θ)) d k)
        (normMap (limMap (whiskerLeft E θ)) (d * k) l)
        (normMap (limMap (whiskerLeft E ψ)) d k)
        (normMap (limMap (whiskerLeft E ψ)) (d * k) l)
        (limMap (whiskerLeft E α)) (limMap (whiskerLeft E α))
        (limMap (whiskerLeft E α))
        (actualLimit_norm_intertwiner (whiskerLeft E θ) (whiskerLeft E ψ)
          (whiskerLeft E α) (reindexed_endomorphism_intertwiner E θ ψ α hα) d k)
        (actualLimit_norm_intertwiner (whiskerLeft E θ) (whiskerLeft E ψ)
          (whiskerLeft E α) (reindexed_endomorphism_intertwiner E θ ψ α hα) (d * k) l) := by
  unfold chosenLimitPreSecondObstructionRowHom
  rw [normCompositeSecondObstructionRowHom_comp, normCompositeSecondObstructionRowHom_comp]
  rw [limit_pre_diagram_coefficient E α]

/-- **Actual reindexing is natural on the quotient row.**
Let \(J,K\) be categories, \(C\) abelian, \(E:K\to J\), and
\(A,B:J\to C\). Assume only their four original and restricted limits.
Let \(\theta;\alpha=\alpha;\psi\), and \(d,k,l\in\mathbb N\).
For \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), use the row
\([\operatorname{coker}a\to\operatorname{coker}(ab)\to\operatorname{coker}b]\);
the other diagrams use their actual endomorphisms.
The two coefficient routes agree:
\[\operatorname{row}(\lim\alpha);\operatorname{row}(\operatorname{pre}_B)
 =\operatorname{row}(\operatorname{pre}_A);\operatorname{row}(\lim(E\alpha)).\]
Ordered row-map composition and the native pre coefficient square prove this
identity. No isomorphism, exactness or result-level square is assumed.

Source: derived here.
-/
theorem chosenLimitPreCokernelRowHom_coefficient :
    normCompositeCokernelRowHom
        (normMap (limMap θ) d k) (normMap (limMap θ) (d * k) l)
        (normMap (limMap ψ) d k) (normMap (limMap ψ) (d * k) l)
        (limMap α) (limMap α) (limMap α)
        (actualLimit_norm_intertwiner θ ψ α hα d k)
        (actualLimit_norm_intertwiner θ ψ α hα (d * k) l) ≫
      chosenLimitPreCokernelRowHom E B ψ d k l =
    chosenLimitPreCokernelRowHom E A θ d k l ≫
      normCompositeCokernelRowHom
        (normMap (limMap (whiskerLeft E θ)) d k)
        (normMap (limMap (whiskerLeft E θ)) (d * k) l)
        (normMap (limMap (whiskerLeft E ψ)) d k)
        (normMap (limMap (whiskerLeft E ψ)) (d * k) l)
        (limMap (whiskerLeft E α)) (limMap (whiskerLeft E α))
        (limMap (whiskerLeft E α))
        (actualLimit_norm_intertwiner (whiskerLeft E θ) (whiskerLeft E ψ)
          (whiskerLeft E α) (reindexed_endomorphism_intertwiner E θ ψ α hα) d k)
        (actualLimit_norm_intertwiner (whiskerLeft E θ) (whiskerLeft E ψ)
          (whiskerLeft E α) (reindexed_endomorphism_intertwiner E θ ψ α hα) (d * k) l) := by
  unfold chosenLimitPreCokernelRowHom
  rw [normCompositeCokernelRowHom_comp, normCompositeCokernelRowHom_comp]
  rw [limit_pre_diagram_coefficient E α]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
