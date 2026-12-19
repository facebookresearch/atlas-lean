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
# Reindexing and additive coefficients on actual norm sequences

The native pre/post identity retains the four displayed limit objects.
It therefore gives the coefficient cube on each adjacent norm row.
No equality of a functor applied to a limit with the mapped diagram's
actual limit is assumed; native post maps connect those distinct objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uK vK uC vC uD vD

namespace CategoryTheory.Limits

section Category

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {A B : J ⥤ C} (F : C ⥤ D)
  [HasLimit A] [HasLimit B] [HasLimit (A ⋙ F)] [HasLimit (B ⋙ F)]

/-- **The native post coefficient is natural using only the four actual limits.**
Let \(J,C,D\) be categories, \(A,B:J\to C\), \(F:C\to D\),
\(\alpha:A\to B\), and assume only the four original and mapped limits.
Then the native maps satisfy
\[F(\lim\alpha);\operatorname{post}_{B,F}
 =\operatorname{post}_{A,F};\lim(\alpha F).\]
Original limit projections and functoriality prove this square. Additivity,
limit preservation, and limits-of-shape classes are not required.

Source: derived here.
-/
theorem actualLimit_post_diagram_coefficient (α : A ⟶ B) :
    F.map (limMap α) ≫ limit.post B F =
      limit.post A F ≫ limMap (whiskerRight α F) := by
  apply limit.hom_ext
  intro j
  simp only [whiskerRight_app, limMap_π, Category.assoc,
    limit.post_π_assoc, limit.post_π, ← F.map_comp]

end Category

end CategoryTheory.Limits

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (E : K ⥤ J) (A : J ⥤ C) (F : C ⥤ D) [F.Additive]
  [HasLimit A] [HasLimit (E ⋙ A)] [HasLimit (A ⋙ F)]
  [HasLimit ((E ⋙ A) ⋙ F)] [HasLimit (E ⋙ (A ⋙ F))]
  (θ : A ⟶ A) (d k l : ℕ)

/-- **An additive coefficient gives the actual post-map norm square.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(F:C\to D\) additive, \(\theta:A\to A\), and \(d,k\in\mathbb N\).
Assume the original and mapped diagrams have limits. For
\(p:F(\lim A)\to\lim(AF)\),
\[F(N_d^k(\lim\theta));p=p;N_d^k(\lim(\theta F)).\]
Additivity transports the finite sum, and the two-limit post endomorphism
square earns the norm equality. No mapped-limit isomorphism is an input.

Source: derived here.
-/
theorem actualLimit_post_norm_square :
    F.map (normMap (limMap θ) d k) ≫ limit.post A F =
      limit.post A F ≫ normMap (limMap (whiskerRight θ F)) d k := by
  rw [map_normMap]
  exact normMap_naturality _ _ _ (actualLimit_post_diagram_coefficient F θ) d k

/-- **The mapped native pre coefficient intertwines the two raw mapped norms.**
Let \(E:K\to J\), \(A:J\to C\), \(C,D\) abelian, \(F:C\to D\)
a functor, \(\theta:A\to A\), and \(d,k\in\mathbb N\). If the original
and restricted limits exist, then
\[F(N_d^k(\lim\theta));F(\operatorname{pre}_{A,E})
 =F(\operatorname{pre}_{A,E});F(N_d^k(\lim(E\theta))).\]
Functoriality maps the original proved norm square. This statement uses
raw functor images and itself needs no additive or exact functor premise.

Source: derived here.
-/
theorem actualLimit_mapped_pre_norm_square :
    F.map (normMap (limMap θ) d k) ≫ F.map (limit.pre A E) =
      F.map (limit.pre A E) ≫ F.map (normMap (limMap (whiskerLeft E θ)) d k) := by
  rw [← F.map_comp, ← F.map_comp, chosenLimitPre_norm_square E A θ d k]

/-- **The actual native pre/post cube commutes on the kernel norm row.**
Let \(E:K\to J\), \(C,D\) abelian, \(A:J\to C\),
\(F:C\to D\) additive, \(\theta:A\to A\), and \(d,k,l\in\mathbb N\).
Assume only the four original, restricted, mapped, and restricted-mapped
limits. Put \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), and
form the corresponding actual norm pairs after restriction or coefficient.
The two ordered kernel row routes agree:
\[\operatorname{row}(F\operatorname{pre}_A);
 \operatorname{row}(\operatorname{post}_{EA})
 =\operatorname{row}(\operatorname{post}_A);
 \operatorname{row}(\operatorname{pre}_{AF}).\]
The native pre/post identity identifies the three structural coefficients
in row-map composition. The targets retain actual mapped diagram limits;
no exactness, limit preservation or expected cube is assumed.

Source: derived here.
-/
theorem actualLimit_pre_post_kernelRow_cube :
    normCompositeKernelRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (F.map (normMap (limMap (whiskerLeft E θ)) d k))
        (F.map (normMap (limMap (whiskerLeft E θ)) (d * k) l))
        (F.map (limit.pre A E)) (F.map (limit.pre A E)) (F.map (limit.pre A E))
        (actualLimit_mapped_pre_norm_square E A F θ d k)
        (actualLimit_mapped_pre_norm_square E A F θ (d * k) l) ≫
      normCompositeKernelRowHom
        (F.map (normMap (limMap (whiskerLeft E θ)) d k))
        (F.map (normMap (limMap (whiskerLeft E θ)) (d * k) l))
        (normMap (limMap (whiskerRight (whiskerLeft E θ) F)) d k)
        (normMap (limMap (whiskerRight (whiskerLeft E θ) F)) (d * k) l)
        (limit.post (E ⋙ A) F) (limit.post (E ⋙ A) F) (limit.post (E ⋙ A) F)
        (actualLimit_post_norm_square (E ⋙ A) F (whiskerLeft E θ) d k)
        (actualLimit_post_norm_square (E ⋙ A) F (whiskerLeft E θ) (d * k) l) =
    normCompositeKernelRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (limit.post A F) (limit.post A F) (limit.post A F)
        (actualLimit_post_norm_square A F θ d k)
        (actualLimit_post_norm_square A F θ (d * k) l) ≫
      chosenLimitPreKernelRowHom E (A ⋙ F) (whiskerRight θ F) d k l := by
  unfold chosenLimitPreKernelRowHom
  rw [normCompositeKernelRowHom_comp, normCompositeKernelRowHom_comp]
  rw [limit.pre_post]

/-- **The actual native pre/post cube commutes on the first positive obstruction norm row.**
Let \(E:K\to J\), \(C,D\) abelian, \(A:J\to C\),
\(F:C\to D\) additive, \(\theta:A\to A\), and \(d,k,l\in\mathbb N\).
Assume only the four original, restricted, mapped, and restricted-mapped
limits. Put \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), and
form the corresponding actual norm pairs after restriction or coefficient.
The two ordered first positive obstruction row routes agree:
\[\operatorname{row}(F\operatorname{pre}_A);
 \operatorname{row}(\operatorname{post}_{EA})
 =\operatorname{row}(\operatorname{post}_A);
 \operatorname{row}(\operatorname{pre}_{AF}).\]
The native pre/post identity identifies the three structural coefficients
in row-map composition. The targets retain actual mapped diagram limits;
no exactness, limit preservation or expected cube is assumed.

Source: derived here.
-/
theorem actualLimit_pre_post_firstObstructionRow_cube :
    normCompositeFirstObstructionRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (F.map (normMap (limMap (whiskerLeft E θ)) d k))
        (F.map (normMap (limMap (whiskerLeft E θ)) (d * k) l))
        (F.map (limit.pre A E)) (F.map (limit.pre A E)) (F.map (limit.pre A E))
        (actualLimit_mapped_pre_norm_square E A F θ d k)
        (actualLimit_mapped_pre_norm_square E A F θ (d * k) l) ≫
      normCompositeFirstObstructionRowHom
        (F.map (normMap (limMap (whiskerLeft E θ)) d k))
        (F.map (normMap (limMap (whiskerLeft E θ)) (d * k) l))
        (normMap (limMap (whiskerRight (whiskerLeft E θ) F)) d k)
        (normMap (limMap (whiskerRight (whiskerLeft E θ) F)) (d * k) l)
        (limit.post (E ⋙ A) F) (limit.post (E ⋙ A) F) (limit.post (E ⋙ A) F)
        (actualLimit_post_norm_square (E ⋙ A) F (whiskerLeft E θ) d k)
        (actualLimit_post_norm_square (E ⋙ A) F (whiskerLeft E θ) (d * k) l) =
    normCompositeFirstObstructionRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (limit.post A F) (limit.post A F) (limit.post A F)
        (actualLimit_post_norm_square A F θ d k)
        (actualLimit_post_norm_square A F θ (d * k) l) ≫
      chosenLimitPreFirstObstructionRowHom E (A ⋙ F) (whiskerRight θ F) d k l := by
  unfold chosenLimitPreFirstObstructionRowHom
  rw [normCompositeFirstObstructionRowHom_comp, normCompositeFirstObstructionRowHom_comp]
  rw [limit.pre_post]

/-- **The actual native pre/post cube commutes on the second positive obstruction norm row.**
Let \(E:K\to J\), \(C,D\) abelian, \(A:J\to C\),
\(F:C\to D\) additive, \(\theta:A\to A\), and \(d,k,l\in\mathbb N\).
Assume only the four original, restricted, mapped, and restricted-mapped
limits. Put \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), and
form the corresponding actual norm pairs after restriction or coefficient.
The two ordered second positive obstruction row routes agree:
\[\operatorname{row}(F\operatorname{pre}_A);
 \operatorname{row}(\operatorname{post}_{EA})
 =\operatorname{row}(\operatorname{post}_A);
 \operatorname{row}(\operatorname{pre}_{AF}).\]
The native pre/post identity identifies the three structural coefficients
in row-map composition. The targets retain actual mapped diagram limits;
no exactness, limit preservation or expected cube is assumed.

Source: derived here.
-/
theorem actualLimit_pre_post_secondObstructionRow_cube :
    normCompositeSecondObstructionRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (F.map (normMap (limMap (whiskerLeft E θ)) d k))
        (F.map (normMap (limMap (whiskerLeft E θ)) (d * k) l))
        (F.map (limit.pre A E)) (F.map (limit.pre A E)) (F.map (limit.pre A E))
        (actualLimit_mapped_pre_norm_square E A F θ d k)
        (actualLimit_mapped_pre_norm_square E A F θ (d * k) l) ≫
      normCompositeSecondObstructionRowHom
        (F.map (normMap (limMap (whiskerLeft E θ)) d k))
        (F.map (normMap (limMap (whiskerLeft E θ)) (d * k) l))
        (normMap (limMap (whiskerRight (whiskerLeft E θ) F)) d k)
        (normMap (limMap (whiskerRight (whiskerLeft E θ) F)) (d * k) l)
        (limit.post (E ⋙ A) F) (limit.post (E ⋙ A) F) (limit.post (E ⋙ A) F)
        (actualLimit_post_norm_square (E ⋙ A) F (whiskerLeft E θ) d k)
        (actualLimit_post_norm_square (E ⋙ A) F (whiskerLeft E θ) (d * k) l) =
    normCompositeSecondObstructionRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (limit.post A F) (limit.post A F) (limit.post A F)
        (actualLimit_post_norm_square A F θ d k)
        (actualLimit_post_norm_square A F θ (d * k) l) ≫
      chosenLimitPreSecondObstructionRowHom E (A ⋙ F) (whiskerRight θ F) d k l := by
  unfold chosenLimitPreSecondObstructionRowHom
  rw [normCompositeSecondObstructionRowHom_comp, normCompositeSecondObstructionRowHom_comp]
  rw [limit.pre_post]

/-- **The actual native pre/post cube commutes on the quotient norm row.**
Let \(E:K\to J\), \(C,D\) abelian, \(A:J\to C\),
\(F:C\to D\) additive, \(\theta:A\to A\), and \(d,k,l\in\mathbb N\).
Assume only the four original, restricted, mapped, and restricted-mapped
limits. Put \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), and
form the corresponding actual norm pairs after restriction or coefficient.
The two ordered quotient row routes agree:
\[\operatorname{row}(F\operatorname{pre}_A);
 \operatorname{row}(\operatorname{post}_{EA})
 =\operatorname{row}(\operatorname{post}_A);
 \operatorname{row}(\operatorname{pre}_{AF}).\]
The native pre/post identity identifies the three structural coefficients
in row-map composition. The targets retain actual mapped diagram limits;
no exactness, limit preservation or expected cube is assumed.

Source: derived here.
-/
theorem actualLimit_pre_post_cokernelRow_cube :
    normCompositeCokernelRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (F.map (normMap (limMap (whiskerLeft E θ)) d k))
        (F.map (normMap (limMap (whiskerLeft E θ)) (d * k) l))
        (F.map (limit.pre A E)) (F.map (limit.pre A E)) (F.map (limit.pre A E))
        (actualLimit_mapped_pre_norm_square E A F θ d k)
        (actualLimit_mapped_pre_norm_square E A F θ (d * k) l) ≫
      normCompositeCokernelRowHom
        (F.map (normMap (limMap (whiskerLeft E θ)) d k))
        (F.map (normMap (limMap (whiskerLeft E θ)) (d * k) l))
        (normMap (limMap (whiskerRight (whiskerLeft E θ) F)) d k)
        (normMap (limMap (whiskerRight (whiskerLeft E θ) F)) (d * k) l)
        (limit.post (E ⋙ A) F) (limit.post (E ⋙ A) F) (limit.post (E ⋙ A) F)
        (actualLimit_post_norm_square (E ⋙ A) F (whiskerLeft E θ) d k)
        (actualLimit_post_norm_square (E ⋙ A) F (whiskerLeft E θ) (d * k) l) =
    normCompositeCokernelRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (limit.post A F) (limit.post A F) (limit.post A F)
        (actualLimit_post_norm_square A F θ d k)
        (actualLimit_post_norm_square A F θ (d * k) l) ≫
      chosenLimitPreCokernelRowHom E (A ⋙ F) (whiskerRight θ F) d k l := by
  unfold chosenLimitPreCokernelRowHom
  rw [normCompositeCokernelRowHom_comp, normCompositeCokernelRowHom_comp]
  rw [limit.pre_post]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
