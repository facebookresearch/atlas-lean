/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementFunctorComposition
public import MathlibExtTest.CategoryTheory.Limits.Shapes.SequentialRefinementTriangleControls

/-!
# Actual noninvertible functor transformation on finite refinement homotopies

Scalar two is an actual natural transformation of the identity additive-group
functor. Its mod-four component is genuinely nonmonic. The original signed
refinement homotopy unit value three maps to nonzero two, while the nonzero
two-stage triangle value two maps to zero, with the native product-comparison
and Theta homotopy squares retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence
open MathlibExtTest.SequentialSubsequenceInteger MathlibExtTest.SequentialRefinementHomotopyControls
open MathlibExtTest.SequentialRefinementTriangleControls

namespace MathlibExtTest.SequentialRefinementFunctorThetaControls

/-- **Actual scalar-two identity-functor transformation.**
For each $X$ in AddCommGrpCat, the component of $\theta_2:\mathrm{Id}\Rightarrow\mathrm{Id}$
is $2\,\mathrm{id}_X$. Preadditive scalar-composition laws give its naturality.

Source: derived here.
-/
def scalarTwoIdentityTransformation : (𝟭 AddCommGrpCat.{0}) ⟶ (𝟭 AddCommGrpCat.{0}) where
  app X := (2 : ℕ) • 𝟙 X
  naturality X Y f := by
    simp only [Functor.id_map, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.id_comp, Category.comp_id]

/-- **The actual mod-four component is the original scalar-two coefficient.**
For $M=\mathbb Z/4$, the component $\theta_{2,M}$ equals the original
$\tau_2=2\,\mathrm{id}_M$ used in the nonmonic coefficient controls.

Source: derived here.
-/
theorem scalarTwoIdentityTransformation_modFour :
    scalarTwoIdentityTransformation.app SequentialSubsequenceModFour.M =
      SequentialSubsequenceModFour.scalarTwo := rfl

/-- **The actual functor transformation has a genuinely nonmonic component.**
For the original mod-four object $M$, $\theta_{2,M}$ is not monic, witnessed
by the same distinct original elements two and zero.

Source: derived here.
-/
theorem scalarTwoIdentityTransformation_not_mono :
    ¬ Mono (scalarTwoIdentityTransformation.app SequentialSubsequenceModFour.M) := by
  simpa only [scalarTwoIdentityTransformation_modFour] using
    SequentialSubsequenceModFour.scalarTwo_not_mono

/-- **The actual noninvertible Theta retains the signed refinement square.**
For the original mod-four constant tower $T$, $r=2n\le s=3n$,
$\theta_{2,P_T};\beta_{\mathrm{Id}};H_{s,r}
=\beta_{\mathrm{Id}};H_{s,r};P(r^*(T\theta_2))$.
The square uses native product comparisons and the actual signed finite map.

Source: derived here.
-/
theorem modFour_theta_homotopy_square :
    scalarTwoIdentityTransformation.app (sequentialProduct SequentialSubsequenceModFour.T) ≫
      piComparison (𝟭 AddCommGrpCat.{0})
        (fun n : ℕ => SequentialSubsequenceModFour.T.obj (op n)) ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple =
    piComparison (𝟭 AddCommGrpCat.{0})
      (fun n : ℕ => SequentialSubsequenceModFour.T.obj (op n)) ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple ≫
      sequentialProductMap (Functor.whiskerLeft evenIndex_monotone.functor.op
        (Functor.whiskerLeft SequentialSubsequenceModFour.T scalarTwoIdentityTransformation)) :=
  piComparison_transformation_homotopy scalarTwoIdentityTransformation
    SequentialSubsequenceModFour.T evenIndex tripleIndex
    evenIndex_monotone tripleIndex_monotone even_le_triple

/-- **The actual Theta maps the signed unit value three to two.**
For the same $T,r=2n,s=3n$, the original map
$(\Delta_M;H_{s,r};\pi_1;\theta_{2,M})(1)$ equals two in $M=\mathbb Z/4$.
The source homotopy value is the independently proved original value three.

Source: derived here.
-/
theorem modFour_theta_homotopy_value :
    ((constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1) ≫
      scalarTwoIdentityTransformation.app SequentialSubsequenceModFour.M) (1 : ZMod 4) = 2 := by
  simpa only [AddCommGrpCat.comp_apply, modFour_homotopy_value,
    scalarTwoIdentityTransformation_modFour, SequentialSubsequenceModFour.scalarTwo] using
    (by decide : (2 : ℕ) • (3 : ZMod 4) = 2)

/-- **The actual Theta image of the signed unit value is nonzero.**
For the same $T,r=2n,s=3n$, the actual value
$(\Delta_M;H_{s,r};\pi_1;\theta_{2,M})(1)$ is nonzero in $M=\mathbb Z/4$.
Its independently proved value is two.

Source: derived here.
-/
theorem modFour_theta_homotopy_nonzero :
    ((constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1) ≫
      scalarTwoIdentityTransformation.app SequentialSubsequenceModFour.M) (1 : ZMod 4) ≠ 0 := by
  rw [modFour_theta_homotopy_value]
  decide

/-- **The actual Theta kills the nonzero direct-triangle unit value.**
For $T$, $r=2n,t=4n$, the original direct signed homotopy has value two,
and $(\Delta_M;H_{t,r};\pi_1;\theta_{2,M})(1)=0$ in $M=\mathbb Z/4$.
The nonzero source value is modFour_direct_nonzero.

Source: derived here.
-/
theorem modFour_theta_triangle_value_zero :
    ((constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex quadrupleIndex
        evenIndex_monotone quadrupleIndex_monotone even_le_quadruple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1) ≫
      scalarTwoIdentityTransformation.app SequentialSubsequenceModFour.M) (1 : ZMod 4) = 0 := by
  simpa only [scalarTwoIdentityTransformation_modFour] using modFour_scalarTwo_kills_direct_value

end MathlibExtTest.SequentialRefinementFunctorThetaControls
