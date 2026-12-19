/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalIdealHigherCupCoefficientTransport
public import MathlibExt.RepresentationTheory.OriginalIdealIntegerTensorMultiplication

/-!
# Original ordered ideal multiplication is an actual native representation coefficient

Use the existing common-height integer ideal and top-ideal representations.
Original multiplication is integer bilinear on their lifted carriers. The native
tensor lift intertwines the actual unit-conjugation actions, giving an original
coefficient product morphism for the published higher cup.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uG uH

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory MonoidalCategory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open scoped TensorProduct

variable {R : Type uR} [Ring R] {G : Type uG} [Group G]

/-- **The original ordered ideal product lifts to the existing common-height scalar worlds.**
Fix independent \(R,G\), height carrier \(H\), two-sided ideal \(I\), and
original \(v:G\to R^\times\). Let \(A_I,A_\top\) be the existing native
common-height integer representations. Their original lifted product is
\[b_I(\hat a,\hat b)=\operatorname{up}(ab)\in A_\top.\]
The scalar action is the actual lifted integer action, with no ring or group
universe restriction.

Source: derived here.
-/
def originalLiftedIdealBilinearProduct (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    (idealConjugationIntRepAtHeight H I v).V →ₗ[ULift.{max uR uG uH} ℤ]
      (idealConjugationIntRepAtHeight H I v).V →ₗ[ULift.{max uR uG uH} ℤ]
        (idealConjugationIntRepAtHeight H (⊤ : Ideal R) v).V where
  toFun a :=
    { toFun := fun b => ULift.up ⟨a.down.val * b.down.val, by simp⟩
      map_add' := by
        intro b c
        apply ULift.ext
        apply Subtype.ext
        exact mul_add a.down.val b.down.val c.down.val
      map_smul' := by
        intro z b
        apply ULift.ext
        apply Subtype.ext
        change a.down.val * (z.down • b.down.val) = z.down • (a.down.val * b.down.val)
        exact mul_smul_comm a.down.val z.down b.down.val }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    apply ULift.ext
    apply Subtype.ext
    exact add_mul a.down.val b.down.val c.down.val
  map_smul' := by
    intro z a
    apply LinearMap.ext
    intro b
    apply ULift.ext
    apply Subtype.ext
    change (z.down • a.down.val) * b.down.val = z.down • (a.down.val * b.down.val)
    exact smul_mul_assoc z.down a.down.val b.down.val

/-- **The actual original ideal tensor product intertwines the native conjugation action.**
With \(R,G,H,I,v,A_I,A_\top\) above, the native tensor lift of \(b_I\)
satisfies the actual original action identity
\[\mu_I(\rho_I(g)a\otimes\rho_I(g)b)=\rho_\top(g)\mu_I(a\otimes b).\]
The calculation uses the original ordered unit-conjugation product.

Source: derived here.
-/
theorem originalLiftedIdealTensorProduct_intertwines (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ)
    (g : ULift.{max uR uH} G) :
    (TensorProduct.lift (originalLiftedIdealBilinearProduct H I v)).comp
        (((idealConjugationIntRepAtHeight H I v).ρ.tprod
          (idealConjugationIntRepAtHeight H I v).ρ) g) =
      ((idealConjugationIntRepAtHeight H (⊤ : Ideal R) v).ρ g).comp
        (TensorProduct.lift (originalLiftedIdealBilinearProduct H I v)) := by
  apply TensorProduct.ext
  intro a b
  apply ULift.ext
  apply Subtype.ext
  simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, idealConjugationIntRepAtHeight_down]
  change (unitIdealConjugation I (v g.down) a.down).val *
      (unitIdealConjugation I (v g.down) b.down).val =
    (v g.down : R) * (a.down.val * b.down.val) * (↑(v g.down)⁻¹ : R)
  exact originalIdealProduct_unitConjugation_values I (v g.down) a.down b.down

/-- **The original ideal multiplication gives an actual native coefficient product morphism.**
For the same original data, the native tensor lift and action identity give
\[\mu_I:A_I\otimes A_I\longrightarrow A_\top.\]
The morphism is built from original multiplication and the existing native
intertwiner constructor, not a new cohomology or cup-product factory.

Source: derived here.
-/
def originalIdealHigherCupProductMorphism (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    idealConjugationIntRepAtHeight H I v ⊗ idealConjugationIntRepAtHeight H I v ⟶
      idealConjugationIntRepAtHeight H (⊤ : Ideal R) v :=
  Rep.ofHom
    { toLinearMap := TensorProduct.lift (originalLiftedIdealBilinearProduct H I v)
      isIntertwining' := originalLiftedIdealTensorProduct_intertwines H I v }

/-- **The original native product morphism retains the exact lifted coefficient value.**
For original lifted \(a,b\in A_I\),
\[\operatorname{down}(\mu_I(a\otimes b))=ab.\]
Both the native coefficient product and original factor order are unchanged.

Source: derived here.
-/
theorem originalIdealHigherCupProductMorphism_tmul (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ)
    (a b : (idealConjugationIntRepAtHeight H I v).V) :
    ((originalIdealHigherCupProductMorphism H I v).hom
      (a ⊗ₜ[ULift.{max uR uG uH} ℤ] b)).down.val = a.down.val * b.down.val := rfl

/-- **Original square-zero ideal products earn the actual zero native product morphism.**
For \(R,G,H,I,v\) above, if every original \(ab\) in \(I\) is zero, then
\[\mu_I=0.\]
This is derived from original simple-tensor values, preserving the nonzero ideal
carrier and without any cup-vanishing premise.

Source: derived here.
-/
theorem originalIdealHigherCupProductMorphism_zero_of_squareZero (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) :
    originalIdealHigherCupProductMorphism H I v = 0 := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext
  intro a b
  apply ULift.ext
  apply Subtype.ext
  change a.down.val * b.down.val = 0
  exact hI _ a.down.property _ b.down.property

end MathlibExt.OriginalHigherCupCoefficients
