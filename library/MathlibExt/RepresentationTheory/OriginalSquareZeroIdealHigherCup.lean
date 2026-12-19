/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalIdealHigherCupProductRepresentation
public import MathlibExt.RepresentationTheory.OriginalHigherContractedCupCoefficientNaturality

/-!
# Original square-zero ideal products give actual higher contracted cups

The published cup product is followed by the original ideal multiplication
representation morphism. Square-zero ideal values earn the actual zero product
coefficient, hence the contracted cup is zero in every degree. The original
nonzero ideal and uncontracted cup are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uG uH

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open scoped TensorProduct

variable {R : Type uR} [Ring R] {G : Type uG} [Group G]

/-- **The actual original ideal multiplication contracts the published higher cup.**
Fix independent \(R,G\), height \(H\), two-sided ideal \(I\), and original
unit representation \(v\). Let \(A_I,A_\top\) be the existing normalized ideal
representations. The actual coefficient product \(\mu_I\) gives
\[H^p(G,A_I)\otimes H^q(G,A_I)\longrightarrow H^{p+q}(G,A_\top).\]
The map is the existing cup followed by the original ideal multiplication coefficient.

Source: derived here.
-/
def originalIdealContractedHigherCup (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (p q : ℕ) :
    groupCohomology (idealConjugationIntRepAtHeight H I v) p ⊗
        groupCohomology (idealConjugationIntRepAtHeight H I v) q ⟶
      groupCohomology (idealConjugationIntRepAtHeight H (⊤ : Ideal R) v) (p + q) :=
  originalContractedHigherCup (originalIdealHigherCupProductMorphism H I v) p q

/-- **Original square-zero ideal values earn the actual zero contracted cup morphism.**
For \(R,G,H,I,v,p,q\) above, if every original product \(ab\) in \(I\) is
zero, then
\[\smile_{\mu_I}=0.\]
The original ideal and cup input spaces are not replaced by zero objects; the
zero follows from the actual multiplication coefficient.

Source: derived here.
-/
theorem originalIdealContractedHigherCup_zero_of_squareZero (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (p q : ℕ) :
    originalIdealContractedHigherCup H I v p q = 0 := by
  dsimp only [originalIdealContractedHigherCup, originalContractedHigherCup]
  rw [originalIdealHigherCupProductMorphism_zero_of_squareZero H I v hI]
  change groupCohomology.cup _ _ _ _ p q ≫
    (groupCohomology.functor _ _ (p + q)).map 0 = 0
  rw [Functor.map_zero, Limits.comp_zero]

/-- **Every original higher ideal class pair has zero square-zero contracted product.**
With the same original \(R,G,H,I,v\) and square-zero product characteristic,
for arbitrary original \(x\in H^p(G,A_I)\), \(y\in H^q(G,A_I)\),
\[x\smile_{\mu_I}y=0.\]
No zero input, tensor flatness or uncontracted cup conclusion is assumed.

Source: derived here.
-/
theorem originalIdealContractedHigherCup_apply_zero_of_squareZero (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (p q : ℕ) (x : groupCohomology (idealConjugationIntRepAtHeight H I v) p)
    (y : groupCohomology (idealConjugationIntRepAtHeight H I v) q) :
    originalIdealContractedHigherCup H I v p q
      (x ⊗ₜ[ULift.{max uR uG uH} ℤ] y) = 0 := by
  rw [originalIdealContractedHigherCup_zero_of_squareZero H I v hI p q] <;> rfl

end MathlibExt.OriginalHigherCupCoefficients
