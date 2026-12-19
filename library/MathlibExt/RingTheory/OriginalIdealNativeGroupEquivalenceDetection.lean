/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeGroupEquivalence

/-!
# Original group equivalences detect native cohomology classes

An actual group equivalence gives the existing native cohomology isomorphism.
Its forward map is the original restriction map on the original ideal
representation. The native linear equivalence detects zero classes and supplies
the actual inverse reconstruction; no new cohomology object is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uX

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R]

/-- **An original group equivalence makes the actual restriction bijective.**
Fix independent groups (H,G), a ring (R), a two-sided ideal (I), a height
carrier (X), a representation \(v:G\to R^\times\), and an actual group
equivalence \(e:H\simeq^*G\). Let \(A_v,A_{v\circ e}\) be the native lifted
integer ideal representations at their common height. In every degree (n),
the actual original restriction map satisfies
\[\operatorname{Res}_e:H^n(A_v)\longrightarrow H^n(A_{v\circ e}),\qquad
  \operatorname{Res}_e\text{ is bijective}.\]
The bijection comes from native `groupCohomology.mapIso` and its underlying
linear equivalence.

Source: derived here.
-/
theorem originalIdealNativeGroupRestriction_bijective (X : Type uX)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    Function.Bijective (originalIdealNativeCohomologyRestriction X I v e.toMonoidHom n) := by
  rw [← originalIdealNativeGroupCohomologyIso_hom]
  change Function.Bijective (originalIdealNativeGroupCohomologyIso X I v e n).toLinearEquiv
  exact (originalIdealNativeGroupCohomologyIso X I v e n).toLinearEquiv.bijective

/-- **An original group equivalence detects the zero cohomology object.**
With (X,R,I,H,G,v,e) as above, the common-height native integer representations
give the categorical zero-object criterion
\[H^n(A_v)\text{ is zero}\ \Longleftrightarrow
  H^n(A_{v\circ e})\text{ is zero}.\]
This is transport through the actual native cohomology isomorphism; no vanishing
or flatness conclusion is assumed.

Source: derived here.
-/
theorem originalIdealNativeGroupRestriction_isZero_iff (X : Type uX)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    IsZero (groupCohomology (idealConjugationIntRepAtHeight (H × X) I v) n) ↔
      IsZero (groupCohomology
        (idealConjugationIntRepAtHeight (G × X) I (v.comp e.toMonoidHom)) n) :=
  (originalIdealNativeGroupCohomologyIso X I v e n).isZero_iff

/-- **Original restriction detects whether an actual native class is zero.**
Fix (X,R,I,H,G,v,e,n) above and an original native class \(x\in H^n(A_v)\).
The actual restriction along the original group equivalence satisfies
\[\operatorname{Res}_e(x)=0\ \Longleftrightarrow\ x=0.\]
In particular, a nonzero ideal cohomology class survives every actual group
equivalence, even when its coefficient module is nonflat.

Source: derived here.
-/
theorem originalIdealNativeGroupRestriction_eq_zero_iff (X : Type uX)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (e : H ≃* G) (n : ℕ)
    (x : groupCohomology (idealConjugationIntRepAtHeight (H × X) I v) n) :
    originalIdealNativeCohomologyRestriction X I v e.toMonoidHom n x = 0 ↔ x = 0 := by
  have hi := (originalIdealNativeGroupRestriction_bijective X I v e n).1
  constructor
  · intro hx
    apply hi
    simpa only [map_zero] using hx
  · intro hx
    rw [hx, map_zero]

/-- **The native inverse reconstructs every original class after restriction.**
Fix (X,R,I,H,G,v,e,n) above and \(x\in H^n(A_v)\). Write
\(E_e:H^n(A_v)\simeq H^n(A_{v\circ e})\) for the existing native cohomology
isomorphism. Its actual inverse reconstructs the original class:
\[E_e^{-1}(\operatorname{Res}_e(x))=x.\]
The inverse is the original native `mapIso` inverse, with its actual group and
identity ideal maps.

Source: derived here.
-/
theorem originalIdealNativeGroupRestriction_inverse_reconstructs (X : Type uX)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (e : H ≃* G) (n : ℕ)
    (x : groupCohomology (idealConjugationIntRepAtHeight (H × X) I v) n) :
    (originalIdealNativeGroupCohomologyIso X I v e n).inv
      (originalIdealNativeCohomologyRestriction X I v e.toMonoidHom n x) = x := by
  rw [← originalIdealNativeGroupCohomologyIso_hom]
  simpa only [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply] using
    (originalIdealNativeGroupCohomologyIso X I v e n).toLinearEquiv.symm_apply_apply x

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
