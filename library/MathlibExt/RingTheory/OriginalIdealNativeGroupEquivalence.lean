/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeGroupRestriction

/-!
# Original group equivalences use the existing native cohomology isomorphism

The original group equivalence lifts through native up/down group equivalences.
The original ideal carrier is retained by the identity linear equivalence.
The actual representation compatibility is derived pointwise, and the existing
groupCohomology.mapIso gives the cohomology isomorphism in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uX

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R]

/-- **The original group equivalence lifts through the actual native group maps.**
Fix groups \(H,G\), a ring \(R\), a height carrier \(X\), and an actual \(e:H\simeq^*G\).
The native up/down group equivalences give
\[\widehat e(\hat h)=\mathrm{up}(e(\mathrm{down}(\hat h))).\]
The original inverse group map is retained, with no smallness premise.

Source: derived here.
-/
def originalGroupEquivAtIdealHeight (X : Type uX) (R : Type uR) (e : H ≃* G) :
    ULift.{max uG uR uX} H ≃* ULift.{max uH uR uX} G :=
  ((MulEquiv.ulift : ULift.{max uG uR uX} H ≃* H).trans e).trans
    (MulEquiv.ulift : ULift.{max uH uR uX} G ≃* G).symm

/-- **The actual original group equivalence retains its original value downstairs.**
Fix \(X,R,H,G,e\) above and a lifted original input \(\hat h\).
Then
\[\mathrm{down}(\widehat e(\hat h))=e(\mathrm{down}(\hat h)).\]
The coefficient identity and original ideal are unchanged.

Source: derived here.
-/
theorem originalGroupEquivAtIdealHeight_down (X : Type uX) (R : Type uR) (e : H ≃* G)
    (h : ULift.{max uG uR uX} H) :
    (originalGroupEquivAtIdealHeight X R e h).down = e h.down := rfl

/-- **The original group equivalence gives the existing native cohomology iso.**
Fix \(X,H,G,R,I,v,e\), with arbitrary ring, two-sided ideal, \(v:G\to R^\times\),
and actual \(e:H\simeq^*G\). The original identity ideal map intertwines
\(v\circ e\) with \(v\) along the actual lifted group equivalence.
The existing native mapIso gives
\[H^n(A_v)\simeq H^n(A_{v\circ e})\quad(n\in\mathbb N).\]
No new cohomology type, complex or group-equivalence factory is introduced.

Source: derived here.
-/
def originalIdealNativeGroupCohomologyIso (X : Type uX)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    groupCohomology (idealConjugationIntRepAtHeight (H × X) I v) n ≅
      groupCohomology (idealConjugationIntRepAtHeight (G × X) I (v.comp e.toMonoidHom)) n :=
  (groupCohomology.mapIso (originalGroupEquivAtIdealHeight X R e) (LinearEquiv.refl _ _) (by
    intro h
    apply LinearMap.ext
    intro b
    rfl) n).symm

/-- **The native group-cohomology iso retains the actual original restriction map.**
Fix \(X,H,G,R,I,v,e,n\) above. The forward morphism of the native isomorphism is
the actual original group restriction:
\[\mathrm{Iso}(e).\mathrm{hom}=\mathrm{Res}(e).\]
This identifies the existing native mapIso through the original group and coefficient maps.

Source: derived here.
-/
theorem originalIdealNativeGroupCohomologyIso_hom (X : Type uX)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    (originalIdealNativeGroupCohomologyIso X I v e n).hom =
      originalIdealNativeCohomologyRestriction X I v e.toMonoidHom n := rfl

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
