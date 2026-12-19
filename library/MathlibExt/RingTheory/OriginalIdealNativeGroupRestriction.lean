/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeCohomologyCoefficientDegrees

/-!
# Original group maps restrict actual ideal representations through native cohomology

Lift the original group map and ideal carriers to one explicit common height.
The original unit representation restricts through that group map, with the
actual coefficient map identity. Existing native cohomology and H0/H1 projection
naturality retain those original data in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uX

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R]

/-- **The original group homomorphism lifts to the actual common-height group map.**
Fix groups \(H,G\), a ring \(R\), a height carrier \(X\), and an original \(k:H\to G\).
The native up/down group equivalences give
\[\widehat k(\hat h)=\mathrm{up}(k(\mathrm{down}(\hat h))).\]
The lifts have common height \(\max(u_H,u_G,u_R,u_X)\), without smallness assumptions.

Source: derived here.
-/
def originalGroupMapAtIdealHeight (X : Type uX) (R : Type uR) (k : H →* G) :
    ULift.{max uG uR uX} H →* ULift.{max uH uR uX} G :=
  (MulEquiv.ulift : ULift.{max uH uR uX} G ≃* G).symm.toMonoidHom.comp
    (k.comp (MulEquiv.ulift : ULift.{max uG uR uX} H ≃* H).toMonoidHom)

/-- **The lifted original group map retains its actual original value.**
Fix \(X,R,H,G,k\) above. For every lifted original input \(\hat h\),
\[\mathrm{down}(\widehat k(\hat h))=k(\mathrm{down}(\hat h)).\]
Both source and target group structures are the existing native lifts.

Source: derived here.
-/
theorem originalGroupMapAtIdealHeight_down (X : Type uX) (R : Type uR) (k : H →* G)
    (h : ULift.{max uG uR uX} H) :
    (originalGroupMapAtIdealHeight X R k h).down = k h.down := rfl

/-- **Original group restriction gives the actual native identity-coefficient representation map.**
Fix \(X,H,G,R,I,v,k\), with arbitrary ring, two-sided ideal, and \(v:G\to R^\times\).
The actual restricted representation is the original \(v\circ k\). Between the
native common-height representations, the original coefficient map is identity:
\[\mathrm{Res}(\widehat k)(A_v)\longrightarrow A_{v\circ k},\qquad \hat b\mapsto\hat b.\]
Its intertwining equation is the actual original group-composition value.

Source: derived here.
-/
def originalIdealNativeRestrictionRepHom (X : Type uX) (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (k : H →* G) :
    Rep.res (originalGroupMapAtIdealHeight X R k)
        (idealConjugationIntRepAtHeight (H × X) I v) ⟶
      idealConjugationIntRepAtHeight (G × X) I (v.comp k) :=
  Rep.ofHom
    { toLinearMap := LinearMap.id
      isIntertwining' := fun h => by
        apply LinearMap.ext
        intro b
        rfl }

/-- **Original group restriction gives the existing native cohomology map in every degree.**
Fix \(X,H,G,R,I,v,k\) above. For \(n\in\mathbb N\), the actual lifted group map and
identity coefficient morphism give
\[H^n(A_v)\longrightarrow H^n(A_{v\circ k}).\]
This is the existing native group-cohomology map, with no cohomology type or factory duplicated.

Source: derived here.
-/
def originalIdealNativeCohomologyRestriction (X : Type uX) (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (k : H →* G) (n : ℕ) :
    groupCohomology (idealConjugationIntRepAtHeight (H × X) I v) n ⟶
      groupCohomology (idealConjugationIntRepAtHeight (G × X) I (v.comp k)) n :=
  groupCohomology.map (originalGroupMapAtIdealHeight X R k)
    (originalIdealNativeRestrictionRepHom X I v k) n

/-- **The actual original restriction retains the native degree projection square.**
Fix \(X,H,G,R,I,v,k,n\) above. The existing native cohomology projection satisfies
\[\pi_{A_v}\,\mathrm{Res}(k)=Z^n(k)\,\pi_{A_{v\circ k}}.\]
Both the group map and ideal coefficient map are the actual original restrictions.

Source: derived here.
-/
theorem originalIdealNativeCohomologyRestriction_projection
    (X : Type uX) (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (k : H →* G) (n : ℕ) :
    groupCohomology.π (idealConjugationIntRepAtHeight (H × X) I v) n ≫
        originalIdealNativeCohomologyRestriction X I v k n =
      groupCohomology.cocyclesMap (originalGroupMapAtIdealHeight X R k)
        (originalIdealNativeRestrictionRepHom X I v k) n ≫
        groupCohomology.π (idealConjugationIntRepAtHeight (G × X) I (v.comp k)) n := by
  exact groupCohomology.π_map (originalGroupMapAtIdealHeight X R k)
    (originalIdealNativeRestrictionRepHom X I v k) n

/-- **The actual original restriction retains the specialized native H1 projection.**
Fix \(X,H,G,R,I,v,k\) above. The existing native low-degree projection satisfies
\[H1\pi_{A_v}\,\mathrm{Res}(k)=Z^1(k)\,H1\pi_{A_{v\circ k}}.\]
The original group input and ideal coefficient identity are retained.

Source: derived here.
-/
theorem originalIdealNativeCohomologyRestriction_H1projection
    (X : Type uX) (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (k : H →* G) :
    groupCohomology.H1π (idealConjugationIntRepAtHeight (H × X) I v) ≫
        originalIdealNativeCohomologyRestriction X I v k 1 =
      groupCohomology.mapCocycles₁ (originalGroupMapAtIdealHeight X R k)
        (originalIdealNativeRestrictionRepHom X I v k) ≫
        groupCohomology.H1π (idealConjugationIntRepAtHeight (G × X) I (v.comp k)) := by
  exact groupCohomology.H1π_comp_map (originalGroupMapAtIdealHeight X R k)
    (originalIdealNativeRestrictionRepHom X I v k)

/-- **The actual original restriction retains the native H0 invariant-to-ideal square.**
Fix \(X,H,G,R,I,v,k\) above. Let \(j_v\) be the native H0 invariant inclusion into
the normalized original ideal. Then
\[\mathrm{Res}(k)\,j_{v\circ k}=j_v\,\Phi_{\mathrm{id}_I}.\]
The coefficient identity is the actual native representation morphism.

Source: derived here.
-/
theorem originalIdealNativeCohomologyRestriction_H0invariant
    (X : Type uX) (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (k : H →* G) :
    originalIdealNativeCohomologyRestriction X I v k 0 ≫
        (groupCohomology.H0Iso (idealConjugationIntRepAtHeight (G × X) I (v.comp k))).hom ≫
        (groupCohomology.shortComplexH0
          (idealConjugationIntRepAtHeight (G × X) I (v.comp k))).f =
      (groupCohomology.H0Iso (idealConjugationIntRepAtHeight (H × X) I v)).hom ≫
        (groupCohomology.shortComplexH0 (idealConjugationIntRepAtHeight (H × X) I v)).f ≫
        (originalIdealNativeRestrictionRepHom X I v k).toModuleCatHom := by
  exact groupCohomology.map_H0Iso_hom_f (originalGroupMapAtIdealHeight X R k)
    (originalIdealNativeRestrictionRepHom X I v k)

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
