/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalGaugeNativeH1CoefficientSquare

/-!
# Actual ideal coefficient bijections give native representation and H1 isomorphisms

Bijectivity of the actual original ideal coefficient map lifts through up/down
to the earned native representation morphism. Existing native representation
and functor isomorphism constructors then give the native H1 isomorphism.
Its forward map is the actual coefficient map already defined by the native functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS uH

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients
open MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Actual ideal-map bijectivity lifts to the native representation morphism.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
If the original ideal coefficient \(f_I:I\to J\) is bijective, then the actual
common-height native representation morphism \(\Phi_f\) is bijective.
Its inverse values come from the original ideal-map surjectivity; original
injectivity detects down values, with no representation-isomorphism premise.

Source: derived here.
-/
theorem idealCoefficientNativeRepHomAtHeight_bijective (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    Function.Bijective (idealCoefficientNativeRepHomAtHeight H I J f h v) := by
  constructor
  · intro a b hab
    apply ULift.ext
    apply hf.1
    exact congrArg ULift.down hab
  · intro b
    obtain ⟨a, ha⟩ := hf.2 b.down
    refine ⟨ULift.up a, ?_⟩
    apply ULift.ext
    exact ha

/-- **The original ideal coefficient bijection gives the actual native representation iso.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
The earned intertwiner and original coefficient bijection give
\[A_{v,S\times H}\simeq A_{v_f,R\times H}.\]
This uses the existing native intertwiner and representation isomorphism constructors.

Source: derived here.
-/
def idealCoefficientNativeRepIsoAtHeight (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    idealConjugationIntRepAtHeight (S × H) I v ≅
      idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v) :=
  Rep.mkIso ((idealCoefficientNativeRepHomAtHeight H I J f h v).hom.ofBijective
    (idealCoefficientNativeRepHomAtHeight_bijective H I J f h v hf))

/-- **The native representation iso retains the actual coefficient forward map.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
The forward morphism of the earned native representation isomorphism is exactly
\[\Phi_f:A_{v,S\times H}\to A_{v_f,R\times H}.\]
No independently chosen isomorphism or desired-forward-map equation is assumed.

Source: derived here.
-/
theorem idealCoefficientNativeRepIsoAtHeight_hom (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    (idealCoefficientNativeRepIsoAtHeight H I J f h v hf).hom =
      idealCoefficientNativeRepHomAtHeight H I J f h v := rfl

/-- **The existing native H1 functor carries the earned coefficient isomorphism.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
The existing native H1 functor gives
\[H^1(A_{v,S\times H})\simeq H^1(A_{v_f,R\times H}).\]
Its source is the actual ideal-map bijection and native representation iso,
not an assumed H1 isomorphism or a new cohomology factory.

Source: derived here.
-/
def idealCoefficientNativeH1IsoAtHeight (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    groupCohomology.H1 (idealConjugationIntRepAtHeight (S × H) I v) ≅
      groupCohomology.H1 (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v)) :=
  (groupCohomology.functor (ULift.{max uG uR uS uH} ℤ)
    (ULift.{max uR uS uH} G) 1).mapIso (idealCoefficientNativeRepIsoAtHeight H I J f h v hf)

/-- **The native H1 iso retains the actual original coefficient map on H1.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
The forward map of the earned native H1 isomorphism is exactly
\[H^1(\Phi_f).\]
This identifies the existing functor map through its actual representation isomorphism.

Source: derived here.
-/
theorem idealCoefficientNativeH1IsoAtHeight_hom (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    (idealCoefficientNativeH1IsoAtHeight H I J f h v hf).hom =
      idealCoefficientNativeH1MapAtHeight H I J f h v := rfl

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
