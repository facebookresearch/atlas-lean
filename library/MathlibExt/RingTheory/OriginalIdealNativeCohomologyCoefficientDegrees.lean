/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealCoefficientNativeH1Iso

/-!
# Actual original ideal coefficients use the existing native cohomology functor in every degree

The original coefficient representation morphism is retained at a common lift
height. The existing native cohomology functor gives all degree maps, transports
earned representation isomorphisms, and preserves the earned zero coefficient map.
Its degree-zero invariant square is the existing native H0 naturality theorem.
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

/-- **Actual original ideal coefficients give the existing native cohomology degree map.**
Fix \(H,G,R,S,I,J,f,v\) with arbitrary rings, two-sided ideals and
\(I\subseteq f^{-1}(J)\). For \(n\in\mathbb N\), the existing native functor gives
\[H^n(\Phi_f):H^n(A_{v,S\times H})\to H^n(A_{v_f,R\times H}).\]
The scalar, group and module carriers use the actual common-height adapters;
no new group-cohomology type or functor is constructed.

Source: derived here.
-/
def idealCoefficientNativeCohomologyMapAtHeight (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (n : ℕ) :
    groupCohomology (idealConjugationIntRepAtHeight (S × H) I v) n ⟶
      groupCohomology (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v)) n :=
  (groupCohomology.functor (ULift.{max uG uR uS uH} ℤ)
    (ULift.{max uR uS uH} G) n).map (idealCoefficientNativeRepHomAtHeight H I J f h v)

/-- **The degree-one map is the actual native H1 coefficient map already constructed.**
Fix \(H,G,R,S,I,J,f,v\) above. The existing native functor satisfies
\[H^1(\Phi_f)=\mathrm{idealCoefficientNativeH1MapAtHeight}(\Phi_f).\]
Both sides are the same actual native cohomology map.

Source: derived here.
-/
theorem idealCoefficientNativeCohomologyMapAtHeight_one (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    idealCoefficientNativeCohomologyMapAtHeight H I J f h v 1 =
      idealCoefficientNativeH1MapAtHeight H I J f h v := rfl

/-- **Actual ideal annihilation earns zero native cohomology maps in every degree.**
Fix \(H,G,R,S,I,J,f,v\) above and assume the actual ideal map satisfies
\(f_I(b)=0\) for every \(b\in I\). The earned representation morphism is zero,
so for every original degree \(n\),
\[H^n(\Phi_f)=0.\]
This uses the existing native functor's zero-morphism law, not a cohomology vanishing premise.

Source: derived here.
-/
theorem idealCoefficientNativeCohomologyMapAtHeight_eq_zero (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (n : ℕ)
    (hf : ∀ b : I, idealCoefficientAddMap I J f h b = 0) :
    idealCoefficientNativeCohomologyMapAtHeight H I J f h v n = 0 := by
  unfold idealCoefficientNativeCohomologyMapAtHeight
  rw [idealCoefficientNativeRepHomAtHeight_eq_zero H I J f h v hf, Functor.map_zero]

/-- **Actual ideal-map bijectivity earns a native cohomology isomorphism in every degree.**
Fix \(H,G,R,S,I,J,f,v\) above and assume the original ideal map \(f_I:I\to J\) is bijective.
The earned native representation iso maps through the existing functor to
\[H^n(A_{v,S\times H})\simeq H^n(A_{v_f,R\times H})\quad(n\in\mathbb N).\]
The actual coefficient map, not a desired cohomology isomorphism, is the construction input.

Source: derived here.
-/
def idealCoefficientNativeCohomologyIsoAtHeight (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (n : ℕ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    groupCohomology (idealConjugationIntRepAtHeight (S × H) I v) n ≅
      groupCohomology (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v)) n :=
  (groupCohomology.functor (ULift.{max uG uR uS uH} ℤ)
    (ULift.{max uR uS uH} G) n).mapIso (idealCoefficientNativeRepIsoAtHeight H I J f h v hf)

/-- **The degree isomorphism retains the actual native coefficient forward map.**
Fix \(H,G,R,S,I,J,f,v,n\) above with bijective actual \(f_I\). Then
\[(H^n(\Phi_f))_{\mathrm{iso}}.\mathrm{hom}=H^n(\Phi_f).\]
This identifies the existing functor's actual forward morphism.

Source: derived here.
-/
theorem idealCoefficientNativeCohomologyIsoAtHeight_hom (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (n : ℕ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    (idealCoefficientNativeCohomologyIsoAtHeight H I J f h v n hf).hom =
      idealCoefficientNativeCohomologyMapAtHeight H I J f h v n := rfl

/-- **The actual degree-zero coefficient map retains the native H0 invariant square.**
Fix \(H,G,R,S,I,J,f,v\) above and write \(A_I,A_J\) for the actual lifted representations.
The existing native H0 isomorphisms satisfy
\[H^0(\Phi_f)\,H0Iso_{A_J}=H0Iso_{A_I}\,\mathrm{invariantsFunctor}(\Phi_f).\]
The original fixed ideal coefficient and the actual native representation morphism are retained.

Source: derived here.
-/
theorem idealCoefficientNativeCohomologyMapAtHeight_H0Iso (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    idealCoefficientNativeCohomologyMapAtHeight H I J f h v 0 ≫
        (groupCohomology.H0Iso
          (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v))).hom =
      (groupCohomology.H0Iso (idealConjugationIntRepAtHeight (S × H) I v)).hom ≫
        (Rep.invariantsFunctor (ULift.{max uG uR uS uH} ℤ)
          (ULift.{max uR uS uH} G)).map
          (idealCoefficientNativeRepHomAtHeight H I J f h v) := by
  exact groupCohomology.map_id_comp_H0Iso_hom
    (idealCoefficientNativeRepHomAtHeight H I J f h v)

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
