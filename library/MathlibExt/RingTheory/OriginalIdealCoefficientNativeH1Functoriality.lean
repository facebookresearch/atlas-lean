/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealCoefficientNativeIntegerIntertwiner
public import MathlibExt.RingTheory.OriginalIdealGaugeClassNativeH1Comparison
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Original ideal coefficients act through the existing native H1 functor

An auxiliary carrier specifies a common lift height without a smallness premise.
Actual coefficient intertwiners lift to native representation morphisms over lifted
integer scalars. The existing cohomology map and H1 projection retain those morphisms
and their original pointwise ideal coefficients.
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

/-- **The actual ideal representation lifts to an explicitly chosen common height.**
Fix an arbitrary group \(G\), ring \(R\), two-sided ideal \(I\), and
\(v:G\to R^\times\). Let \(H:\mathrm{Type}\,u_H\) specify a lift height;
no inhabitant, finiteness or smallness of \(H\) is required. Put
\(U=\max(u_G,u_R,u_H)\). The native factory uses lifted integers, group and ideal,
and retains \(g\cdot b=v(g)bv(g)^{-1}\) through their actual down maps.

Source: derived here.
-/
def idealConjugationIntRepAtHeight (H : Type uH) (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) :
    Rep.{max uG uR uH} (ULift.{max uG uR uH} ℤ) (ULift.{max uR uH} G) := by
  letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
  letI : DistribMulAction (ULift.{max uR uH} G) (ULift.{max uG uH} I) := inferInstance
  letI : SMulCommClass (ULift.{max uR uH} G) (ULift.{max uG uR uH} ℤ)
      (ULift.{max uG uH} I) :=
    ⟨fun g z b => by
      apply ULift.ext
      change unitIdealConjugation I (v g.down) (z.down • b.down) =
        z.down • unitIdealConjugation I (v g.down) b.down
      exact (unitIdealConjugation I (v g.down)).map_zsmul z.down b.down⟩
  exact Rep.ofDistribMulAction (ULift.{max uG uR uH} ℤ)
    (ULift.{max uR uH} G) (ULift.{max uG uH} I)

/-- **The chosen-height representation retains original unit conjugation.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(H:\mathrm{Type}\,u_H\) specify an auxiliary lift
height; no inhabitant or smallness condition is required.

Source: derived here.
-/
theorem idealConjugationIntRepAtHeight_down (H : Type uH) (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (g : ULift.{max uR uH} G) (b : ULift.{max uG uH} I) :
    ((idealConjugationIntRepAtHeight H I v).ρ g b).down =
      unitIdealConjugation I (v g.down) b.down := rfl

/-- **Actual original ideal coefficients lift to native representation morphisms.**
Fix an arbitrary group \(G\), rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), \(v:G\to R^\times\), and
an auxiliary height carrier \(H\). Use height \(S\times H\) for the source and
\(R\times H\) for the target. Both representations then have common scalar,
group and module height \(\max(u_G,u_R,u_S,u_H)\). The native morphism sends
\[\hat b\longmapsto\mathrm{up}(f_I(\mathrm{down}(\hat b))).\]
Its integer linearity and intertwining law come from the actual original coefficient map.

Source: derived here.
-/
def idealCoefficientNativeRepHomAtHeight (H : Type uH) (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    idealConjugationIntRepAtHeight (S × H) I v ⟶
      idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v) :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun b => ULift.up (originalIdealCoefficientIntIntertwiner I J f h v b.down)
          map_add' := fun a b => by
            apply ULift.ext
            change idealCoefficientAddMap I J f h (a.down + b.down) =
              idealCoefficientAddMap I J f h a.down + idealCoefficientAddMap I J f h b.down
            exact map_add _ _ _
          map_smul' := fun z b => by
            apply ULift.ext
            change idealCoefficientAddMap I J f h (z.down • b.down) =
              z.down • idealCoefficientAddMap I J f h b.down
            exact map_zsmul (idealCoefficientAddMap I J f h) z.down b.down }
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro b
        apply ULift.ext
        exact unitIdealConjugation_coefficient_naturality I J f h (v g.down) b.down }

/-- **The lifted native coefficient morphism retains the actual original ideal value.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.

Source: derived here.
-/
theorem idealCoefficientNativeRepHomAtHeight_down (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (b : ULift.{max uG uS uH} I) :
    (idealCoefficientNativeRepHomAtHeight H I J f h v b).down =
      idealCoefficientAddMap I J f h b.down := rfl

/-- **Actual original ideal coefficients induce the existing native H1 map.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.

Source: derived here.
-/
def idealCoefficientNativeH1MapAtHeight (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    groupCohomology.H1 (idealConjugationIntRepAtHeight (S × H) I v) ⟶
      groupCohomology.H1 (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v)) :=
  groupCohomology.map (MonoidHom.id (ULift.{max uR uS uH} G))
    (idealCoefficientNativeRepHomAtHeight H I J f h v) 1

/-- **The native H1 coefficient map is exactly the existing cohomology functor's map.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.

Source: derived here.
-/
theorem idealCoefficientNativeH1MapAtHeight_functor (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    idealCoefficientNativeH1MapAtHeight H I J f h v =
      (groupCohomology.functor (ULift.{max uG uR uS uH} ℤ)
        (ULift.{max uR uS uH} G) 1).map
        (idealCoefficientNativeRepHomAtHeight H I J f h v) := rfl

/-- **The actual native H1 projection commutes with original coefficient transport.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.

Source: derived here.
-/
theorem idealCoefficientNativeH1MapAtHeight_projection (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    groupCohomology.H1π (idealConjugationIntRepAtHeight (S × H) I v) ≫
        idealCoefficientNativeH1MapAtHeight H I J f h v =
      groupCohomology.mapCocycles₁ (MonoidHom.id (ULift.{max uR uS uH} G))
        (idealCoefficientNativeRepHomAtHeight H I J f h v) ≫
        groupCohomology.H1π
          (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v)) := by
  exact groupCohomology.H1π_comp_map (MonoidHom.id (ULift.{max uR uS uH} G))
    (idealCoefficientNativeRepHomAtHeight H I J f h v)

/-- **Actual coefficient transport retains native H1 cocycle representatives.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
Then
\[H^1(\Phi_f)(H1\pi(a))=H1\pi(Z^1(\Phi_f)(a)).\]
Both sides use the existing native maps and the actual original ideal coefficient.

Source: derived here.
-/
theorem idealCoefficientNativeH1MapAtHeight_projection_apply (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (a : groupCohomology.cocycles₁ (idealConjugationIntRepAtHeight (S × H) I v)) :
    idealCoefficientNativeH1MapAtHeight H I J f h v
        (groupCohomology.H1π (idealConjugationIntRepAtHeight (S × H) I v) a) =
      groupCohomology.H1π
        (idealConjugationIntRepAtHeight (R × H) J (mappedUnitGroupBase f v))
        (groupCohomology.mapCocycles₁ (MonoidHom.id (ULift.{max uR uS uH} G))
          (idealCoefficientNativeRepHomAtHeight H I J f h v) a) := by
  exact ConcreteCategory.congr_hom
    (idealCoefficientNativeH1MapAtHeight_projection H I J f h v) a

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
