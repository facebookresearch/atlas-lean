/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealCoefficientNativeH1Iso

/-!
# The actual original quotient-unit action maps through the existing native H1 functor

The original quotient-unit ideal action commutes with the earned representation
under the actual quotient commutation condition. Its lifted integer-linear map
is a native representation endomorphism. Native H1 projection naturality then
identifies its action with the original gauge-quotient action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **The actual original quotient-unit action gives a native integer representation map.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.
Let \(C_q:I\simeq^+I\) be the existing actual quotient-unit action.
The lifted map
\[\Phi_q(\hat b)=\mathrm{up}(C_q(\mathrm{down}(\hat b)))\]
is an integer-linear endomorphism of the actual normalized native representation.

Source: derived here.
-/
def originalQuotientUnitNativeRepHom (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ g : G, Commute q (idealUnitReduction I (v g))) :
    normalizedIdealConjugationIntRep I v ⟶ normalizedIdealConjugationIntRep I v :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun b => ULift.up (quotientUnitIdealAction I hI q b.down)
          map_add' := fun a b => by
            apply ULift.ext
            exact map_add _ _ _
          map_smul' := fun z b => by
            apply ULift.ext
            exact (quotientUnitIdealAction I hI q).map_zsmul z.down b.down }
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro b
        apply ULift.ext
        exact quotientUnitIdealAction_originalRepresentation_commute I hI v q hq g.down b.down }

/-- **The original quotient unit acts through the existing native H1 functor.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.
The existing native cohomology map gives
\[H^1(\Phi_q):H^1(\widehat A_v)\longrightarrow H^1(\widehat A_v).\]
The original group map is identity, and the coefficient map is the actual lifted \(C_q\).

Source: derived here.
-/
def originalQuotientUnitNativeH1Map (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ g : G, Commute q (idealUnitReduction I (v g))) :
    groupCohomology.H1 (normalizedIdealConjugationIntRep I v) ⟶
      groupCohomology.H1 (normalizedIdealConjugationIntRep I v) :=
  groupCohomology.map (MonoidHom.id (ULift.{uR} G))
    (originalQuotientUnitNativeRepHom I hI v q hq) 1

/-- **The native H1 action retains actual original crossed coefficients.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.
Then
\[H^1(\Phi_q)(F_v(a))=F_v(Q_q(a)).\]
The proof uses native H1 projection naturality and the original lifted coefficient value.

Source: derived here.
-/
theorem originalQuotientUnitNativeH1Map_crossed (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ g : G, Commute q (idealUnitReduction I (v g)))
    (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalQuotientUnitNativeH1Map I hI v q hq (originalCrossedNativeH1Map I v a) =
      originalCrossedNativeH1Map I v (originalCrossedQuotientUnitAddMap I hI v q hq a) := by
  have h := ConcreteCategory.congr_hom
    (groupCohomology.H1π_comp_map (MonoidHom.id (ULift.{uR} G))
      (originalQuotientUnitNativeRepHom I hI v q hq))
    (originalCrossedNativeCocyclesEquiv I v a)
  change originalQuotientUnitNativeH1Map I hI v q hq (originalCrossedNativeH1Map I v a) =
    groupCohomology.H1π (normalizedIdealConjugationIntRep I v)
      (groupCohomology.mapCocycles₁ (MonoidHom.id (ULift.{uR} G))
        (originalQuotientUnitNativeRepHom I hI v q hq)
        (originalCrossedNativeCocyclesEquiv I v a)) at h
  rw [h]
  apply congrArg (groupCohomology.H1π (normalizedIdealConjugationIntRep I v))
  apply Subtype.ext
  funext g
  rfl

/-- **The actual gauge-model comparison retains the original quotient-unit action.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.

Source: derived here.
-/
theorem originalGaugeClassNativeH1Equiv_quotientUnit (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q : (R ⧸ I)ˣ)
    (hq : ∀ g : G, Commute q (idealUnitReduction I (v g)))
    (x : originalCrossedIdealCoefficientAddSubgroup I v ⧸
      (principalCrossedIdealCoefficientAddMap I v).range) :
    originalQuotientUnitNativeH1Map I hI v q hq (originalGaugeClassNativeH1Equiv I v x) =
      originalGaugeClassNativeH1Equiv I v
        (originalCrossedQuotientUnitGaugeClassMap I hI v q hq x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro a
  exact originalQuotientUnitNativeH1Map_crossed I hI v q hq a

/-- **The original identity quotient unit gives the native representation identity.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.
For the actual original quotient-unit action,
\[\Phi_1=\mathrm{id}_{\widehat A_v}.\]
This uses the existing original identity action on ideal coefficients.

Source: derived here.
-/
theorem originalQuotientUnitNativeRepHom_one (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (v : G →* Rˣ)
    (h1 : ∀ g : G, Commute (1 : (R ⧸ I)ˣ) (idealUnitReduction I (v g))) :
    originalQuotientUnitNativeRepHom I hI v 1 h1 = 𝟙 _ := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  apply ULift.ext
  change quotientUnitIdealAction I hI 1 b.down = b.down
  rw [quotientUnitIdealAction_one]

/-- **Actual quotient-unit representation maps retain their original ordered product.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.
Then
\[\Phi_r\,\Phi_q=\Phi_{qr}.\]
The arrow order applies \(C_r\) first and \(C_q\) second, retaining the original product \(qr\).

Source: derived here.
-/
theorem originalQuotientUnitNativeRepHom_comp (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q r : (R ⧸ I)ˣ)
    (hq : ∀ g : G, Commute q (idealUnitReduction I (v g)))
    (hr : ∀ g : G, Commute r (idealUnitReduction I (v g))) :
    originalQuotientUnitNativeRepHom I hI v r hr ≫
        originalQuotientUnitNativeRepHom I hI v q hq =
      originalQuotientUnitNativeRepHom I hI v (q * r)
        (originalQuotientUnitRepresentationCommute_mul I v q r hq hr) := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  apply ULift.ext
  exact (congrArg (fun e : I ≃+ I => e b.down) (quotientUnitIdealAction_mul I hI q r)).symm

/-- **The existing native H1 functor retains the original ordered quotient-unit product.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Assume every pair of original elements of \(I\) has zero
product.

Source: derived here.
-/
theorem originalQuotientUnitNativeH1Map_comp (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (q r : (R ⧸ I)ˣ)
    (hq : ∀ g : G, Commute q (idealUnitReduction I (v g)))
    (hr : ∀ g : G, Commute r (idealUnitReduction I (v g))) :
    originalQuotientUnitNativeH1Map I hI v r hr ≫
        originalQuotientUnitNativeH1Map I hI v q hq =
      originalQuotientUnitNativeH1Map I hI v (q * r)
        (originalQuotientUnitRepresentationCommute_mul I v q r hq hr) := by
  unfold originalQuotientUnitNativeH1Map
  rw [← groupCohomology.map_id_comp, originalQuotientUnitNativeRepHom_comp]

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
