/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealGaugeClassNativeH1Comparison

/-!
# An actual central ideal-difference operator detects native low-degree vanishing

For an original unit representation v and s in its group, the actual additive
operator b↦b-v(s)bv(s)^{-1} detects original fixed coefficients. When s is central
and that operator is bijective, actual crossed coefficients are principal.
The existing native H0 and H1 models then vanish; no cohomology outcome is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **An original group element gives the actual additive ideal-difference operator.**
Fix a group \(G\), arbitrary ring \(R\), two-sided ideal \(I\), original
\(v:G\to R^\times\), and \(s\in G\). Define
\[L_s:I\to^+I,\qquad L_s(b)=b-v(s)bv(s)^{-1}.\]
This is subtraction of the actual native additive conjugation map from the ideal identity.

Source: derived here.
-/
def originalIdealDifferenceOperator (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (s : G) : I →+ I :=
  AddMonoidHom.id I - (unitIdealConjugation I (v s)).toAddMonoidHom

/-- **A central original group element gives commuting ideal conjugation operators.**
Fix \(G,R,I,v,s\), with \(sg=gs\) for every \(g\in G\). For \(b\in I\),
\[\rho(s)\rho(g)b=\rho(g)\rho(s)b,\qquad \rho(g)b=v(g)bv(g)^{-1}.\]
The equality is the original group commutation transported through the actual unit representation.

Source: derived here.
-/
theorem originalCentralIdealConjugation_commute (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (s : G) (hs : ∀ g : G, Commute s g) (g : G) (b : I) :
    unitIdealConjugation I (v s) (unitIdealConjugation I (v g) b) =
      unitIdealConjugation I (v g) (unitIdealConjugation I (v s) b) := by
  have hu : v s * v g = v g * v s := by
    rw [← map_mul, (hs g).eq, map_mul]
  have h := congrArg (fun u => unitIdealConjugation I u b) hu
  simpa only [unitIdealConjugation_mul, AddEquiv.trans_apply] using h

/-- **The actual central difference commutes with original principal coefficients.**
Fix \(G,R,I,v,s\) with actual group centrality. For \(b\in I,g\in G\),
\[L_s(d_vb(g))=d_v(L_sb)(g).\]
The equality uses the actual additive difference and commuting original conjugation maps.

Source: derived here.
-/
theorem originalIdealDifferenceOperator_principal (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (s : G) (hs : ∀ g : G, Commute s g) (b : I) (g : G) :
    originalIdealDifferenceOperator I v s
        ((principalCrossedIdealCoefficientAddMap I v b).val g) =
      (principalCrossedIdealCoefficientAddMap I v
        (originalIdealDifferenceOperator I v s b)).val g := by
  change (b - unitIdealConjugation I (v g) b) -
      unitIdealConjugation I (v s) (b - unitIdealConjugation I (v g) b) =
    (b - unitIdealConjugation I (v s) b) -
      unitIdealConjugation I (v g) (b - unitIdealConjugation I (v s) b)
  rw [map_sub, map_sub, originalCentralIdealConjugation_commute]
  abel

/-- **An original crossed coefficient satisfies the central-difference equation.**
Fix \(G,R,I,v,s\) with actual group centrality and \(a\in Z_v\).
For every original \(g\in G\),
\[L_s(a(g))=d_v(a(s))(g).\]
The two original cocycle expansions of \(a(sg)=a(gs)\) give this equation.

Source: derived here.
-/
theorem originalIdealDifferenceOperator_crossed (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (s : G) (hs : ∀ g : G, Commute s g)
    (a : originalCrossedIdealCoefficientAddSubgroup I v) (g : G) :
    originalIdealDifferenceOperator I v s (a.val g) =
      (principalCrossedIdealCoefficientAddMap I v (a.val s)).val g := by
  have hsg := a.property.2 s g
  have hgs := a.property.2 g s
  rw [(hs g).eq] at hsg
  change a.val g - unitIdealConjugation I (v s) (a.val g) =
    a.val s - unitIdealConjugation I (v g) (a.val s)
  exact sub_eq_sub_iff_add_eq_add.mpr (hsg.symm.trans hgs).symm

/-- **Actual difference bijectivity makes every original crossed coefficient principal.**
Fix \(G,R,I,v,s\), assume actual centrality of \(s\), and assume \(L_s:I\to I\)
is bijective. For every \(a\in Z_v\), choose the actual original coefficient
\(b\) with \(L_s(b)=a(s)\). Then
\[a=d_vb.\]
Injectivity of the actual operator proves the pointwise equality;
no principalness outcome is assumed.

Source: derived here.
-/
theorem originalCrossedCoeff_principal_of_central_difference_bijective
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (s : G)
    (hs : ∀ g : G, Commute s g)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s))
    (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    a ∈ (principalCrossedIdealCoefficientAddMap I v).range := by
  obtain ⟨b, hb⟩ := hL.2 (a.val s)
  apply AddMonoidHom.mem_range.mpr
  refine ⟨b, ?_⟩
  apply Subtype.ext
  funext g
  apply hL.1
  calc
    _ = (principalCrossedIdealCoefficientAddMap I v
        (originalIdealDifferenceOperator I v s b)).val g :=
      originalIdealDifferenceOperator_principal I v s hs b g
    _ = (principalCrossedIdealCoefficientAddMap I v (a.val s)).val g := by rw [hb]
    _ = _ := (originalIdealDifferenceOperator_crossed I v s hs a g).symm

/-- **Actual central-difference bijectivity earns zero in the existing native H1.**
Fix \(G,R,I,v,s\) with actual group centrality and bijective \(L_s\).
Every original crossed coefficient is principal, so the actual native projection gives
\[\forall x\in H^1(\widehat A_v),\quad x=0.\]
Surjectivity of the proved original-to-native H1 map supplies the native representative.

Source: derived here.
-/
theorem originalNativeH1_zero_of_central_difference_bijective
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (s : G)
    (hs : ∀ g : G, Commute s g)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s)) :
    ∀ x : groupCohomology.H1 (normalizedIdealConjugationIntRep I v), x = 0 := by
  intro x
  obtain ⟨a, rfl⟩ := originalCrossedNativeH1Map_surjective I v x
  exact (originalCrossedNativeH1Map_eq_zero_iff I v a).mpr
    (originalCrossedCoeff_principal_of_central_difference_bijective I v s hs hL a)

/-- **Actual difference injectivity detects zero in the existing native H0.**
Fix \(G,R,I,v,s\) and assume the actual operator \(L_s\) is injective.
An original fixed ideal coefficient satisfies \(L_s(b)=0\), hence \(b=0\).
The existing native H0 invariant isomorphism therefore gives
\[\forall x\in H^0(\widehat A_v),\quad x=0.\]
No absence-of-invariants or desired H0-vanishing premise is imposed.

Source: derived here.
-/
theorem originalNativeH0_zero_of_difference_injective
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (s : G)
    (hL : Function.Injective (originalIdealDifferenceOperator I v s)) :
    ∀ x : groupCohomology.H0 (normalizedIdealConjugationIntRep I v), x = 0 := by
  intro x
  let e := groupCohomology.H0Iso (normalizedIdealConjugationIntRep I v)
  have hb : e.hom x = 0 := by
    apply Subtype.ext
    apply ULift.ext
    apply hL
    rw [map_zero]
    have hs := (e.hom x).property (ULift.up s)
    have hsd := congrArg ULift.down hs
    change unitIdealConjugation I (v s) (e.hom x).val.down = (e.hom x).val.down at hsd
    change (e.hom x).val.down -
      unitIdealConjugation I (v s) (e.hom x).val.down = 0
    rw [hsd, sub_self]
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  simpa only [map_zero] using hb

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
