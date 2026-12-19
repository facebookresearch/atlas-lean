/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCrossedQuotientUnitGaugeClassAction
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Algebra.Module.ULift

/-!
# The original ideal conjugation action gives the actual native integer representation

The original group representation acts on its actual two-sided ideal by additive
unit conjugation. Its integer scalar compatibility is earned from that additive
map. Native cocycle and coboundary predicates then identify the original crossed
coefficients and principal differences, retaining independent original universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open MathlibExt.SquareZeroBoundary
open MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **Original unit conjugation earns a distributive group action on the actual ideal.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\), and
\(v:G\to R^\times\). Define \(g\cdot b=v(g)bv(g)^{-1}\) in the original ideal.
The existing additive conjugation equivalences and the actual group-homomorphism
laws of \(v\) give identity, product, zero and addition laws. No commutative-ring
or square-zero hypothesis is needed, and the group and ring universes are independent.

Source: derived here.
-/
def originalIdealConjugationDistribMulAction (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : DistribMulAction G I where
  smul g b := unitIdealConjugation I (v g) b
  one_smul b := by
    change unitIdealConjugation I (v 1) b = b
    rw [map_one, unitIdealConjugation_one]
  mul_smul g h b := by
    change unitIdealConjugation I (v (g * h)) b =
      unitIdealConjugation I (v g) (unitIdealConjugation I (v h) b)
    rw [map_mul, unitIdealConjugation_mul] <;> rfl
  smul_zero g := (unitIdealConjugation I (v g)).map_zero
  smul_add g a b := (unitIdealConjugation I (v g)).map_add a b

/-- **The original ideal action commutes with actual integer coefficients.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).
For \(g\in G,z\in\mathbb Z,b\in I\),
\[g\cdot(zb)=z(g\cdot b).\]
The equality is the existing additive equivalence's integer-multiple law, so no
\(R\)-linear action or noncommutative scalar-functor hypothesis is imposed.

Source: derived here.
-/
def originalIdealConjugationIntScalarComm (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) :
    letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
    SMulCommClass G ℤ I := by
  letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
  exact ⟨fun g z b => (unitIdealConjugation I (v g)).map_zsmul z b⟩

/-- **The original action gives the actual native integer representation.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
def originalIdealConjugationIntRep (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : Rep.{uR} ℤ G := by
  letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
  letI : SMulCommClass G ℤ I := originalIdealConjugationIntScalarComm I v
  exact Rep.ofDistribMulAction ℤ G I

/-- **The native integer representation retains the original unit-conjugation value.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
theorem originalIdealConjugationIntRep_apply (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (g : G) (b : I) :
    (originalIdealConjugationIntRep I v).ρ g b = unitIdealConjugation I (v g) b := rfl

/-- **Original crossed coefficients are exactly the native independent-world one-cocycles.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
theorem originalCrossedCoeff_iff_nativeIsCocycle (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a : G → I) :
    letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
    groupCohomology.IsCocycle₁ a ↔ a 1 = 0 ∧ ∀ g h : G,
      a (g * h) = a g + unitIdealConjugation I (v g) (a h) := by
  letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
  constructor
  · intro ha
    refine ⟨groupCohomology.map_one_of_isCocycle₁ ha, ?_⟩
    intro g h
    have hm := ha g h
    change a (g * h) = unitIdealConjugation I (v g) (a h) + a g at hm
    simpa only [add_comm] using hm
  · rintro ⟨_, ha⟩
    intro g h
    change a (g * h) = unitIdealConjugation I (v g) (a h) + a g
    simpa only [add_comm] using ha g h

/-- **The original principal difference is the native coboundary with the opposite coefficient.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).
Therefore
\[\mathrm{IsCoboundary}_1(a)\iff
 \exists b\in I,\ \forall g,\ a(g)=b-v(g)bv(g)^{-1}.\]
The actual coefficient correspondence is \(c=-b\), with no intended-equality premise.

Source: derived here.
-/
theorem originalPrincipal_iff_nativeIsCoboundary (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a : G → I) :
    letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
    groupCohomology.IsCoboundary₁ a ↔
      ∃ b : I, ∀ g : G, a g = b - unitIdealConjugation I (v g) b := by
  letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    intro g
    have hcg := hc g
    change unitIdealConjugation I (v g) c - c = a g at hcg
    rw [map_neg]
    calc
      a g = unitIdealConjugation I (v g) c - c := hcg.symm
      _ = -c - -unitIdealConjugation I (v g) c := by abel
  · rintro ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    intro g
    change unitIdealConjugation I (v g) (-b) - (-b) = a g
    rw [map_neg]
    calc
      -unitIdealConjugation I (v g) b - (-b) = b - unitIdealConjugation I (v g) b := by abel
      _ = a g := (hb g).symm

/-- **The native coboundary predicate detects the actual original principal range.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).
With the earned action,
\[\mathrm{IsCoboundary}_1(a)\iff a\in\operatorname{range}(d_v).\]
The witness and its original pointwise coefficient are retained; the sign change
comes only from the native \(g\cdot c-c\) convention.

Source: derived here.
-/
theorem originalPrincipalRange_iff_nativeIsCoboundary (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
    groupCohomology.IsCoboundary₁ a.val ↔
      a ∈ (principalCrossedIdealCoefficientAddMap I v).range := by
  letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
  rw [originalPrincipal_iff_nativeIsCoboundary]
  constructor
  · rintro ⟨b, hb⟩
    apply AddMonoidHom.mem_range.mpr
    refine ⟨b, ?_⟩
    apply Subtype.ext
    funext g
    exact (hb g).symm
  · intro ha
    obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp ha
    refine ⟨b, ?_⟩
    intro g
    exact (congrArg (fun z : originalCrossedIdealCoefficientAddSubgroup I v => z.val g) hb).symm

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
