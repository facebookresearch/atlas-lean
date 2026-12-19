/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalIdealTrivialCyclicArithmeticCohomology
public import MathlibExtTest.RingTheory.NonflatSquareZeroSplitRouteCoefficientControls
public import Mathlib.Tactic.FinCases

/-!
# Original nonflat split Mod2 coefficients give nonzero classes in every positive cyclic degree

Keep the actual native split ring, its projection-kernel ideal and original
nonzero coefficient epsilon. The actual group is Multiplicative(ZMod2), acting
through the original trivial unit representation. Cardinal annihilation earns
both zero cyclic differentials and nonzero native classes in every positive degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatPositiveCyclicClasses

open CategoryTheory MathlibExt.SquareZeroBoundary
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.OriginalFiniteCyclicCoefficients
open MathlibExtTest.NonflatSplitRouteCoefficients

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)
local notation "G" => Multiplicative (ZMod 2)

/-- **The original cyclic group has its actual unit additive generator.**
Fix \(G=\operatorname{Multiplicative}(\mathbb Z/2)\). Its original generator is
\[g=\operatorname{ofAdd}(1).\]
The original ring is \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), with projection-kernel
ideal \(I\) and the published nonzero coefficient \(\varepsilon=(0,1)\in I\).

Source: derived here.
-/
def originalModTwoCyclicGenerator : G := Multiplicative.ofAdd (1 : ZMod 2)

/-- **The actual original Mod2 generator generates the whole original group.**
For \(G,g\) above, the two original residues have their integer-power witnesses:
\[G=\langle g\rangle.\]
No expected cohomology or periodic-resolution conclusion is used.

Source: derived here.
-/
theorem originalModTwoCyclicGenerator_generates :
    ∀ x : G, x ∈ Subgroup.zpowers originalModTwoCyclicGenerator := by
  intro x
  fin_cases x
  · exact Subgroup.mem_zpowers_iff.mpr ⟨0, rfl⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simp [originalModTwoCyclicGenerator]⟩

/-- **The original Mod2 cyclic group has actual cardinality two.**
For the original finite group \(G\) above,
\[|G|=2.\]
The cardinality is computed from the original two residues.

Source: derived here.
-/
theorem originalModTwoCyclicGroup_card : Fintype.card G = 2 := by
  change Fintype.card (ZMod 2) = 2
  exact ZMod.card 2

/-- **The actual original split ring has its trivial cyclic unit representation.**
With \(G,T,I\) as above, the original base unit map is
\[v:G\longrightarrow T^\times,\qquad v(x)=1.\]
The nonzero original ideal and its ring action are retained.

Source: derived here.
-/
def originalModTwoCyclicUnitBase : G →* Tˣ := 1

/-- **The actual original cyclic unit map fixes every original ideal coefficient.**
For the original \(I,v\) above and all \(x\in G,b\in I\),
\[v(x)b\,v(x)^{-1}=b.\]
This compares the actual original unit conjugation maps on the actual ideal.

Source: derived here.
-/
theorem originalModTwoCyclicUnitBase_action_trivial (x : G) (b : squareZeroIdeal) :
    unitIdealConjugation squareZeroIdeal (originalModTwoCyclicUnitBase x) b = b := by
  simp [originalModTwoCyclicUnitBase, unitIdealConjugation]

/-- **Every original Mod2 residue is killed by additive doubling.**
For the original residue \(z\in\mathbb Z/2\),
\[z+z=0.\]
Both original residues are computed directly.

Source: derived here.
-/
theorem originalModTwo_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

/-- **The actual original cyclic cardinality annihilates the nonzero original ideal.**
For the original split ring ideal \(I\) and original group \(G\),
\[|G|\,b=0\qquad(b\in I).\]
The proof uses both actual Mod2 coordinates of the original coefficient, rather
than any zero-ideal or cohomology premise.

Source: derived here.
-/
theorem originalModTwoCyclicCard_annihilates_ideal (b : squareZeroIdeal) :
    (Fintype.card G) • b = 0 := by
  rw [originalModTwoCyclicGroup_card, two_nsmul]
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · change b.val.fst + b.val.fst = 0
    exact originalModTwo_add_self _
  · change b.val.snd + b.val.snd = 0
    exact originalModTwo_add_self _

/-- **Every original positive cyclic degree has the actual nonzero ideal coefficient chart.**
With the original \(G,T,I,v,g\) above and \(n>0\), the native integer ideal
representation \(\widehat A_{I,v}\) has
\[H^n(G,\widehat A_{I,v})\simeq\operatorname{ULift}(I).\]
The actual trivial unit action and actual cardinality-two annihilation earn this
chart through the existing native cyclic resolution and zero-differential data.

Source: derived here.
-/
def originalModTwoPositiveCyclicClassIso (n : ℕ) (hn : 0 < n) :
    groupCohomology
        (normalizedIdealConjugationIntRep squareZeroIdeal originalModTwoCyclicUnitBase) n ≅
      ModuleCat.of (ULift ℤ) (ULift squareZeroIdeal) :=
  originalIdealPositiveCyclicCohomologyIso squareZeroIdeal originalModTwoCyclicUnitBase
    originalModTwoCyclicGenerator originalModTwoCyclicGenerator_generates
    originalModTwoCyclicUnitBase_action_trivial originalModTwoCyclicCard_annihilates_ideal n hn

/-- **The original coefficient epsilon defines an actual class in every positive degree.**
For \(n>0\) and the original chart \(E_n:H^n\simeq\operatorname{ULift}(I)\), define
\[c_n=E_n^{-1}(\operatorname{up}(\varepsilon)).\]
The original nonzero coefficient \(\varepsilon\in I\) is used in every degree.

Source: derived here.
-/
def originalModTwoPositiveCyclicClass (n : ℕ) (hn : 0 < n) :
    groupCohomology
      (normalizedIdealConjugationIntRep squareZeroIdeal originalModTwoCyclicUnitBase) n :=
  (originalModTwoPositiveCyclicClassIso n hn).inv (ULift.up epsilon)

/-- **The actual original epsilon class is nonzero in every positive cyclic degree.**
For the original \(c_n\) above and every \(n>0\),
\[c_n\ne0.\]
The native chart inverse is injective, and the original epsilon is nonzero.

Source: derived here.
-/
theorem originalModTwoPositiveCyclicClass_nonzero (n : ℕ) (hn : 0 < n) :
    originalModTwoPositiveCyclicClass n hn ≠ 0 := by
  intro h
  have hi := (originalModTwoPositiveCyclicClassIso n hn).toLinearEquiv.symm.injective
  have hu : (ULift.up epsilon : ULift squareZeroIdeal) = 0 := by
    apply hi
    change (originalModTwoPositiveCyclicClassIso n hn).inv (ULift.up epsilon) =
      (originalModTwoPositiveCyclicClassIso n hn).inv 0
    simpa only [originalModTwoPositiveCyclicClass, map_zero] using h
  exact epsilon_nonzero (congrArg ULift.down hu)

/-- **Original nonzero cyclic classes coexist with the actual nonflat integral obstruction.**
For the original split ring, ideal and every \(n>0\),
\[c_n\ne0,\qquad 2:\mathbb Z\to\mathbb Z\text{ is injective},\qquad
  2\otimes1_T\text{ is not injective}.\]
The original published epsilon tensor witnesses the monicity loss; the actual
cyclic class uses the same nonzero square-zero coefficient.

Source: derived here.
-/
theorem originalModTwoPositiveCyclicClass_and_nonflat_integer_control (n : ℕ) (hn : 0 < n) :
    originalModTwoPositiveCyclicClass n hn ≠ 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) :=
  ⟨originalModTwoPositiveCyclicClass_nonzero n hn,
    integerTwo_original_injective, integerTwo_tensor_not_injective⟩

end MathlibExtTest.NonflatPositiveCyclicClasses
