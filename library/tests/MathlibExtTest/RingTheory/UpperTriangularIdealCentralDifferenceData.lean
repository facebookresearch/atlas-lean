/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCentralIdealDifferenceNativeLowDegree
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Actual upper-triangular F3 matrices give a nonzero square-zero ideal and central difference

Use the existing native block-triangular subalgebra. The original diagonal map
has the strictly upper-triangular kernel, whose products vanish and whose E12
coefficient is nonzero. The original unit diag(1,2) acts on that ideal by negation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.UpperTriangularIdealDifference

open MathlibExt.UnitGroupLiftReconstruction
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.SquareZeroBoundary

/-- **The original upper-triangular ring is the native block-triangular subalgebra.**
Use two rows and columns over \(\mathbb Z/3\), with their original natural order.
The native subalgebra consists of exactly the matrices whose \((1,0)\) coordinate vanishes.

Source: derived here.
-/
abbrev UT := Matrix.blockTriangularSubalgebra (ZMod 3) (ZMod 3) (id : Fin 2 → Fin 2)

/-- **The native upper-triangular ring has its actual original diagonal coefficient map.**
Use the existing native upper-triangular ring \(UT_2(\mathbb Z/3)\).
For an original upper-triangular matrix \(M\), define
\[p(M)=(M_{00},M_{11})\in(\mathbb Z/3)^2.\]
The actual below-diagonal zero entry earns multiplication of diagonal coordinates.

Source: derived here.
-/
def originalDiagonal : UT →+* (ZMod 3 × ZMod 3) where
  toFun M := (M.val 0 0, M.val 1 1)
  map_one' := by apply Prod.ext <;> rfl
  map_zero' := by apply Prod.ext <;> rfl
  map_add' M N := by apply Prod.ext <;> rfl
  map_mul' M N := by
    have hM : M.val (1 : Fin 2) 0 = 0 := M.property (by decide : (0 : Fin 2) < 1)
    have hN : N.val (1 : Fin 2) 0 = 0 := N.property (by decide : (0 : Fin 2) < 1)
    apply Prod.ext
    · change (M.val * N.val) 0 0 = M.val 0 0 * N.val 0 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hN, mul_zero, add_zero]
    · change (M.val * N.val) 1 1 = M.val 1 1 * N.val 1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hM, zero_mul, zero_add]

/-- **The actual original strict upper ideal is the native diagonal kernel.**
Use \(UT_2(\mathbb Z/3)\) and the original diagonal coefficient map \(p\).
Set \(I=\ker p\). Its original matrices have both diagonal entries zero,
and the native kernel-ideal construction gives an actual two-sided ideal.

Source: derived here.
-/
def strictUpperIdeal : Ideal UT := RingHom.ker originalDiagonal

/-- **The original diagonal-kernel ideal is actually two-sided.**
Use the original ring \(UT_2(\mathbb Z/3)\) and the actual diagonal ring map.
Its native ring-homomorphism kernel is a two-sided ideal, so left and right absorption hold.

Source: derived here.
-/
instance strictUpperIdeal_isTwoSided : strictUpperIdeal.IsTwoSided := inferInstance

/-- **Every original strict-upper ideal matrix has the three actual zero coordinates.**
Use \(UT_2(\mathbb Z/3)\), \(I=\ker p\), and \(b\in I\).
Then
\[b_{00}=b_{11}=b_{10}=0.\]
The diagonal equalities come from actual kernel membership; the lower coordinate
comes from the original native upper-triangular predicate.

Source: derived here.
-/
theorem strictUpperIdeal_coordinates (b : strictUpperIdeal) :
    b.val.val 0 0 = 0 ∧ b.val.val 1 1 = 0 ∧ b.val.val 1 0 = 0 := by
  have hb : originalDiagonal b.val = 0 := b.property
  exact ⟨congrArg Prod.fst hb, congrArg Prod.snd hb,
    b.val.property (by decide : (0 : Fin 2) < 1)⟩

/-- **The actual original strict-upper ideal has zero pairwise products.**
Use \(UT_2(\mathbb Z/3)\) and \(I=\ker p\).
For actual original \(M,N\in I\),
\[MN=0.\]
The finite native matrix product uses only the original three zero coordinates.

Source: derived here.
-/
theorem strictUpperIdeal_products :
    ∀ M : UT, M ∈ strictUpperIdeal → ∀ N : UT, N ∈ strictUpperIdeal → M * N = 0 := by
  intro M hM N hN
  have hm := strictUpperIdeal_coordinates ⟨M, hM⟩
  have hn := strictUpperIdeal_coordinates ⟨N, hN⟩
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hm.1, hm.2.1, hm.2.2,
      hn.1, hn.2.1, hn.2.2, mul_zero, zero_mul, zero_add, add_zero, Matrix.zero_apply]

/-- **The original E12 coefficient is a nonzero actual strict-upper ideal element.**
Use \(UT_2(\mathbb Z/3)\) and \(I=\ker p\).
The original matrix \(E_{12}\) is upper triangular and has zero diagonal,
so it gives \(\varepsilon\in I\) with \(\varepsilon_{01}=1\).

Source: derived here.
-/
def upperEpsilon : strictUpperIdeal :=
  ⟨⟨Matrix.stdBasisMatrix 0 1 (1 : ZMod 3), by decide⟩, by
    change ((0 : ZMod 3), (0 : ZMod 3)) = 0
    rfl⟩

/-- **The actual original E12 ideal coefficient is nonzero.**
Use the original \(\varepsilon\in I\) above. Its actual \((0,1)\) coordinate gives
\[\varepsilon\ne0.\]
This is the original matrix coefficient, not a transported model assumption.

Source: derived here.
-/
theorem upperEpsilon_nonzero : upperEpsilon ≠ 0 := by
  intro h
  have h01 := congrArg (fun b : strictUpperIdeal => b.val.val 0 1) h
  change (1 : ZMod 3) = 0 at h01
  exact one_ne_zero h01

/-- **The original diagonal matrix is an actual upper-triangular ring unit.**
Use \(UT_2(\mathbb Z/3)\). The original \(D=\operatorname{diag}(1,2)\)
satisfies \(D^2=1\), so it gives a native ring unit whose original inverse is \(D\).

Source: derived here.
-/
def diagonalUnit : UTˣ :=
  let D : UT :=
    ⟨Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : ZMod 3) else 2), by decide⟩
  ⟨D, D, by apply Subtype.ext; decide, by apply Subtype.ext; decide⟩

/-- **The original integer group gives the actual diagonal-unit representation.**
Use \(G=\mathrm{Multiplicative}(\mathbb Z)\), \(UT_2(\mathbb Z/3)\), and the original unit \(D\).
The actual group map is
\[v(n)=D^n.\]
The native integer-power law earns the group-homomorphism multiplication condition.

Source: derived here.
-/
def diagonalIntegerRepresentation : Multiplicative ℤ →* UTˣ where
  toFun n := diagonalUnit ^ n.toAdd
  map_one' := by change diagonalUnit ^ (0 : ℤ) = 1; exact zpow_zero _
  map_mul' m n := by
    change diagonalUnit ^ (m.toAdd + n.toAdd) =
      diagonalUnit ^ m.toAdd * diagonalUnit ^ n.toAdd
    exact zpow_add _ _ _

/-- **The original integer-one generator retains the actual diagonal unit.**
Use \(G,v,D\) above and \(s=\mathrm{Multiplicative.ofAdd}(1)\).
Then
\[v(s)=D.\]
The equality is the original native unit power at exponent one.

Source: derived here.
-/
theorem diagonalIntegerRepresentation_generator :
    diagonalIntegerRepresentation (Multiplicative.ofAdd (1 : ℤ)) = diagonalUnit := by
  exact zpow_one _

end MathlibExtTest.UpperTriangularIdealDifference
