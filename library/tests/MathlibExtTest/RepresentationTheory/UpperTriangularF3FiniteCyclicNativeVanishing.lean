/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalIdealFiniteCyclicOperatorVanishing
public import MathlibExtTest.RingTheory.UpperTriangularIdealOriginalNonflatCoefficient

/-!
# The original upper-triangular F3 ideal has native finite-cyclic vanishing in every degree

The native units of F3 form the original two-element cyclic group. Their actual
diagonal-unit representation on the upper-triangular ring acts by negation on
the nonzero square-zero ideal. The already-computed difference involution feeds
the existing native finite-cyclic cohomology isomorphisms in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.UpperTriangularFiniteCyclic

open MathlibExtTest.UpperTriangularIdealDifference
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.OriginalIdealFiniteCyclic

/-- **Original F3 scalars give a native multiplicative diagonal map into the triangular ring.**
Use the original native ring \(UT_2(\mathbb Z/3)\). For \(a\in\mathbb Z/3\),
\[d(a)=\operatorname{diag}(1,a)\in UT_2(\mathbb Z/3).\]
Original diagonal multiplication gives \(d(ab)=d(a)d(b)\) and \(d(1)=1\).
This is a monoid map, with no additive-map assertion.

Source: derived here.
-/
def diagonalScalarMonoidMap : ZMod 3 →* UT where
  toFun a := ⟨Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : ZMod 3) else a),
    Matrix.blockTriangular_diagonal _⟩
  map_one' := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, ite_self]
  map_mul' a b := by
    apply Subtype.ext
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false, one_mul]

/-- **The original F3 unit group gives the actual native diagonal-unit representation.**
Use \(G=(\mathbb Z/3)^\times\) and the actual multiplicative diagonal map \(d\).
The existing native units functor gives
\[v:G\to UT_2(\mathbb Z/3)^\times,\qquad v(u)=\operatorname{diag}(1,u).\]
The native inverse values come from the original unit inverse under \(d\).

Source: derived here.
-/
def finiteDiagonalRepresentation : (ZMod 3)ˣ →* UTˣ :=
  Units.map diagonalScalarMonoidMap

/-- **The original unit two is the actual nontrivial F3 unit-group generator.**
Use \(G=(\mathbb Z/3)^\times\). The original coefficient \(2\) has inverse \(2\),
so \(s=(2,2)\in G\). Its original ring-unit products are one.

Source: derived here.
-/
def finiteGenerator : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩

/-- **Every original F3 coefficient has one of its three literal values.**
For \(a\in\mathbb Z/3\),
\[a=0\ \lor\ a=1\ \lor\ a=2.\]
The finite native coefficient carrier supplies the original values.

Source: derived here.
-/
private theorem f3_original_values (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> decide

/-- **The original unit two generates the actual finite F3 unit group.**
Use \(G=(\mathbb Z/3)^\times\) and the original \(s=(2,2)\).
Every original unit has value one or two, since its value cannot be zero.
Thus
\[\forall u\in G,\quad u\in\langle s\rangle.\]
The native powers use original integer exponents zero and one.

Source: derived here.
-/
theorem finiteGenerator_generates : ∀ u : (ZMod 3)ˣ, u ∈ Subgroup.zpowers finiteGenerator := by
  intro u
  apply Subgroup.mem_zpowers_iff.mpr
  rcases f3_original_values u.val with h0 | h1 | h2
  · exact (Units.ne_zero u h0).elim
  · refine ⟨(0 : ℤ), ?_⟩
    rw [zpow_zero]
    apply Units.ext
    exact h1.symm
  · refine ⟨(1 : ℤ), ?_⟩
    rw [zpow_one]
    apply Units.ext
    exact h2.symm

/-- **The actual finite generator retains the original triangular diagonal unit.**
Use \(G,s,v\) above and the original \(D=\operatorname{diag}(1,2)\).
Then
\[v(s)=D.\]
The equality compares the actual original native unit values.

Source: derived here.
-/
theorem finiteDiagonalRepresentation_generator :
    finiteDiagonalRepresentation finiteGenerator = diagonalUnit := by
  apply Units.ext
  rfl

/-- **The actual finite-group ideal difference is the already-computed original operator.**
Use \(G,s,v\), the original strict-upper ideal \(I\),
and the original integer representation \(v_\infty\).
Since both generators give \(D\),
\[L_s^v=L_{\mathrm{ofAdd}(1)}^{v_\infty}.\]
The nonzero square-zero ideal and the original unit-conjugation order are retained.

Source: derived here.
-/
theorem finiteDiagonal_difference_eq_original :
    originalIdealDifferenceOperator strictUpperIdeal finiteDiagonalRepresentation finiteGenerator =
      originalIdealDifferenceOperator strictUpperIdeal diagonalIntegerRepresentation
        (Multiplicative.ofAdd (1 : ℤ)) := by
  apply AddMonoidHom.ext
  intro b
  change b - MathlibExt.SquareZeroBoundary.unitIdealConjugation strictUpperIdeal
      (finiteDiagonalRepresentation finiteGenerator) b =
    b - MathlibExt.SquareZeroBoundary.unitIdealConjugation strictUpperIdeal
      (diagonalIntegerRepresentation (Multiplicative.ofAdd (1 : ℤ))) b
  rw [finiteDiagonalRepresentation_generator, diagonalIntegerRepresentation_generator]

/-- **The actual finite-group ideal difference is bijective from the original F3 calculation.**
Use \(G,s,v,I\) above. The original computed involution \(L=2\cdot\mathrm{id}_I\)
gives
\[L_s^v:I\to I\quad\text{bijective}.\]
Neither a generator-operator nor a cohomology outcome is assumed.

Source: derived here.
-/
theorem finiteDiagonal_difference_bijective :
    Function.Bijective
      (originalIdealDifferenceOperator strictUpperIdeal finiteDiagonalRepresentation
        finiteGenerator) := by
  rw [finiteDiagonal_difference_eq_original]
  exact strictUpperIdeal_difference_bijective

/-- **The actual finite-cyclic ideal representation has zero native cohomology in every degree.**
Use \(UT_2(\mathbb Z/3)\), its actual nonzero square-zero ideal \(I\), \(G,s,v\) above.
Original generation and computed actual difference bijectivity give
\[\forall n\in\mathbb N,\qquad H^n(\widehat G,\widehat A_v)\text{ is a native zero object}.\]
The proof uses the existing native finite-cyclic norm/cohomology models, not a new periodic complex.

Source: derived here.
-/
theorem finiteDiagonal_all_native_cohomology_isZero :
    ∀ n : ℕ, CategoryTheory.Limits.IsZero
      (groupCohomology (normalizedIdealConjugationIntRep strictUpperIdeal
        finiteDiagonalRepresentation) n) := by
  exact originalIdeal_nativeFiniteCyclic_all_isZero strictUpperIdeal finiteDiagonalRepresentation
    finiteGenerator finiteGenerator_generates finiteDiagonal_difference_bijective

end MathlibExtTest.UpperTriangularFiniteCyclic
