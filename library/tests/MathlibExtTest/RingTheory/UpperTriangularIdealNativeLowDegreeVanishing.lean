/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.RingTheory.UpperTriangularIdealCentralDifferenceData

/-!
# The original upper-triangular F3 operator earns native H0/H1 vanishing and unique gauges

The original diagonal unit acts by negation on the strict upper ideal. Its actual
central difference is multiplication by two, whose square is identity over F3.
Thus the structural original operator is bijective, native H0 and H1 vanish, and
every original quotient lift has a unique invisible kernel-unit gauge from the base.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.UpperTriangularIdealDifference

open MathlibExt.UnitGroupLiftReconstruction
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.SquareZeroBoundary

/-- **The actual F3 difference coefficient equals integer multiplication by two.**
For an original \(x\in\mathbb Z/3\),
\[x-2x=2x.\]
The equality uses the original ring characteristic, not a desired operator identity.

Source: derived here.
-/
private theorem f3_difference_two (x : ZMod 3) : x - x * 2 = (2 : ℤ) • x := by
  rw [zsmul_eq_mul]
  calc
    x - x * 2 = (-1 : ZMod 3) * x := by ring
    _ = 2 * x := by congr 1; decide

/-- **The actual integer-two F3 coefficient has square identity.**
For an original \(x\in\mathbb Z/3\),
\[2(2x)=x.\]
The original coefficient four is one in the actual residue ring.

Source: derived here.
-/
private theorem f3_two_square (x : ZMod 3) : (2 : ℤ) • ((2 : ℤ) • x) = x := by
  rw [zsmul_eq_mul, zsmul_eq_mul]
  calc
    2 * (2 * x) = (4 : ZMod 3) * x := by ring
    _ = x := by norm_num

/-- **The original strict-upper ideal difference is the actual integer-two map.**
Use \(UT_2(\mathbb Z/3)\), its actual strict-upper ideal \(I\),
\(G=\mathrm{Multiplicative}(\mathbb Z)\),
the original diagonal-unit representation \(v\), and \(s=\mathrm{ofAdd}(1)\).
For every original \(b\in I\),
\[L_s(b)=b-v(s)bv(s)^{-1}=2b.\]
The original diagonal coordinates and below-diagonal entry are zero; the remaining
actual \((0,1)\) coordinate is multiplied by two.

Source: derived here.
-/
theorem strictUpperIdeal_difference_eq_two (b : strictUpperIdeal) :
    originalIdealDifferenceOperator strictUpperIdeal diagonalIntegerRepresentation
        (Multiplicative.ofAdd (1 : ℤ)) b = (2 : ℤ) • b := by
  have hb := strictUpperIdeal_coordinates b
  change b - unitIdealConjugation strictUpperIdeal
    (diagonalIntegerRepresentation (Multiplicative.ofAdd (1 : ℤ))) b = (2 : ℤ) • b
  rw [diagonalIntegerRepresentation_generator]
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [unitIdealConjugation, diagonalUnit, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply, hb.1, hb.2.1, hb.2.2] <;>
    norm_num <;>
    simpa only [zsmul_eq_mul] using f3_difference_two (b.val.val 0 1)

/-- **The actual original strict-upper difference operator is involutive.**
Use \(UT_2(\mathbb Z/3)\), \(I,G,v,s\) above. The computed actual integer-two map gives
\[L_s(L_s(b))=b\quad(b\in I).\]
The coefficient identity is checked in the original matrix coordinates.

Source: derived here.
-/
theorem strictUpperIdeal_difference_involutive :
    Function.Involutive (originalIdealDifferenceOperator strictUpperIdeal
      diagonalIntegerRepresentation (Multiplicative.ofAdd (1 : ℤ))) := by
  intro b
  rw [strictUpperIdeal_difference_eq_two, strictUpperIdeal_difference_eq_two]
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change (2 : ℤ) • ((2 : ℤ) • b.val.val i j) = b.val.val i j
  exact f3_two_square _

/-- **The actual original strict-upper difference operator is bijective.**
Use \(UT_2(\mathbb Z/3)\), \(I,G,v,s\) above. The actual involution proves
\[L_s:I\to I\quad\text{is bijective}.\]
No injectivity, surjectivity, vanishing or gauge outcome is imposed as a premise.

Source: derived here.
-/
theorem strictUpperIdeal_difference_bijective :
    Function.Bijective (originalIdealDifferenceOperator strictUpperIdeal
      diagonalIntegerRepresentation (Multiplicative.ofAdd (1 : ℤ))) :=
  ⟨strictUpperIdeal_difference_involutive.injective,
    strictUpperIdeal_difference_involutive.surjective⟩

/-- **The original integer generator is actually central in its original group.**
Use \(G=\mathrm{Multiplicative}(\mathbb Z)\) and \(s=\mathrm{ofAdd}(1)\).
Then \(sg=gs\) for every original \(g\in G\).
The structural centrality comes from the original commutative integer group.

Source: derived here.
-/
theorem originalIntegerGenerator_central :
    ∀ g : Multiplicative ℤ, Commute (Multiplicative.ofAdd (1 : ℤ)) g := by
  intro g
  change Multiplicative.ofAdd (1 : ℤ) * g = g * Multiplicative.ofAdd (1 : ℤ)
  exact mul_comm _ _

/-- **The actual original matrix difference earns zero native H0.**
Use \(UT_2(\mathbb Z/3)\), \(I,G,v,s\) above. The computed actual operator is injective,
so the existing native normalized representation has
\[\forall x\in H^0(\widehat A_v),\quad x=0.\]
The original nonzero ideal coefficient remains; no absence-of-invariants premise is assumed.

Source: derived here.
-/
theorem strictUpperIdeal_nativeH0_zero :
    ∀ x : groupCohomology.H0
      (normalizedIdealConjugationIntRep strictUpperIdeal diagonalIntegerRepresentation), x = 0 :=
  originalNativeH0_zero_of_difference_injective strictUpperIdeal diagonalIntegerRepresentation
    (Multiplicative.ofAdd (1 : ℤ)) strictUpperIdeal_difference_bijective.1

/-- **The actual original matrix difference earns zero native H1.**
Use \(UT_2(\mathbb Z/3)\), \(I,G,v,s\) above. Centrality and computed actual
difference bijectivity make original crossed coefficients principal. Consequently
\[\forall x\in H^1(\widehat A_v),\quad x=0.\]
The existing native H1 model is used, with no expected-isomorphism or vanishing premise.

Source: derived here.
-/
theorem strictUpperIdeal_nativeH1_zero :
    ∀ x : groupCohomology.H1
      (normalizedIdealConjugationIntRep strictUpperIdeal diagonalIntegerRepresentation), x = 0 :=
  originalNativeH1_zero_of_central_difference_bijective strictUpperIdeal
    diagonalIntegerRepresentation (Multiplicative.ofAdd (1 : ℤ))
    originalIntegerGenerator_central strictUpperIdeal_difference_bijective

/-- **Every original quotient lift has an actual invisible kernel-unit gauge from the base.**
Use \(UT_2(\mathbb Z/3)\), its nonzero square-zero ideal \(I\), and the original
integer representation \(v\). For an actual original lift \(m\) with \(\bar m=\bar v\),
native H1 vanishing and the proved gauge criterion give
\[\exists b\in I,\qquad (1+b)v(g)(1+b)^{-1}=m(g)\quad(g\in G).\]
The original group maps, ideal coefficients and unit order are retained.

Source: derived here.
-/
theorem strictUpperIdeal_original_lift_has_gauge
    (m : Multiplicative ℤ →* UTˣ)
    (hm : ∀ g : Multiplicative ℤ,
      idealUnitReduction strictUpperIdeal (m g) =
        idealUnitReduction strictUpperIdeal (diagonalIntegerRepresentation g)) :
    ∃ b : strictUpperIdeal, originalUnitGroupKernelGauge strictUpperIdeal
      strictUpperIdeal_products b diagonalIntegerRepresentation = m := by
  apply (originalUnitGroupKernelGauge_exists_iff_nativeH1_eq strictUpperIdeal
    strictUpperIdeal_products diagonalIntegerRepresentation m diagonalIntegerRepresentation
    (fun _ => rfl) hm).mpr
  exact (strictUpperIdeal_nativeH1_zero _).trans (strictUpperIdeal_nativeH1_zero _).symm

/-- **The original invisible gauge coefficient is uniquely detected by the actual difference.**
Use \(UT_2(\mathbb Z/3)\), \(I,G,v,s\) above. If original gauges \(b,c\in I\)
give the same original lift of \(v\), then
\[\Gamma_b(v)=\Gamma_c(v)\implies b=c.\]
The recovered coefficients cancel to \(L_s(b)=L_s(c)\), and actual operator injectivity detects
the original coefficient. No unique-gauge outcome is assumed.

Source: derived here.
-/
theorem strictUpperIdeal_original_gauge_injective :
    Function.Injective (fun b : strictUpperIdeal =>
      originalUnitGroupKernelGauge strictUpperIdeal strictUpperIdeal_products b
        diagonalIntegerRepresentation) := by
  intro b c hbc
  have hb := actualUnitLiftIdealCoefficient_kernelGauge strictUpperIdeal strictUpperIdeal_products
    b diagonalIntegerRepresentation diagonalIntegerRepresentation (fun _ => rfl)
    (Multiplicative.ofAdd (1 : ℤ))
  have hc := actualUnitLiftIdealCoefficient_kernelGauge strictUpperIdeal strictUpperIdeal_products
    c diagonalIntegerRepresentation diagonalIntegerRepresentation (fun _ => rfl)
    (Multiplicative.ofAdd (1 : ℤ))
  rw [hbc] at hb
  apply strictUpperIdeal_difference_bijective.1
  exact add_left_cancel (hb.symm.trans hc)

end MathlibExtTest.UpperTriangularIdealDifference
