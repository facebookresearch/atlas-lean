import MathlibExtTest.Algebra.Module.OriginalNonsplitFourPolynomialKernelGenerators
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

/-!
# Original residue-two coefficient detector on the nonsplit source kernel

The actual four-polynomial generator is surjective onto the original source kernel.
A generator polynomial with zero four-class has even coefficient at zero, so its
original residue-two coefficient descends through that actual generator.

The descended coefficient detector sends the original four-class of one to residue
one. No expected inverse, nonzero tensor or source section is supplied.

Source: actual source quotient kernels, coefficient-zero integer arithmetic and
native `LinearMap.liftOfSurjective`.
-/

noncomputable section

namespace MathlibExtTest.OriginalNonsplitSourceRowTensorDetection

open UnrestrictedPolynomialEightFourTwo

/-- The original polynomial coefficient at zero is reduced to the integer residue-two module. -/
def coefficientZeroModTwo : coefficients →ₗ[ℤ] ZMod 2 :=
  (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (Polynomial.lcoeff ℤ 0)

/-- Zero of the actual four-generator forces its original coefficient-zero residue
 to vanish. Source: the original eight-range equation and integer coefficient arithmetic. -/
theorem fourGenerator_kernel_le_coefficientZero_kernel :
    fourPolynomialGenerator.ker ≤ coefficientZeroModTwo.ker := by
  intro p hp
  change fourPolynomialGenerator p = 0 at hp
  have he := congrArg Subtype.val hp
  have hk := Submodule.Quotient.mk_eq_zero.mp he
  change (multiply 8).range.mkQ ((4 : ℤ) • p) = 0 at hk
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_eq_zero.mp hk
  change (8 : ℤ) • q = (4 : ℤ) • p at hq
  have hc := congrArg (Polynomial.lcoeff ℤ 0) hq
  norm_num [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hc
  have hpeq : Polynomial.coeff p 0 = 2 * Polynomial.coeff q 0 := by omega
  change (Polynomial.coeff p 0 : ZMod 2) = 0
  rw [hpeq, Int.cast_mul]
  norm_num

/-- The actual original source kernel has its descended coefficient-zero residue
map, earned from generator surjectivity and actual kernel containment. -/
def originalSourceKernelModTwo : sourceProjection.ker →ₗ[ℤ] ZMod 2 :=
  (fourPolynomialGenerator.liftOfSurjective fourPolynomialGenerator_surjective)
    ⟨coefficientZeroModTwo, fourGenerator_kernel_le_coefficientZero_kernel⟩

/-- The descended detector retains each original generator polynomial's residue coefficient. -/
theorem originalSourceKernelModTwo_generator (p : coefficients) :
    originalSourceKernelModTwo (fourPolynomialGenerator p) = coefficientZeroModTwo p :=
  LinearMap.equivOfSurjective_apply fourPolynomialGenerator_surjective
    fourGenerator_kernel_le_coefficientZero_kernel

/-- The original four-class of polynomial one has residue-one detector value,
which is a genuine nonzero original source coefficient. -/
theorem originalSourceKernelModTwo_one :
    originalSourceKernelModTwo (fourPolynomialGenerator 1) = 1 := by
  rw [originalSourceKernelModTwo_generator]
  norm_num [coefficientZeroModTwo, Polynomial.lcoeff_apply]

end MathlibExtTest.OriginalNonsplitSourceRowTensorDetection
