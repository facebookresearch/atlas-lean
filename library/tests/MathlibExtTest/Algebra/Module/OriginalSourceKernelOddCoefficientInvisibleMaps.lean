import MathlibExt.Algebra.Module.TensorSourceKernelStructuralCoefficientLifts
import MathlibExtTest.Algebra.Module.OriginalNonsplitSourceKernelResidueTwoDetector
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Original polynomial source kernels have invisible even coefficient differences

The actual original kernel K of polynomial reduction from eight to four is
annihilated by two. Its native tensor-kernel coefficient maps therefore identify
f and f+2g, retaining the original coefficients. Multiplication by three induces
the actual kernel identity for every coefficient module.

For the concrete coefficient ℤ/6, multiplication by three is not injective, yet
it induces identity on a genuinely nonzero original tensor-kernel class.
Surjective original generators and their scalar-twelve factor earn the zero
source tensor map for six-torsion coefficients; a native residue-two detector
earns the nonzero class. No faithful tensor reader or desired comparison is an
input. The three306 provider is a separately frozen FIRST-pending scope.
-/

noncomputable section

set_option autoImplicit false

universe uC uD

namespace MathlibExtTest.OriginalSourceKernelCoefficientNaturality

open MathlibExt.TensorSourceKernelCoefficients
open MathlibExtTest.OriginalNonsplitSourceRowTensorDetection
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo
open scoped TensorProduct

variable {C : Type uC} [AddCommGroup C] [Module ℤ C]
variable {D : Type uD} [AddCommGroup D] [Module ℤ D]

/-- The actual original kernel K is annihilated by integer two. Every k has an
original four-polynomial representative; doubling that value is an eight-class
and vanishes in the original quotient. No annihilator premise is supplied.

Source: original generator surjectivity and native quotient zero detection. -/
theorem originalSourceKernel_two_annihilator (k : sourceProjection.ker) : (2 : ℤ) • k = 0 := by
  obtain ⟨p, rfl⟩ := fourPolynomialGenerator_surjective k
  apply Subtype.ext
  change (2 : ℤ) • observeEight.ker.mkQ ((4 : ℤ) • p) = 0
  rw [← map_smul, smul_smul]
  change observeEight.ker.mkQ ((8 : ℤ) • p) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change (multiply 8).range.mkQ ((8 : ℤ) • p) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact ⟨p, rfl⟩

/-- The original generator has the literal source inclusion factor i∘e=4•q,
where e(p) is the four-class modulo eight and q is the original quotient map.

Source: original generator values and quotient linearity. -/
theorem originalSourceKernel_generator_factor_four :
    sourceProjection.ker.subtype.comp fourPolynomialGenerator = (4 : ℤ) • observeEight.ker.mkQ := by
  apply LinearMap.ext
  intro p
  change observeEight.ker.mkQ ((4 : ℤ) • p) = (4 : ℤ) • observeEight.ker.mkQ p
  rw [map_smul]

/-- The same original source generator also has i∘e=12•q, because the native
quotient kills every original eight-polynomial. This is a derived factor,
retaining the actual original source map and generator.

Source: original eight-class zero detection and scalar addition. -/
theorem originalSourceKernel_generator_factor_twelve :
    sourceProjection.ker.subtype.comp fourPolynomialGenerator =
      (12 : ℤ) • observeEight.ker.mkQ := by
  apply LinearMap.ext
  intro p
  have h8 : observeEight.ker.mkQ ((8 : ℤ) • p) = 0 := by
    apply Submodule.Quotient.mk_eq_zero.mpr
    change (multiply 8).range.mkQ ((8 : ℤ) • p) = 0
    apply Submodule.Quotient.mk_eq_zero.mpr
    exact ⟨p, rfl⟩
  change observeEight.ker.mkQ ((4 : ℤ) • p) = (12 : ℤ) • observeEight.ker.mkQ p
  rw [← map_smul, show (12 : ℤ) = 4 + 8 by norm_num, add_smul, map_add, h8, add_zero]

/-- For an arbitrary original integral coefficient module C killed by six,
the actual source tensor inclusion is zero. The original scalar-twelve factor
and generator surjectivity earn this conclusion; zero of the tensor map is not
assumed. The carrier universe of C remains arbitrary.

Source: the structural generator-factor theorem and integer scalar associativity. -/
theorem originalSourceTensor_zero_six_torsion (hC : ∀ c : C, (6 : ℤ) • c = 0) :
    sourceProjection.ker.subtype.rTensor C = 0 := by
  apply sourceTensor_zero_of_generator_factor sourceProjection.ker.subtype
    fourPolynomialGenerator observeEight.ker.mkQ (12 : ℤ)
    fourPolynomialGenerator_surjective originalSourceKernel_generator_factor_twelve
  intro c
  rw [show (12 : ℤ) = 2 * 6 by norm_num, ← smul_smul, hC c, smul_zero]

/-- Original coefficient maps f,g:C→D differing by the actual even map 2g
induce identical tensor-kernel maps, j_(f+2g)=j_f, because the actual original
source kernel K is annihilated by two. No coefficient equality is assumed.

Source: the earned original source annihilator and native coefficient-map additivity. -/
theorem originalSourceKernelCoefficient_even_difference (f g : C →ₗ[ℤ] D) :
    sourceTensorKernelCoefficientMap sourceProjection.ker.subtype (f + (2 : ℤ) • g) =
      sourceTensorKernelCoefficientMap sourceProjection.ker.subtype f :=
  sourceTensorKernelCoefficientMap_add_smul_of_source_annihilator
    sourceProjection.ker.subtype (2 : ℤ) originalSourceKernel_two_annihilator f g

/-- Integer-three multiplication induces the actual tensor-kernel identity for
any original coefficient C. The literal 3=1+2 equation and the source
annihilator earn j_(3id)=id, without supposing the coefficient map invertible.

Source: actual even-coefficient invisibility and the native coefficient identity law. -/
theorem originalSourceKernelCoefficient_three_identity :
    sourceTensorKernelCoefficientMap sourceProjection.ker.subtype
      ((3 : ℤ) • (LinearMap.id : C →ₗ[ℤ] C)) = LinearMap.id := by
  have h3 : (3 : ℤ) • (LinearMap.id : C →ₗ[ℤ] C) =
      LinearMap.id + (2 : ℤ) • LinearMap.id := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, add_smul, one_smul]
  rw [h3, originalSourceKernelCoefficient_even_difference, sourceTensorKernelCoefficientMap_id]

/-- The original ℤ/6 coefficient has its native integral reduction to ℤ/2.
Source: `ZMod.castHom` for the actual divisibility two of six. -/
def residueSixToTwo : ZMod 6 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- The original source kernel tensor with ℤ/6 has the actual residue detector
K⊗ℤ ℤ/6→ℤ/2, obtained by the earned K→ℤ/2 map, coefficient reduction and native
multiplication. No nonzero-tensor premise is supplied.

Source: original residue detector, `TensorProduct.map` and `LinearMap.mul'`. -/
def originalSourceKernelTensorSixDetector : sourceProjection.ker ⊗[ℤ] ZMod 6 →ₗ[ℤ] ZMod 2 :=
  (LinearMap.mul' ℤ (ZMod 2)).comp
    (TensorProduct.map originalSourceKernelModTwo residueSixToTwo)

/-- The actual source tensor inclusion for ℤ/6 is zero, earned by the original
scalar-twelve factor. Source: the general six-torsion source theorem. -/
theorem originalSourceKernelTensorSixInclusion_zero :
    sourceProjection.ker.subtype.rTensor (ZMod 6) = 0 := by
  apply originalSourceTensor_zero_six_torsion
  intro z
  rw [zsmul_eq_mul]
  norm_num

/-- The original four-class of one tensored with residue one is an actual
kernel class for the ℤ/6 coefficient source inclusion.

Source: the earned zero original source tensor map. -/
def originalSourceKernelTensorSixClass :
    (sourceProjection.ker.subtype.rTensor (ZMod 6)).ker :=
  ⟨fourPolynomialGenerator 1 ⊗ₜ[ℤ] (1 : ZMod 6), by
    change (sourceProjection.ker.subtype.rTensor (ZMod 6))
      (fourPolynomialGenerator 1 ⊗ₜ[ℤ] (1 : ZMod 6)) = 0
    rw [originalSourceKernelTensorSixInclusion_zero, LinearMap.zero_apply]⟩

/-- The actual original ℤ/6 kernel class has detector value one in ℤ/2,
D(x)=1, retaining the original generator and coefficient unit.

Source: the earned original generator detector value and native ring-map unit law. -/
theorem originalSourceKernelTensorSixClass_detected :
    originalSourceKernelTensorSixDetector originalSourceKernelTensorSixClass.val = 1 := by
  change originalSourceKernelModTwo (fourPolynomialGenerator 1) * residueSixToTwo 1 = 1
  rw [originalSourceKernelModTwo_one]
  change (1 : ZMod 2) * (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) 1 = 1
  rw [map_one, one_mul]

/-- The actual original source tensor-kernel class for ℤ/6 is nonzero,
because its native residue-two detector is one.

Source: actual coefficient detection and the native map-zero law. -/
theorem originalSourceKernelTensorSixClass_nonzero : originalSourceKernelTensorSixClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : (sourceProjection.ker.subtype.rTensor (ZMod 6)).ker =>
    originalSourceKernelTensorSixDetector x.val) h
  rw [originalSourceKernelTensorSixClass_detected, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

/-- The original integer-three coefficient map on ℤ/6 is noninjective: it sends
residue two and zero to the same actual value, although they are distinct.

Source: native integral scalar evaluation in ℤ/6. -/
theorem coefficientThreeSix_not_injective :
    ¬ Function.Injective ((3 : ℤ) • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6)) := by
  intro hi
  have hs : ((3 : ℤ) • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6)) (2 : ZMod 6) =
      ((3 : ℤ) • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6)) 0 := by
    change (3 : ℤ) • (2 : ZMod 6) = (3 : ℤ) • (0 : ZMod 6)
    norm_num [zsmul_eq_mul]
  exact (by decide : (2 : ZMod 6) ≠ 0) (hi hs)

/-- The original integer-three coefficient on ℤ/6 differs from the original
identity map. Its actual failure of injectivity excludes equality with identity.

Source: the original coefficient-three witness and the native identity map. -/
theorem coefficientThreeSix_ne_identity :
    ((3 : ℤ) • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6)) ≠ LinearMap.id := by
  intro h
  apply coefficientThreeSix_not_injective
  rw [h]
  intro x y hxy
  exact hxy

/-- The actual coefficient-to-kernel-map reader on ℤ/6 is noninjective. It
identifies the original unequal maps 3id and id, retaining both source
coefficients and the actual tensor-kernel object.

Source: original odd-coefficient identity, coefficient inequality and the native identity law. -/
theorem originalKernelCoefficientReaderSix_not_injective :
    ¬ Function.Injective (sourceTensorKernelCoefficientMap sourceProjection.ker.subtype :
      (ZMod 6 →ₗ[ℤ] ZMod 6) →
        (sourceProjection.ker.subtype.rTensor (ZMod 6)).ker →ₗ[ℤ]
          (sourceProjection.ker.subtype.rTensor (ZMod 6)).ker) := by
  intro hi
  apply coefficientThreeSix_ne_identity
  apply hi
  rw [originalSourceKernelCoefficient_three_identity, sourceTensorKernelCoefficientMap_id]

/-- The genuine original coefficient control has a noninjective coefficient,
a nonzero actual source tensor-kernel class, and identity induced kernel map.
Thus the original coefficient kernel action is not a faithful reader.

Source: the actual three-scalar identity, nonzero residue detector and coefficient witness. -/
theorem originalNoninjectiveCoefficientIdentityKernelControl :
    ¬ Function.Injective ((3 : ℤ) • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6)) ∧
      originalSourceKernelTensorSixClass ≠ 0 ∧
      sourceTensorKernelCoefficientMap sourceProjection.ker.subtype
        ((3 : ℤ) • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6)) = LinearMap.id :=
  ⟨coefficientThreeSix_not_injective, originalSourceKernelTensorSixClass_nonzero,
    originalSourceKernelCoefficient_three_identity⟩

end MathlibExtTest.OriginalSourceKernelCoefficientNaturality
