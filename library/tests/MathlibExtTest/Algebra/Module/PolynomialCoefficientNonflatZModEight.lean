import MathlibExt.Algebra.Module.CoefficientComparisonImageReflection
import MathlibExt.Algebra.Module.CoefficientComparisonShortExact
import MathlibExtTest.CategoryTheory.Derived.RelativeTensorAcyclicZModEight
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# A polynomial coefficient sequence lost by tensoring with ZMod eight

Work over \(\mathbb Z\) with \(A=\mathbb Z[X]\). The actual left map is multiplication by
eight, and its cokernel is the native quotient \(A/8A\). Injectivity is proved coefficientwise,
and native quotient representatives give short exactness.

The tensor reader \(P(M)=M\otimes_{\mathbb Z}\mathbb Z/8\) sends the left map to zero.
The tensor \(1\otimes1\) remains nonzero, detected by the actual constant-coefficient map
and native tensor unitor. Thus the mapped sequence is not short exact.

The same original maps instantiate the coefficient-comparison quotient sequence. Its
original scalar-eight class is nonzero and projects to zero, connecting the explicit
polynomial counterexample to the general original-image reflection criterion.

Source: native polynomial coefficient maps, quotient kernels, tensor maps and unitors;
no nonflatness or nonzero-kernel conclusion is supplied as an input.
-/

noncomputable section

namespace MathlibExtTest.PolynomialCoefficientNonflatZModEight

open CategoryTheory
open MathlibExtTest.RelativeTensorAcyclicZModEight
open scoped TensorProduct

/-- The original polynomial coefficient module. -/
abbrev polynomialModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Polynomial ℤ)

/-- The actual native polynomial module morphism is eight times its identity. -/
def multiplyEight : polynomialModule ⟶ polynomialModule := (8 : ℤ) • (𝟙 polynomialModule)

private lemma multiplyEight_apply (p : Polynomial ℤ) : multiplyEight.hom p = (8 : ℤ) • p := by
  simp [multiplyEight]

/-- Multiplication by eight is injective on the original polynomial module, proved on
each original integer coefficient. -/
theorem multiplyEight_injective : Function.Injective multiplyEight := by
  intro p q hpq
  rw [multiplyEight_apply, multiplyEight_apply] at hpq
  apply Polynomial.ext
  intro n
  have hc := congrArg (Polynomial.lcoeff ℤ n) hpq
  have h8 : (8 : ℤ) * p.coeff n = (8 : ℤ) * q.coeff n := by
    simpa [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] using hc
  exact (mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0)) h8

/-- The actual polynomial cokernel module is the native quotient by the range of eight. -/
abbrev quotientModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ
  (Polynomial ℤ ⧸ multiplyEight.hom.range)

/-- The original quotient projection onto the actual polynomial cokernel. -/
def quotientProjection : polynomialModule ⟶ quotientModule :=
  ModuleCat.ofHom multiplyEight.hom.range.mkQ

/-- The original polynomial coefficient short complex has the actual eight map and quotient. -/
def originalShortComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk multiplyEight quotientProjection (by
    apply ModuleCat.hom_ext
    exact Submodule.range_mkQ_comp multiplyEight.hom)

/-- The polynomial sequence is exact because the native quotient kernel is the original
range of multiplication by eight. -/
theorem originalShortComplex_exact : originalShortComplex.Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change multiplyEight.hom.range = multiplyEight.hom.range.mkQ.ker
  exact (Submodule.ker_mkQ _).symm

/-- The original polynomial coefficient sequence is short exact: the left map is
coefficientwise injective and the actual quotient projection is surjective. -/
theorem originalShortComplex_shortExact : originalShortComplex.ShortExact := by
  haveI : Mono multiplyEight := (ModuleCat.mono_iff_injective _).2 multiplyEight_injective
  haveI : Epi quotientProjection := (ModuleCat.epi_iff_surjective _).2
    (Submodule.mkQ_surjective _)
  exact ShortComplex.ShortExact.mk' originalShortComplex_exact (inferInstance) (inferInstance)

/-- The tensor probe is the original polynomial constant tensor the residue unit. -/
def tensorProbe : tensorEight.obj polynomialModule :=
  (1 : Polynomial ℤ) ⊗ₜ[ℤ] (1 : ZMod 8)

/-- The tensor probe is nonzero, detected directly by coefficient zero and the native
tensor unitor into `ZMod 8`. -/
theorem tensorProbe_ne_zero : tensorProbe ≠ 0 := by
  intro hz
  have hc := congrArg ((TensorProduct.lid ℤ (ZMod 8)).toLinearMap.comp
    (TensorProduct.map (Polynomial.lcoeff ℤ 0) (LinearMap.id : ZMod 8 →ₗ[ℤ] ZMod 8))) hz
  norm_num [tensorProbe, TensorProduct.map_tmul, Polynomial.lcoeff_apply,
    TensorProduct.lid_tmul] at hc

private lemma eight_tensor_element (z : tensorEight.obj polynomialModule) : (8 : ℤ) • z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p y =>
    rw [← TensorProduct.tmul_smul]
    have hy : (8 : ℤ) • y = 0 := by simp [zsmul_eq_mul]
    rw [hy, TensorProduct.tmul_zero]
  | add z z' hz hz' => simp only [smul_add, hz, hz', add_zero]

/-- Tensoring the original multiplication-by-eight map gives the literal zero morphism. -/
theorem tensor_multiplyEight_eq_zero : tensorEight.map multiplyEight = 0 := by
  rw [multiplyEight, tensorEight.map_zsmul, tensorEight.map_id]
  ext z
  simpa using eight_tensor_element z

/-- The tensor image of the original left map is not mono: it kills the explicit
nonzero original tensor probe. -/
theorem tensor_multiplyEight_not_mono : ¬ Mono (tensorEight.map multiplyEight) := by
  intro hm
  have hi := (ModuleCat.mono_iff_injective (tensorEight.map multiplyEight)).1 hm
  have hx : tensorEight.map multiplyEight tensorProbe = tensorEight.map multiplyEight 0 := by
    rw [tensor_multiplyEight_eq_zero]
    simp
  exact tensorProbe_ne_zero (hi hx)

/-- The actual original polynomial short exact sequence fails to remain short exact
after the native tensor reader. -/
theorem tensor_originalShortComplex_not_shortExact :
    ¬ (originalShortComplex.map tensorEight).ShortExact := by
  intro hs
  exact tensor_multiplyEight_not_mono hs.mono_f

/-- The first original observation is the polynomial identity. -/
def firstObservation : Polynomial ℤ →ₗ[ℤ] Polynomial ℤ := LinearMap.id

/-- The second original observation is the actual polynomial cokernel quotient. -/
def secondObservation : Polynomial ℤ →ₗ[ℤ]
    (Polynomial ℤ ⧸ multiplyEight.hom.range) := multiplyEight.hom.range.mkQ

/-- The observation square is literal: the second readout after the identity is itself. -/
theorem originalObservationSquare :
    secondObservation.comp firstObservation = secondObservation := by
  simp [firstObservation]

/-- The polynomial observations instantiate the general original coefficient-class projection. -/
def observedProjection : (Polynomial ℤ ⧸ firstObservation.ker) →ₗ[ℤ]
    (Polynomial ℤ ⧸ secondObservation.ker) :=
  LinearMap.coefficientComparisonProjection firstObservation secondObservation secondObservation
    originalObservationSquare

/-- The original scalar-eight polynomial class is nonzero before the second observation. -/
theorem originalEightClass_ne_zero :
    firstObservation.ker.mkQ ((8 : ℤ) • (1 : Polynomial ℤ)) ≠ 0 := by
  intro hz
  have hk := Submodule.Quotient.mk_eq_zero.mp hz
  change ((8 : ℤ) • (1 : Polynomial ℤ)) = 0 at hk
  have hc := congrArg (Polynomial.lcoeff ℤ 0) hk
  norm_num [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hc

/-- The actual second observation kills the same original scalar-eight class. -/
theorem observedProjection_kills_eight :
    observedProjection (firstObservation.ker.mkQ ((8 : ℤ) • (1 : Polynomial ℤ))) = 0 := by
  rw [observedProjection, LinearMap.coefficientComparisonProjection_mk]
  apply Submodule.Quotient.mk_eq_zero.mpr
  change secondObservation ((8 : ℤ) • (1 : Polynomial ℤ)) = 0
  rw [← multiplyEight_apply]
  exact Submodule.Quotient.mk_eq_zero.mpr ⟨1, rfl⟩

/-- The actual polynomial coefficient-class projection is not injective, with an
explicit nonzero original scalar-eight class in its kernel. -/
theorem observedProjection_not_injective : ¬ Function.Injective observedProjection := by
  intro hi
  exact originalEightClass_ne_zero
    (hi (observedProjection_kills_eight.trans observedProjection.map_zero.symm))

/-- The general original quotient sequence is short exact for these actual polynomial
observations, independently of the nonflat tensor reader. -/
theorem observedShortComplex_shortExact :
    (LinearMap.coefficientComparisonShortComplex firstObservation secondObservation
      secondObservation originalObservationSquare).ShortExact :=
  LinearMap.coefficientComparisonShortComplex_shortExact firstObservation secondObservation
    secondObservation originalObservationSquare

/-- The explicit polynomial nonflatness control retains original short exactness,
nonzero source tensor, failure of tensor short exactness and actual observation information loss. -/
theorem polynomial_nonflat_original_coefficient_control :
    originalShortComplex.ShortExact ∧ tensorProbe ≠ 0 ∧
      ¬ (originalShortComplex.map tensorEight).ShortExact ∧
        ¬ Function.Injective observedProjection :=
  ⟨originalShortComplex_shortExact, tensorProbe_ne_zero,
    tensor_originalShortComplex_not_shortExact, observedProjection_not_injective⟩

end MathlibExtTest.PolynomialCoefficientNonflatZModEight
