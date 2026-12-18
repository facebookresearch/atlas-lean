import MathlibExtTest.Algebra.Module.UnrestrictedPolynomialNonsplitSource
import MathlibExtTest.Algebra.Module.ProjectivePolynomialScalarKernelCriteria
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# A genuine tensor-four loss beside the nonsplit original polynomial diagram

The original polynomial eight-four source projection is nonsplit and its chosen
native connecting map is an earned isomorphism. The actual polynomial four-map
sequence is independently short exact over integers.

Tensoring that original four-map sequence with \(\mathbb Z/4\) sends its injective
first map to zero, on a genuinely nonzero original tensor. Thus the same coefficient
world gives a concrete nonflat reader, without any presumed preservation of exactness.

Source: original polynomial quotient exactness, native tensor-right maps, coefficient-zero
tensor detection and the independently earned nonsplit connecting model.
-/

noncomputable section

namespace MathlibExtTest.UnrestrictedPolynomialEightFourTwo

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

/-- The actual original polynomial four-map sequence uses its raw quotient projection. -/
def originalFourSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (multiply 4)) (ModuleCat.ofHom observeFour) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    exact Submodule.Quotient.mk_eq_zero.mpr ⟨p, rfl⟩)

/-- The original four-map polynomial sequence is exact by its actual quotient kernel. -/
theorem originalFourSequence_exact : originalFourSequence.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro p hp
  exact Submodule.Quotient.mk_eq_zero.mp hp

/-- The original four-map sequence is short exact; scalar four is genuinely injective
and its original quotient projection is surjective. -/
theorem originalFourSequence_shortExact : originalFourSequence.ShortExact := by
  refine ⟨originalFourSequence_exact, ?_, ?_⟩
  · apply (ModuleCat.mono_iff_injective _).2
    exact ProjectivePolynomialScalarConnecting.scalarCoefficient_injective 4 (by norm_num)
  · apply (ModuleCat.epi_iff_surjective _).2
    exact Submodule.mkQ_surjective (multiply 4).range

/-- The actual coefficient reader tensors with the native integer-module \(\mathbb Z/4\). -/
abbrev tensorFour : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  tensorRight (ModuleCat.of ℤ (ZMod 4))

/-- The original tensor of the polynomial one and residue one is the concrete probe. -/
def fourTensorProbe : coefficients ⊗[ℤ] ZMod 4 :=
  (1 : coefficients) ⊗ₜ[ℤ] (1 : ZMod 4)

/-- The original tensor probe is nonzero. Its coefficient-zero tensor reader followed
by the native left unitor gives the actual nonzero residue one. -/
theorem fourTensorProbe_ne_zero : fourTensorProbe ≠ 0 := by
  intro hz
  have h := congrArg (fun z => TensorProduct.lid ℤ (ZMod 4)
    (TensorProduct.map (Polynomial.lcoeff ℤ 0) LinearMap.id z)) hz
  norm_num [fourTensorProbe, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    Polynomial.lcoeff_apply] at h

/-- Tensoring the original polynomial multiplication-by-four map gives zero.
This is proved on actual tensor generators using the residue-four scalar equation. -/
theorem tensorFour_map_multiplyFour_zero :
    tensorFour.map (ModuleCat.ofHom (multiply 4)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · exact map_zero _
  · intro p n
    change ((4 : ℤ) • p) ⊗ₜ[ℤ] n = 0
    rw [TensorProduct.smul_tmul]
    have hn : (4 : ℤ) • n = 0 := by norm_num [zsmul_eq_mul]
    rw [hn, TensorProduct.tmul_zero]
  · intro z z' hz hz'
    rw [map_add, hz, hz', zero_add]

/-- The original short exact polynomial four-map sequence loses short exactness
under the actual tensor-four reader, by the nonzero original probe and zero first map. -/
theorem tensorFour_originalFourSequence_not_shortExact :
    ¬ (originalFourSequence.map tensorFour).ShortExact := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (originalFourSequence.map tensorFour).f).1 h.mono_f
  apply fourTensorProbe_ne_zero
  apply hi
  change tensorFour.map (ModuleCat.ofHom (multiply 4)) fourTensorProbe =
    tensorFour.map (ModuleCat.ofHom (multiply 4)) 0
  rw [tensorFour_map_multiplyFour_zero]
  rfl

/-- The original nonsplit source quotient, nonzero unrestricted class, earned native
connecting isomorphism, and concrete nonflat tensor-four sequence all hold in the
same integer polynomial coefficient world. No conclusion is supplied as a premise. -/
theorem unrestricted_nonsplit_native_iso_and_nonflat_tensor_controls :
    (¬ ∃ σ : (coefficients ⧸ observeFour.ker) →ₗ[ℤ] (coefficients ⧸ observeEight.ker),
      sourceProjection.comp σ = LinearMap.id) ∧
      originalConnectingClass originalTwoKernelClass ≠ 0 ∧
      IsIso originalSnakeInput.δ ∧ originalFourSequence.ShortExact ∧
      ¬ (originalFourSequence.map tensorFour).ShortExact :=
  ⟨sourceProjection_no_linear_section, originalConnectingClass_two_ne_zero,
    originalSnakeInput_delta_isIso, originalFourSequence_shortExact,
    tensorFour_originalFourSequence_not_shortExact⟩

end MathlibExtTest.UnrestrictedPolynomialEightFourTwo
