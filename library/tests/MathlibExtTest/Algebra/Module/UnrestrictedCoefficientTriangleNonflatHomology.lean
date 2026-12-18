import MathlibExt.Algebra.Module.CoefficientOriginalNativeFamilyCoefficientTransport
import MathlibExtTest.Algebra.Module.UnrestrictedPolynomialTensorFourNonflat

/-!
# Actual nonflat coefficient transport with nonzero mapped homology

The original polynomial three-term piece has zero first map and injective
multiplication by four as its second map. It is exact at the original middle module.
The actual tensor-with-ZMod-four reader sends both maps to zero, while its middle
module contains the genuine nonzero polynomial tensor probe.

Its mapped middle homology is therefore not a zero object. Native map identity and
homology composition still hold, illustrating why the unrestricted coefficient
triangle APIs assume only the properties they use and do not claim mapped exactness.

Source: the original polynomial scalar injectivity, actual tensor-four map calculation,
nonzero tensor probe and native exactness/homology equivalence.
-/

noncomputable section

namespace MathlibExtTest.UnrestrictedCoefficientTriangleNonflat

open CategoryTheory CategoryTheory.Limits
open UnrestrictedPolynomialEightFourTwo

/-- The original injective polynomial piece has zero first map and multiplication
by four as its second map. Source: the actual integer polynomial module and scalar map. -/
def originalInjectivePiece : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (0 : ModuleCat.of ℤ coefficients ⟶ ModuleCat.of ℤ coefficients)
    (ModuleCat.ofHom (multiply 4)) (by simp)

/-- The original piece is exact: the original second map is injective and the
first map has zero image. Source: integer polynomial scalar cancellation. -/
theorem originalInjectivePiece_exact : originalInjectivePiece.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro p hp
  have hi := ProjectivePolynomialScalarConnecting.scalarCoefficient_injective 4 (by norm_num)
  have hz : p = 0 := hi (hp.trans (map_zero (multiply 4)).symm)
  exact ⟨0, hz.symm⟩

/-- The actual mapped piece loses middle exactness: its two maps vanish while
its original middle tensor probe remains nonzero. Source: tensor-four map zero,
the genuine tensor probe and native elementwise exactness. -/
theorem tensorFour_originalInjectivePiece_not_exact :
    ¬ (originalInjectivePiece.map tensorFour).Exact := by
  intro h
  have hg : (originalInjectivePiece.map tensorFour).g fourTensorProbe = 0 := by
    change tensorFour.map (ModuleCat.ofHom (multiply 4)) fourTensorProbe = 0
    rw [tensorFour_map_multiplyFour_zero]
    rfl
  obtain ⟨p, hp⟩ := (ShortComplex.moduleCat_exact_iff
    (originalInjectivePiece.map tensorFour)).1 h fourTensorProbe hg
  have hf : (originalInjectivePiece.map tensorFour).f = 0 := by
    change tensorFour.map (0 : ModuleCat.of ℤ coefficients ⟶ ModuleCat.of ℤ coefficients) = 0
    exact tensorFour.map_zero _ _
  rw [hf] at hp
  exact fourTensorProbe_ne_zero hp.symm

/-- The actual mapped middle homology is not a zero object. Source: the proved
loss of actual middle exactness and native exactness/zero-homology equivalence,
not a supplied nonzero homology class or faithful coefficient-reader premise. -/
theorem tensorFour_originalInjectivePiece_homology_not_isZero :
    ¬ IsZero (originalInjectivePiece.map tensorFour).homology := by
  intro h
  exact tensorFour_originalInjectivePiece_not_exact
    ((originalInjectivePiece.map tensorFour).exact_iff_isZero_homology.2 h)

/-- The actual mapped identity induces identity on that genuinely nonzero homology.
Source: the native coefficient mapping functor and homology identity laws. -/
theorem tensorFour_originalInjectivePiece_homology_identity :
    ShortComplex.homologyMap (tensorFour.mapShortComplex.map (𝟙 originalInjectivePiece)) =
      𝟙 (originalInjectivePiece.map tensorFour).homology := by
  rw [Functor.map_id, ShortComplex.homologyMap_id]

/-- Original exactness, failed mapped exactness and genuinely nonzero mapped
homology hold together, while the original nonsplit source diagram retains its earned
native connecting isomorphism. Source: actual independent coefficient transport controls. -/
theorem unrestricted_family_nonflat_homology_controls :
    originalInjectivePiece.Exact ∧ ¬ (originalInjectivePiece.map tensorFour).Exact ∧
      ¬ IsZero (originalInjectivePiece.map tensorFour).homology ∧
      IsIso originalSnakeInput.δ :=
  ⟨originalInjectivePiece_exact, tensorFour_originalInjectivePiece_not_exact,
    tensorFour_originalInjectivePiece_homology_not_isZero, originalSnakeInput_delta_isIso⟩

end MathlibExtTest.UnrestrictedCoefficientTriangleNonflat
