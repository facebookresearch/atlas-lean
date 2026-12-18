import MathlibExtTest.Algebra.Module.UnrestrictedPolynomialEightFourTwo
import Lean.Elab.Tactic.Omega

/-!
# The original polynomial eight-four source projection is nonsplit

The actual original source projection \(\mathbb Z[X]/8\to\mathbb Z[X]/4\)
cannot have a linear section. Such a section sends the original class of one to
an element congruent to one modulo four, but linearity requires that element to
be killed by four modulo eight. Its integer coefficient at zero cannot satisfy both.

The unrestricted original native connecting class therefore applies to a genuine
nonsplit source projection, retaining its already-earned nonzero primitive class.

Source: original quotient representatives, linear scalar compatibility and integer
coefficient-zero arithmetic. No desired nonsplitting or nonzero class is an input.
-/

noncomputable section

namespace MathlibExtTest.UnrestrictedPolynomialEightFourTwo

open CategoryTheory CategoryTheory.Limits

/-- The original class of one modulo the observation-four kernel is killed by four.
Source: its original polynomial four-range quotient equation. -/
theorem originalOne_four_smul_zero :
    (4 : ℤ) • observeFour.ker.mkQ (1 : coefficients) = 0 := by
  rw [← map_smul]
  apply Submodule.Quotient.mk_eq_zero.mpr
  change (multiply 4).range.mkQ ((4 : ℤ) • (1 : coefficients)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact ⟨1, rfl⟩

/-- The actual original eight-four quotient projection has no linear section.
Source: its literal one-class, quotient representatives and coefficient-zero equations,
without a supplied nonsplitting hypothesis. -/
theorem sourceProjection_no_linear_section :
    ¬ ∃ σ : (coefficients ⧸ observeFour.ker) →ₗ[ℤ] (coefficients ⧸ observeEight.ker),
      sourceProjection.comp σ = LinearMap.id := by
  rintro ⟨σ, hσ⟩
  let oneClass := observeFour.ker.mkQ (1 : coefficients)
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective observeEight.ker (σ oneClass)
  have hπ := congrArg (fun f => f oneClass) hσ
  change sourceProjection (σ oneClass) = oneClass at hπ
  rw [← hp] at hπ
  change observeFour.ker.mkQ p = observeFour.ker.mkQ (1 : coefficients) at hπ
  have hfour := (Submodule.Quotient.eq observeFour.ker).1 hπ
  change (multiply 4).range.mkQ (p - 1) = 0 at hfour
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_eq_zero.mp hfour
  change (4 : ℤ) • q = p - 1 at hq
  have hz := congrArg σ originalOne_four_smul_zero
  rw [map_smul, map_zero] at hz
  rw [← hp, ← map_smul] at hz
  have height := Submodule.Quotient.mk_eq_zero.mp hz
  change (multiply 8).range.mkQ ((4 : ℤ) • p) = 0 at height
  obtain ⟨t, ht⟩ := Submodule.Quotient.mk_eq_zero.mp height
  change (8 : ℤ) • t = (4 : ℤ) • p at ht
  have hq₀ := congrArg (Polynomial.lcoeff ℤ 0) hq
  have ht₀ := congrArg (Polynomial.lcoeff ℤ 0) ht
  norm_num [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hq₀ ht₀
  omega

/-- The actual nonsplit original source projection supports a genuinely nonzero
unrestricted native connecting class. Source: the independently earned no-section
proof and the primitive native-exactness connecting obstruction. -/
theorem nonsplit_source_and_nonzero_original_connecting_control :
    (¬ ∃ σ : (coefficients ⧸ observeFour.ker) →ₗ[ℤ] (coefficients ⧸ observeEight.ker),
      sourceProjection.comp σ = LinearMap.id) ∧
      originalConnectingClass originalTwoKernelClass ≠ 0 :=
  ⟨sourceProjection_no_linear_section, originalConnectingClass_two_ne_zero⟩

end MathlibExtTest.UnrestrictedPolynomialEightFourTwo
