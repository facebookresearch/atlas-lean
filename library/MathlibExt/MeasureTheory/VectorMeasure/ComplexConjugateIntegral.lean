/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.MeasureTheory.Integral.RieszMarkovKakutani.Complex
public import MathlibExt.MeasureTheory.VectorMeasure.ComplexIntegral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Complex-measure conjugation and bounded integral pairings

On any measurable space, conjugating the values of a complex measure leaves
its total variation unchanged. If I_μ(f) denotes integration of a bounded
measurable complex function, then I_conj(μ)(f) = conj(I_μ(conj(f))). The
function norm is the pointwise supremum norm, including on an empty space.

On an R₁ space with the Borel measurable structure, conjugation preserves
regular complex measures. On a compact space it also gives the conjugate
identity for the corresponding continuous integral functionals.
-/
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open MathlibExt.MeasureTheory MathlibExt.MeasureTheory.Function
namespace MathlibExt.MeasureTheory.VectorMeasure
universe u
variable {X : Type u} [MeasurableSpace X]

/-- For a complex measure μ on a measurable space X, conjugateComplexMeasure μ
composes its set values with complex conjugation as a continuous ℝ-linear map. -/
def conjugateComplexMeasure (mu : ComplexMeasure X) : ComplexMeasure X :=
  MeasureTheory.VectorMeasure.mapRangeL Complex.conjCLE.toContinuousLinearMap mu

/-- For a complex measure μ on a measurable space X and any set s ⊆ X, the
conjugate measure has value conj(μ(s)), including when s is not measurable. -/
theorem conjugateComplexMeasure_apply (mu : ComplexMeasure X) (s : Set X) :
    conjugateComplexMeasure mu s = star (mu s) := rfl

/-- For every complex measure μ on a measurable space X, conjugation is
involutive: conjugateComplexMeasure (conjugateComplexMeasure μ) = μ. -/
theorem conjugateComplexMeasure_twice (mu : ComplexMeasure X) :
    conjugateComplexMeasure (conjugateComplexMeasure mu) = mu := by
  ext s
  rw [conjugateComplexMeasure_apply, conjugateComplexMeasure_apply, star_star]

/-- Actual conjugation cannot increase the original variation. -/
private theorem conjugate_variation_le (mu : ComplexMeasure X) :
    (conjugateComplexMeasure mu).variation ≤ mu.variation := by
  apply MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le
  intro s hs
  rw [conjugateComplexMeasure_apply]
  have hnorm : ‖star (mu s)‖ₑ = ‖mu s‖ₑ := by
    simp only [eNorm_eq_nnNorm, nnNorm_star]
  rw [hnorm]
  exact MeasureTheory.VectorMeasure.eNorm_measure_le_variation mu s

/-- For every complex measure μ on a measurable space X, its conjugate has
the same positive total-variation measure on all sets. -/
theorem conjugateComplexMeasure_variation (mu : ComplexMeasure X) :
    (conjugateComplexMeasure mu).variation = mu.variation := by
  apply le_antisymm (conjugate_variation_le mu)
  simpa only [conjugateComplexMeasure_twice] using
    conjugate_variation_le (conjugateComplexMeasure mu)

/-- Actual simple-function inclusion respects addition. -/
private theorem simple_inclusion_add (f g : SimpleFunc X ℂ) :
    BoundedMeasurableFunction.ofSimpleFunc (f + g) =
      BoundedMeasurableFunction.ofSimpleFunc f + BoundedMeasurableFunction.ofSimpleFunc g := by
  apply Subtype.ext
  apply lp.ext
  funext x
  rfl

/-- Every bounded measurable function has actual uniform simple-function approximants. -/
private theorem simple_inclusion_dense :
    Dense (Set.range (BoundedMeasurableFunction.ofSimpleFunc :
      SimpleFunc X ℂ → BoundedMeasurableFunction X)) := by
  rw [Metric.dense_iff]
  intro phi epsilon hepsilon
  obtain ⟨f, hf⟩ := BoundedMeasurableFunction.exists_simpleFunc_norm_sub_lt phi hepsilon
  refine ⟨BoundedMeasurableFunction.ofSimpleFunc f, ?_, ⟨f, rfl⟩⟩
  simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hf

/-- The entire conjugate-integral identity holds on actual measurable simple functions. -/
private theorem complexIntegral_conjugate_simple (mu : ComplexMeasure X)
    (f : SimpleFunc X ℂ) :
    complexIntegral (conjugateComplexMeasure mu) (BoundedMeasurableFunction.ofSimpleFunc f) =
      star (complexIntegral mu (star (BoundedMeasurableFunction.ofSimpleFunc f))) := by
  refine SimpleFunc.induction (motive := fun f =>
    complexIntegral (conjugateComplexMeasure mu) (BoundedMeasurableFunction.ofSimpleFunc f) =
      star (complexIntegral mu (star (BoundedMeasurableFunction.ofSimpleFunc f)))) ?_ ?_ f
  · intro c A hA
    have hfun : BoundedMeasurableFunction.ofSimpleFunc
        (SimpleFunc.piecewise A hA (SimpleFunc.const X c) (SimpleFunc.const X 0)) =
      BoundedMeasurableFunction.indicatorConst A hA c := by
      apply Subtype.ext
      apply lp.ext
      funext x
      by_cases hx : x ∈ A <;>
        simp [BoundedMeasurableFunction.ofSimpleFunc_apply,
          BoundedMeasurableFunction.indicatorConst_apply, hx]
    have hstar : star (BoundedMeasurableFunction.indicatorConst A hA c) =
        BoundedMeasurableFunction.indicatorConst A hA (star c) := by
      apply Subtype.ext
      apply lp.ext
      funext x
      by_cases hx : x ∈ A <;>
        simp [BoundedMeasurableFunction.indicatorConst_apply, hx]
    rw [hfun, hstar, complexIntegral_indicatorConst, complexIntegral_indicatorConst,
      conjugateComplexMeasure_apply, star_mul, star_star]
    exact mul_comm c (star (mu A))
  · intro f g hdisj hf hg
    rw [simple_inclusion_add, star_add, complexIntegral_add, complexIntegral_add,
      hf, hg, star_add]

/-- For a complex measure μ on a measurable space X and any bounded measurable
complex function f, integrating f against the conjugate measure equals the
conjugate of the integral of conj(f) against μ. No topology is required. -/
theorem complexIntegral_conjugateComplexMeasure (mu : ComplexMeasure X)
    (phi : BoundedMeasurableFunction X) :
    complexIntegral (conjugateComplexMeasure mu) phi =
      star (complexIntegral mu (star phi)) := by
  have hleft : Continuous (fun phi : BoundedMeasurableFunction X =>
      complexIntegral (conjugateComplexMeasure mu) phi) :=
    (complexIntegralCLM (conjugateComplexMeasure mu)).continuous
  have hstar : Continuous (star : BoundedMeasurableFunction X → BoundedMeasurableFunction X) := by
    have hisometry : Isometry
        (star : BoundedMeasurableFunction X → BoundedMeasurableFunction X) := by
      apply Isometry.of_dist_eq
      intro phi psi
      change dist (star phi.toLp) (star psi.toLp) = dist phi.toLp psi.toLp
      have hnorm : ‖star phi.toLp - star psi.toLp‖ = ‖phi.toLp - psi.toLp‖ := by
        rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
        congr 1
        funext x
        change ‖star (phi x) - star (psi x)‖ = ‖phi x - psi x‖
        rw [← star_sub, norm_star]
      exact (dist_eq_norm (star phi.toLp) (star psi.toLp)).trans
        (hnorm.trans (dist_eq_norm phi.toLp psi.toLp).symm)
    exact hisometry.continuous
  have hright : Continuous (fun phi : BoundedMeasurableFunction X =>
      star (complexIntegral mu (star phi))) :=
    Complex.continuous_conj.comp ((complexIntegralCLM mu).continuous.comp hstar)
  have hclosed : IsClosed {phi : BoundedMeasurableFunction X |
      complexIntegral (conjugateComplexMeasure mu) phi =
        star (complexIntegral mu (star phi))} := isClosed_eq hleft hright
  have hsub : Set.range (BoundedMeasurableFunction.ofSimpleFunc :
      SimpleFunc X ℂ → BoundedMeasurableFunction X) ⊆
      {phi | complexIntegral (conjugateComplexMeasure mu) phi =
        star (complexIntegral mu (star phi))} := by
    rintro _ ⟨f, rfl⟩
    exact complexIntegral_conjugate_simple mu f
  have hall := closure_minimal hsub hclosed
  have hmem : phi ∈ closure (Set.range (BoundedMeasurableFunction.ofSimpleFunc :
      SimpleFunc X ℂ → BoundedMeasurableFunction X)) := by
    rw [simple_inclusion_dense.closure_eq]
    exact Set.mem_univ phi
  exact hall hmem

/-- For an R₁ Borel space X and a complex measure μ with regular total
variation, conjugateRegularComplexMeasure μ is the conjugate measure with
the same regular total variation. Compactness is not required. -/
def conjugateRegularComplexMeasure [TopologicalSpace X] [R1Space X] [BorelSpace X]
    (mu : RegularComplexMeasure X) : RegularComplexMeasure X :=
  ⟨conjugateComplexMeasure (mu : ComplexMeasure X), by
    change (conjugateComplexMeasure (mu : ComplexMeasure X)).variation.Regular
    rw [conjugateComplexMeasure_variation]
    exact mu.property⟩

/-- For a regular complex measure μ on an R₁ Borel space X, the underlying
complex measure of conjugateRegularComplexMeasure μ is conjugateComplexMeasure μ. -/
theorem conjugateRegularComplexMeasure_coe [TopologicalSpace X] [R1Space X] [BorelSpace X]
    (mu : RegularComplexMeasure X) :
    (conjugateRegularComplexMeasure mu : ComplexMeasure X) =
      conjugateComplexMeasure (mu : ComplexMeasure X) := rfl

/-- For a regular complex measure μ on a compact R₁ Borel space X and a
continuous complex function f, the integral functional of the conjugate
measure at f is the conjugate of the integral functional of μ at conj(f). -/
theorem complexIntegralDual_conjugateRegularComplexMeasure
    [TopologicalSpace X] [R1Space X] [BorelSpace X] [CompactSpace X]
    (mu : RegularComplexMeasure X) (f : C(X, ℂ)) :
    complexIntegralDual (conjugateRegularComplexMeasure mu) f =
      star (complexIntegralDual mu (star f)) := by
  rw [complexIntegralDual_apply, conjugateRegularComplexMeasure_coe,
    complexIntegral_conjugateComplexMeasure, complexIntegralDual_apply]
  have hstar : BoundedMeasurableFunction.ofContinuousMap (star f) =
      star (BoundedMeasurableFunction.ofContinuousMap f) :=
    map_star (BoundedMeasurableFunction.continuousMapStarAlgHom (X := X)) f
  rw [hstar]

end MathlibExt.MeasureTheory.VectorMeasure
