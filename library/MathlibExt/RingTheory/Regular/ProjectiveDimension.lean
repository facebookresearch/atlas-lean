/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.RegularSequence
import MathlibExt.Algebra.Homology.QuotSMulTopComplex

/-!
# Projective dimension modulo a nonzerodivisor

Let `x` be an element of the maximal ideal of a Noetherian local ring `R` and `M` a finitely
generated `R`-module, in any universe in which `R` is small. If `x` is a nonzerodivisor on `R` and
on `M`, then `M / x M` has the same projective dimension over `R / (x)` as `M` has over `R`
(`ModuleCat.projectiveDimension_quotSMulTop_eq_of_isSMulRegular`). If `x` is a nonzerodivisor on
`M`, then over `R` itself the projective dimension of `M / x M` is one more than that of `M`, by
Mathlib's `ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular`.

Source: W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, 2nd ed., Cambridge University Press, 1998,
for this classical result; formalized here.
-/

public section

open CategoryTheory IsLocalRing

universe v u

namespace ModuleCat

variable {R : Type u} [CommRing R]

-- The sequence `0 → ker f → F → M → 0` stays exact modulo a nonzerodivisor on `M`.
private lemma shortExact_shortComplexKer_map_moduleFunctor {F M : Type v} [AddCommGroup F]
    [Module R F] [AddCommGroup M] [Module R M] {f : F →ₗ[R] M} (hf : Function.Surjective f)
    {x : R} (hM : IsSMulRegular M x) :
    (f.shortComplexKer.map (QuotSMulTop.moduleFunctor x)).ShortExact := by
  have he : Function.Exact (LinearMap.ker f).subtype f := f.exact_subtype_ker_map
  refine shortComplex_shortExact _ (QuotSMulTop.map_exact x he hf) ?_
    (QuotSMulTop.map_surjective x hf)
  have h := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
    ((LinearMap.exact_zero_iff_injective PUnit.{1} _).2 (LinearMap.ker f).injective_subtype) he hM
  rw [map_zero] at h
  exact (LinearMap.exact_zero_iff_injective _ _).1 h

variable [IsLocalRing R]

private lemma isLocalRing_quotient_span_singleton {x : R} (hx : x ∈ maximalIdeal R) :
    IsLocalRing (R ⧸ Ideal.span {x}) := by
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.2
    (by rwa [Ne, Ideal.span_singleton_eq_top, ← mem_nonunits_iff, ← mem_maximalIdeal])
  exact .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

variable [IsNoetherianRing R] [Small.{v} R]

private theorem hasProjectiveDimensionLE_quotSMulTop_iff {x : R} (hx : x ∈ maximalIdeal R)
    (hR : IsSMulRegular R x) (M : ModuleCat.{v} R) [Module.Finite R M] (hM : IsSMulRegular M x)
    (n : ℕ) : HasProjectiveDimensionLE (of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) n ↔
      HasProjectiveDimensionLE M n := by
  have := isLocalRing_quotient_span_singleton hx
  have : Small.{v} (R ⧸ Ideal.span {x}) := small_of_surjective Ideal.Quotient.mk_surjective
  induction n generalizing M with
  | zero =>
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
    have := Module.finitePresentation_of_finite R M
    have h := Module.free_quotSMulTop_iff_free R M (by rwa [ringJacobson_eq_maximalIdeal]) hM
    rw [← projective_iff_hasProjectiveDimensionLE_zero,
      ← projective_iff_hasProjectiveDimensionLE_zero]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have : Module.Projective (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
        (IsProjective.iff_projective _).2 ‹_›
      have := h.1 Module.free_of_flat_of_isLocalRing
      infer_instance
    · have : Module.Free R M := Module.free_of_flat_of_isLocalRing
      infer_instance
  | succ n ih =>
    obtain ⟨F, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R M
    have hF : IsSMulRegular F x :=
      ((TensorProduct.rid R F).isSMulRegular_congr x).1 (hR.lTensor F)
    exact ((shortExact_shortComplexKer_map_moduleFunctor hf hM).hasProjectiveDimensionLT_X₃_iff n
      (inferInstanceAs (Projective (of (R ⧸ Ideal.span {x}) (QuotSMulTop x F))))).trans
        ((ih (of R (LinearMap.ker f)) (hF.submodule _ x)).trans
          ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff n
            inferInstance).symm)

/-- **Projective dimension modulo a nonzerodivisor.** Let $R$ be a Noetherian local ring, $x$ an
element of its maximal ideal and $M$ a finitely generated $R$-module, in any universe in which $R$
is small. If $x$ is a nonzerodivisor on $R$ and on $M$, then the projective dimension of $M/xM$ over
$R/(x)$ equals the projective dimension of $M$ over $R$. Both are $-\infty$ if $M = 0$.

Source: W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, 2nd ed., Cambridge University Press, 1998,
for this classical result; formalized here. -/
theorem projectiveDimension_quotSMulTop_eq_of_isSMulRegular {x : R} (hx : x ∈ maximalIdeal R)
    (hR : IsSMulRegular R x) (M : ModuleCat.{v} R) [Module.Finite R M] (hM : IsSMulRegular M x) :
    projectiveDimension (of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) = projectiveDimension M := by
  refine eq_of_forall_ge_iff fun N ↦ ?_
  induction N with
  | bot =>
    simp only [le_bot_iff, projectiveDimension_eq_bot_iff, isZero_iff_subsingleton]
    refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
    contrapose! h
    exact nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  | coe N =>
    induction N with
    | top => simp
    | coe n =>
      simpa [projectiveDimension_le_iff] using hasProjectiveDimensionLE_quotSMulTop_iff hx hR M hM n

end ModuleCat
