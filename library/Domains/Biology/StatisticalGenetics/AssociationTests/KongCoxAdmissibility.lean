/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.KongCoxAlleleSharing
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# Admissible parameter range and log-likelihood concavity in the Kong–Cox linear model

For a finite set `V` of inheritance vectors, real weights `P₀ : V → ℝ` (normalized to
`∑_v P₀(v) = 1` in the probability-distribution special case), and allele-sharing score `S : V → ℝ`
with weighted mean `μ` and positive weighted variance `σ² > 0`, Kong and Cox's linear model
`P_δ(v) = P₀(v) (1 + δ γ Z(v))` (where `Z = (S - μ) / σ`) is nonnegative on `V` whenever `P₀ ≥ 0`,
`γ > 0`, and `δ ≥ 0` satisfy `δ γ (μ - a) ≤ σ` for a lower bound `a` of `S` on
`{v | 0 < P₀(v)}`,
and strictly negative at any `v₀` with `P₀(v₀) > 0` once `δ γ (μ - S(v₀)) > σ`.
Across finitely many independent pedigrees, the log-likelihood ratio
`δ ↦ ∑ᵢ log (1 + δ γᵢ Z̄ᵢ)` is concave on `{δ | ∀ i, 0 < 1 + δ γᵢ Z̄ᵢ}` and strictly concave when
some `γᵢ Z̄ᵢ ≠ 0`.

## References

* A. Kong and N. J. Cox, *Allele-sharing models: LOD scores and accurate linkage tests*,
  American Journal of Human Genetics **61** (5), 1997, pp. 1179–1188, model (1) and Appendix A.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.KongCoxAlleleSharing

open WantedExt.Biology.StatisticalGenetics.KongCoxAlleleSharingWanted
  (linearModel normalizedScore nullMean nullVariance)

variable {V : Type*} [Fintype V]

/-- **Admissible range of `δ`** (Kong and Cox 1997, bound on `δ`). Let `V` be a finite set, let
`P₀ : V → ℝ` satisfy `0 ≤ P₀ v` for all `v` (unit total mass is not assumed), and let `S : V → ℝ`
have positive weighted variance `0 < nullVariance P₀ S` with weighted mean `μ = nullMean P₀ S`
(summed against `P₀` without renormalization), `σ = Real.sqrt (nullVariance P₀ S)`, and
`Z = (S - μ) / σ`. Let `a : ℝ` satisfy `a ≤ S v` whenever `0 < P₀ v`, and let `γ > 0` and `δ ≥ 0`
satisfy `δ * γ * (μ - a) ≤ σ`. Then `0 ≤ linearModel P₀ S γ δ v` for every `v : V`.

Source: Kong and Cox (1997), the bound `δ ≤ σ / (γ (μ - a))`. -/
public theorem linearModel_nonneg (P₀ S : V → ℝ) (hP₀ : ∀ v, 0 ≤ P₀ v)
    (hvar : 0 < nullVariance P₀ S) (a γ δ : ℝ)
    (ha : ∀ v, 0 < P₀ v → a ≤ S v) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hb : δ * γ * (nullMean P₀ S - a) ≤ Real.sqrt (nullVariance P₀ S)) (v : V) :
    0 ≤ linearModel P₀ S γ δ v := by
  by_cases hv : P₀ v = 0
  · simp [linearModel, hv]
  have hPv : 0 < P₀ v := lt_of_le_of_ne (hP₀ v) (Ne.symm hv)
  have hs : 0 < Real.sqrt (nullVariance P₀ S) := Real.sqrt_pos.mpr hvar
  have hdg : 0 ≤ δ * γ := mul_nonneg hδ hγ.le
  have hvbound := mul_nonneg hdg (sub_nonneg.mpr (ha v hPv))
  have ht : -1 ≤ δ * γ * (S v - nullMean P₀ S) / Real.sqrt (nullVariance P₀ S) :=
    (le_div_iff₀ hs).mpr (by nlinarith)
  rw [linearModel, normalizedScore, ← mul_div_assoc]
  exact mul_nonneg (hP₀ v) (by linarith)

/-- **The bound on `δ` is sharp** (Kong and Cox 1997). Let `V` be a finite set, let `P₀ : V → ℝ`
be an arbitrary real weight function, let `S : V → ℝ` have positive weighted variance
`0 < nullVariance P₀ S` (with `μ = nullMean P₀ S` and `σ² = nullVariance P₀ S` computed as
unrenormalized weighted sums against `P₀`, and `Z = (S - μ) / σ`), and let `v₀ : V` satisfy
`0 < P₀ v₀`. For arbitrary real `γ, δ` with
`Real.sqrt (nullVariance P₀ S) < δ * γ * (nullMean P₀ S - S v₀)` (neither `γ > 0` nor `S v₀ < μ`
is required separately), we have `linearModel P₀ S γ δ v₀ < 0`, so the linear model is not a
probability distribution.

Source: Kong and Cox (1997), the bound `δ ≤ σ / (γ (μ - a))`. -/
public theorem linearModel_neg_of_gt (P₀ S : V → ℝ)
    (hvar : 0 < nullVariance P₀ S) (v₀ : V) (hv₀ : 0 < P₀ v₀)
    (γ δ : ℝ)
    (hb : Real.sqrt (nullVariance P₀ S) < δ * γ * (nullMean P₀ S - S v₀)) :
    linearModel P₀ S γ δ v₀ < 0 := by
  have hs : 0 < Real.sqrt (nullVariance P₀ S) := Real.sqrt_pos.mpr hvar
  have ht : δ * γ * (S v₀ - nullMean P₀ S) / Real.sqrt (nullVariance P₀ S) < -1 :=
    (div_lt_iff₀ hs).mpr (by nlinarith)
  rw [linearModel, normalizedScore, ← mul_div_assoc]
  exact mul_neg_of_pos_of_neg hv₀ (by linarith)

/-- **Concavity of the pedigree-summed log-likelihood ratio** (Kong and Cox 1997). Let `ι` be a
finite index type with pedigree weights `γ : ι → ℝ` and null posterior mean scores `Zbar : ι → ℝ`,
and let `D = {δ : ℝ | ∀ i, 0 < 1 + δ * (γ i * Zbar i)}`. Then
`fun δ => ∑ i, Real.log (1 + δ * (γ i * Zbar i))` is `ConcaveOn ℝ D`, and if `∃ i, γ i * Zbar i ≠ 0`
then it is `StrictConcaveOn ℝ D`.

Source: Kong and Cox (1997). -/
public theorem concaveOn_sum_log {ι : Type*} [Fintype ι] (γ Zbar : ι → ℝ) :
    ConcaveOn ℝ {δ : ℝ | ∀ i, 0 < 1 + δ * (γ i * Zbar i)}
        (fun δ => ∑ i, Real.log (1 + δ * (γ i * Zbar i))) ∧
      ((∃ i, γ i * Zbar i ≠ 0) →
        StrictConcaveOn ℝ {δ : ℝ | ∀ i, 0 < 1 + δ * (γ i * Zbar i)}
          (fun δ => ∑ i, Real.log (1 + δ * (γ i * Zbar i)))) := by
  let D : Set ℝ := {δ | ∀ i, 0 < 1 + δ * (γ i * Zbar i)}
  have haff (x y a b c : ℝ) (hab : a + b = 1) :
      1 + (a * x + b * y) * c = a * (1 + x * c) + b * (1 + y * c) := by
    nlinarith
  have hconv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab i
    change 0 < 1 + (a * x + b * y) * (γ i * Zbar i)
    rw [haff x y a b _ hab]
    by_cases hzero : a = 0
    · have hb1 : b = 1 := by linarith
      simpa only [hzero, hb1, zero_mul, one_mul, zero_add] using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm hzero)) (hx i))
        (mul_nonneg hb (hy i).le)
  have hjensen (x y : ℝ) (hx : x ∈ D) (hy : y ∈ D) (a b : ℝ)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : ι) :
      a * Real.log (1 + x * (γ i * Zbar i)) +
          b * Real.log (1 + y * (γ i * Zbar i)) ≤
        Real.log (1 + (a * x + b * y) * (γ i * Zbar i)) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (hx i) (hy i) ha hb hab
    simpa only [smul_eq_mul, ← haff x y a b _ hab] using h
  constructor
  · refine ⟨hconv, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hjensen x y hx hy a b ha hb hab i)
  · rintro ⟨i, hi⟩
    refine ⟨hconv, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hneq : 1 + x * (γ i * Zbar i) ≠ 1 + y * (γ i * Zbar i) := by
      intro heq
      exact hxy (mul_right_cancel₀ hi (add_left_cancel heq))
    have hstrict := strictConcaveOn_log_Ioi.2 (hx i) (hy i) hneq ha hb hab
    have hstrict' : a * Real.log (1 + x * (γ i * Zbar i)) +
          b * Real.log (1 + y * (γ i * Zbar i)) <
        Real.log (1 + (a * x + b * y) * (γ i * Zbar i)) := by
      simpa only [smul_eq_mul, ← haff x y a b _ hab] using hstrict
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun j _ => hjensen x y hx hy a b ha.le hb.le hab j)
      ⟨i, Finset.mem_univ i, hstrict'⟩

end Domains.Biology.StatisticalGenetics.KongCoxAlleleSharing
