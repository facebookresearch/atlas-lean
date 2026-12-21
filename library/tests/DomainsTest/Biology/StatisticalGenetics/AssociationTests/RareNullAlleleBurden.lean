/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.RareNullAlleleBurden
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Tests for the liability variance explained by a rare null-allele burden

With a residual of positive variance the burden explains less than the whole liability variance,
and a carrier of a null allele with a positive effect is more often a case than a non-carrier.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open Domains.Biology.StatisticalGenetics.RareNullAlleleBurden

namespace DomainsTest.Biology.StatisticalGenetics.RareNullAlleleBurden

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (f : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1) (G₀ : PMF (Bool × Bool))
  (hq : (gamete G₀ true).toReal = α * f) {geno : Ω → Bool × Bool} (hgeno_meas : Measurable geno)
  (hgeno : HasLaw geno (offspring G₀).toMeasure P) (β : ℝ) {ε : Ω → ℝ} (hε_meas : Measurable ε)

-- A residual of positive variance leaves part of the liability variance unexplained.
example (v : NNReal) (hv : 0 < v) (hε : HasLaw ε (gaussianReal 0 v) P) (hind : IndepFun geno ε P) :
    Var[fun ω ↦ β * (((geno ω).1.toNat + (geno ω).2.toNat : ℕ) : ℝ); P] /
        Var[fun ω ↦ β * (((geno ω).1.toNat + (geno ω).2.toNat : ℕ) : ℝ) + ε ω; P] < 1 := by
  obtain ⟨-, -, hV, -, -⟩ :=
    varianceExplained_rareNullBurden f α G₀ hq hgeno_meas hgeno β v hε_meas hε hind
  rw [hV]
  have hq0 : 0 ≤ (α : ℝ) * f := mul_nonneg α.2.1.le f.2.1.le
  have hq1 : (α : ℝ) * f ≤ 1 := by nlinarith [α.2.1, α.2.2, f.2.1, f.2.2]
  have hA : 0 ≤ 2 * ((α : ℝ) * f) * (1 - (α : ℝ) * f) * β ^ 2 := by
    have : 0 ≤ 1 - (α : ℝ) * f := by linarith
    positivity
  rw [div_lt_one (by positivity)]
  linarith [(NNReal.coe_pos.mpr hv)]

-- With a positive effect, a heterozygous carrier is a case more often than a non-carrier.
example (hε : HasLaw ε (gaussianReal 0 1) P) (hind : IndepFun geno ε P) (hβ : 0 < β) (T : ℝ) :
    ∫ ω, caseInd (fun ω ↦ β * (((geno ω).1.toNat + (geno ω).2.toNat : ℕ) : ℝ) + ε ω) T ω
        ∂P[|(fun ω ↦ (geno ω).1.toNat + (geno ω).2.toNat) ⁻¹' {0}] <
      ∫ ω, caseInd (fun ω ↦ β * (((geno ω).1.toNat + (geno ω).2.toNat : ℕ) : ℝ) + ε ω) T ω
        ∂P[|(fun ω ↦ (geno ω).1.toNat + (geno ω).2.toNat) ⁻¹' {1}] := by
  obtain ⟨-, -, -, -, h⟩ :=
    varianceExplained_rareNullBurden f α G₀ hq hgeno_meas hgeno β 1 hε_meas hε hind
  obtain ⟨h1, h0, -, -⟩ := h rfl T
  rw [h1, h0]
  have := strictMono_cdf_gaussianReal 0 one_ne_zero (show T - β < T by linarith)
  linarith

end DomainsTest.Biology.StatisticalGenetics.RareNullAlleleBurden
