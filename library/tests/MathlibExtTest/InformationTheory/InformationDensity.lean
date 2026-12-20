/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.InformationDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Tests for the information density

The examples check, for `InformationTheory.informationDensity`:
* the zero measure has information density $0$ almost everywhere;
* for a product $P = \nu_1 \nu_2$ of two probability measures, the information density of $P$
  with respect to $P$ is $0$ almost everywhere;
* if $P$ and $P_X P_Y$ are mutually singular, the information density of $P$ with respect to
  $P + P_X P_Y$ is $+\infty$ $P$-almost everywhere;
* with $\mu = P_X P_Y$, `InformationTheory.informationDensity_ae_eq_llr` gives Mathlib's
  log-likelihood ratio divided by $\ln b$, $P$-almost everywhere;
* the four cases of the definition at a single point.
-/

open MeasureTheory _root_.InformationTheory

namespace MathlibExtTest.InformationTheory.InformationDensity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The zero measure has information density $0$ at $\mu$-almost every point. -/
example (b : ℝ) (μ : Measure (X × Y)) : informationDensity b 0 μ =ᵐ[μ] 0 := by
  filter_upwards [Measure.rnDeriv_zero μ] with z hz
  simp [informationDensity, hz]

/-- For a product of two probability measures, the information density of the product with
respect to itself is $0$ almost everywhere. -/
example (b : ℝ) (ν₁ : Measure X) (ν₂ : Measure Y) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    informationDensity b (ν₁.prod ν₂) (ν₁.prod ν₂) =ᵐ[ν₁.prod ν₂] 0 := by
  filter_upwards [Measure.rnDeriv_self (ν₁.prod ν₂)] with z hz
  simp [informationDensity, hz]

/-- If $P$ and the product $P_X P_Y$ of its marginals are mutually singular, the information
density of $P$ with respect to $P + P_X P_Y$ is $+\infty$ $P$-almost everywhere. -/
example (b : ℝ) (P : Measure (X × Y)) [IsFiniteMeasure P] (h : P ⟂ₘ P.fst.prod P.snd) :
    ∀ᵐ z ∂P, informationDensity b P (P + P.fst.prod P.snd) z = ⊤ := by
  have hac : P ≪ P + P.fst.prod P.snd := Measure.AbsolutelyContinuous.rfl.add_right _
  filter_upwards [Measure.rnDeriv_pos hac,
    hac.ae_le (Measure.rnDeriv_lt_top P (P + P.fst.prod P.snd)),
    Measure.rnDeriv_eq_zero_of_mutuallySingular h.symm hac] with z hpos hlt hzero
  have hfr : 0 < (P.rnDeriv (P + P.fst.prod P.snd) z).toReal :=
    ENNReal.toReal_pos hpos.ne' hlt.ne
  simp [informationDensity, hfr, hzero]

/-- With $\mu = P_X P_Y$ and $P \ll P_X P_Y$, the information density is Mathlib's log-likelihood
ratio of $P$ with respect to $P_X P_Y$ divided by $\ln b$, $P$-almost everywhere. -/
example (b : ℝ) (P : Measure (X × Y)) [IsProbabilityMeasure P] (h : P ≪ P.fst.prod P.snd) :
    informationDensity b P (P.fst.prod P.snd) =ᵐ[P]
      fun z => ((llr P (P.fst.prod P.snd) z / Real.log b : ℝ) : EReal) :=
  informationDensity_ae_eq_llr b Measure.AbsolutelyContinuous.rfl h

/-- At a point where both densities are positive, the information density is the logarithm to
base $b$ of their ratio. -/
example (b : ℝ) (P μ : Measure (X × Y)) (z : X × Y) (hf : 0 < (P.rnDeriv μ z).toReal)
    (hg : 0 < ((P.fst.prod P.snd).rnDeriv μ z).toReal) :
    informationDensity b P μ z = ((Real.logb b
      ((P.rnDeriv μ z).toReal / ((P.fst.prod P.snd).rnDeriv μ z).toReal) : ℝ) : EReal) := by
  simp only [informationDensity, hf, hg, ↓reduceIte]

/-- At a point where only the density of $P$ is positive, the information density is $+\infty$. -/
example (b : ℝ) (P μ : Measure (X × Y)) (z : X × Y) (hf : 0 < (P.rnDeriv μ z).toReal)
    (hg : ((P.fst.prod P.snd).rnDeriv μ z).toReal = 0) : informationDensity b P μ z = ⊤ := by
  simp [informationDensity, hf, hg]

/-- At a point where only the density of $P_X P_Y$ is positive, the information density is
$-\infty$. -/
example (b : ℝ) (P μ : Measure (X × Y)) (z : X × Y) (hf : (P.rnDeriv μ z).toReal = 0)
    (hg : 0 < ((P.fst.prod P.snd).rnDeriv μ z).toReal) : informationDensity b P μ z = ⊥ := by
  simp [informationDensity, hf, hg]

/-- At a point where both densities vanish, the information density is $0$. -/
example (b : ℝ) (P μ : Measure (X × Y)) (z : X × Y) (hf : (P.rnDeriv μ z).toReal = 0)
    (hg : ((P.fst.prod P.snd).rnDeriv μ z).toReal = 0) : informationDensity b P μ z = 0 := by
  simp [informationDensity, hf, hg]

end MathlibExtTest.InformationTheory.InformationDensity
