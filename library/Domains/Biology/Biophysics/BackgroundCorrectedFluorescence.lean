/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Background-corrected integrated fluorescence

* `integratedEstimate`: for disjoint nonempty object and background regions `R` and `B` of `n` and
  `m` pixels, the background-corrected integrated estimate of the object: the sum of the readings
  over `R` minus `n / m` times the sum of the readings over `B`.
* `integratedEstimate_eq`: the estimate is that formula.
* `integratedEstimate_add_const`: adding the same constant to every reading leaves the estimate
  unchanged.
* `exists_integratedEstimate_neg`: for all such regions, some readings have a negative estimate.
* `integral_integratedEstimate_sub_sum`: for integrable readings `X k` with integrals `s k + b k`,
  the integral of the estimate minus the object signal `∑ i ∈ R, s i` is `n` times the difference of
  the mean backgrounds of `R` and `B`, minus `n / m` times the signal `∑ j ∈ B, s j`.
-/

public section

namespace Domains.Biology.Biophysics.BackgroundCorrectedFluorescence

open Finset MeasureTheory

variable {ι : Type*}

/-- **Background-corrected integrated fluorescence.** Let $R$ and $B$ be disjoint sets of pixels
of an image, the object region and the background region, with $n \ge 1$ and $m \ge 1$ pixels,
chosen independently of the readings, and let $I_k$ be the raw intensity read at pixel $k$, all in
the same linear detector units. The background-corrected integrated estimate of the object is

$$\widehat F = \sum_{i \in R} I_i - \frac{n}{m} \sum_{j \in B} I_j,$$

which subtracts $n$ copies of the mean background reading, one for each object pixel. The estimate
is not clipped at zero. The two regions are given as one pair $(R, B)$ of finite sets of pixels,
together with the facts that they are disjoint and that each has at least one pixel. This
encoding of the two regions as one pair is introduced here.

Source: as defined on the repository page [Background-corrected integrated
fluorescence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/biophysics/biological-engineering/background-corrected-integrated-bead-fluorescence.md),
which credits [J. C. Waters, *Accuracy and precision in quantitative fluorescence microscopy*
(“Background fluorescence reduces dynamic range and decreases SNR,” equation for object
fluorescence)][waters2009accuracy] (not read; unverified). -/
noncomputable def integratedEstimate
    (P : {p : Finset ι × Finset ι // Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty})
    (I : ι → ℝ) : ℝ :=
  ∑ i ∈ P.1.1, I i - (#P.1.1 / #P.1.2 : ℝ) * ∑ j ∈ P.1.2, I j

variable (P : {p : Finset ι × Finset ι // Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty})

theorem integratedEstimate_eq (I : ι → ℝ) :
    integratedEstimate P I =
      ∑ i ∈ P.1.1, I i - (#P.1.1 / #P.1.2 : ℝ) * ∑ j ∈ P.1.2, I j := by
  unfold integratedEstimate
  rfl

/-- **Adding a constant to every reading leaves the estimate unchanged.** Let $R$ and $B$ be
disjoint object and background regions of an image with $n \ge 1$ and $m \ge 1$ pixels, let $I_k$
be the reading at pixel $k$, and let $c$ be a real number. The readings $I_k + c$ have the same
background-corrected integrated estimate $\sum_{i \in R} I_i - \frac{n}{m} \sum_{j \in B} I_j$ as
the readings $I_k$.

Source: as stated on the repository page [Background-corrected integrated
fluorescence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/biophysics/biological-engineering/background-corrected-integrated-bead-fluorescence.md). -/
theorem integratedEstimate_add_const (I : ι → ℝ) (c : ℝ) :
    integratedEstimate P (fun k => I k + c) = integratedEstimate P I := by
  have hm : (#P.1.2 : ℝ) ≠ 0 := by exact_mod_cast P.2.2.2.card_pos.ne'
  simp only [integratedEstimate_eq, sum_add_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- **The estimate can be negative.** Let $R$ and $B$ be disjoint object and background regions of
an image with $n \ge 1$ and $m \ge 1$ pixels. Some readings $I_k$ have a negative
background-corrected integrated estimate $\sum_{i \in R} I_i - \frac{n}{m} \sum_{j \in B} I_j$.

Source: as stated on the repository page [Background-corrected integrated
fluorescence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/biophysics/biological-engineering/background-corrected-integrated-bead-fluorescence.md). -/
theorem exists_integratedEstimate_neg : ∃ I : ι → ℝ, integratedEstimate P I < 0 := by
  classical
  -- Readings `1` on the background region and `0` elsewhere have estimate `-n`.
  refine ⟨fun k => if k ∈ P.1.2 then 1 else 0, ?_⟩
  have hm : (#P.1.2 : ℝ) ≠ 0 := by exact_mod_cast P.2.2.2.card_pos.ne'
  have hn : (0 : ℝ) < #P.1.1 := by exact_mod_cast P.2.2.1.card_pos
  have hR : ∑ i ∈ P.1.1, (if i ∈ P.1.2 then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (disjoint_left.mp P.2.1 hi)
  have hB : ∑ j ∈ P.1.2, (if j ∈ P.1.2 then (1 : ℝ) else 0) = #P.1.2 := by
    rw [sum_congr rfl fun j hj => ite_eq_left hj, sum_const, nsmul_eq_mul, mul_one]
  rw [integratedEstimate_eq, hR, hB, div_mul_cancel₀ _ hm]
  linarith

/-- **Bias of the background-corrected integrated estimate.** Let $R$ and $B$ be disjoint object and
background regions of an image with $n \ge 1$ and $m \ge 1$ pixels. Let the reading at pixel $k$ be
a function $X_k$ on a measure space $(\Omega, \mu)$, integrable with
$\int X_k \, d\mu = s_k + b_k$ for real numbers $s_k$ (the signal) and $b_k$ (the background); when
$\mu$ is a probability measure these integrals are expectations. Let $F = \sum_{i \in R} s_i$ be
the signal in the object region, and let $\bar b_R = \frac{1}{n} \sum_{i \in R} b_i$ and
$\bar b_B = \frac{1}{m} \sum_{j \in B} b_j$ be the mean backgrounds of the two regions. The
background-corrected integrated estimate
$\widehat F = \sum_{i \in R} X_i - \frac{n}{m} \sum_{j \in B} X_j$ satisfies

$$\int \widehat F \, d\mu - F = n (\bar b_R - \bar b_B) - \frac{n}{m} \sum_{j \in B} s_j.$$

So when no signal enters the background region, that is $s_j = 0$ for every $j \in B$, the
difference is $n (\bar b_R - \bar b_B)$, and equal mean backgrounds then give
$\int \widehat F \, d\mu = F$. No independence of the readings, and no sign of the signal, is
assumed.

Source: as stated on the repository page [Background-corrected integrated
fluorescence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/biophysics/biological-engineering/background-corrected-integrated-bead-fluorescence.md). -/
theorem integral_integratedEstimate_sub_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (hX : ∀ k, Integrable (X k) μ) (s b : ι → ℝ)
    (hXmean : ∀ k, ∫ ω, X k ω ∂μ = s k + b k) :
    ∫ ω, integratedEstimate P (fun k => X k ω) ∂μ - ∑ i ∈ P.1.1, s i =
      #P.1.1 * ((∑ i ∈ P.1.1, b i) / #P.1.1 - (∑ j ∈ P.1.2, b j) / #P.1.2) -
        (#P.1.1 / #P.1.2 : ℝ) * ∑ j ∈ P.1.2, s j := by
  have hn : (#P.1.1 : ℝ) ≠ 0 := by exact_mod_cast P.2.2.1.card_pos.ne'
  have hm : (#P.1.2 : ℝ) ≠ 0 := by exact_mod_cast P.2.2.2.card_pos.ne'
  simp only [integratedEstimate_eq]
  rw [integral_sub (integrable_finsetSum _ fun i _ => hX i)
      ((integrable_finsetSum _ fun j _ => hX j).const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ => hX i,
    integral_finsetSum _ fun j _ => hX j]
  simp only [hXmean, sum_add_distrib]
  field_simp
  ring

end Domains.Biology.Biophysics.BackgroundCorrectedFluorescence
