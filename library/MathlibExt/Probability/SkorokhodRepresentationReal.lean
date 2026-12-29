/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellySelection
public import MathlibExt.Probability.Quantile
import Mathlib.Probability.CDF
import Mathlib.Topology.Order.Monotone
import MathlibExt.Probability.CdfContinuityPoints

/-!
# Skorokhod representation on the real line

If distribution functions $F_n$ converge to a distribution function $F_\infty$ at every point at
which $F_\infty$ is continuous, then there are random variables $Y_n$ and $Y_\infty$ on one
probability space, with distribution functions $F_n$ and $F_\infty$, such that $Y_n \to Y_\infty$
almost surely (`ProbabilityTheory.skorokhod_representation_real`).

The random variables are the quantile functions of the laws of the $F_n$ (`cdfQuantile`) on
$[0, 1]$ with Lebesgue measure. Each has distribution function $F_n$ by inverse transform sampling
(`map_cdfQuantile_restrict_Icc`). At a level $u \in (0, 1)$ at which the quantile function of the
limit law is continuous, comparing $F_n$ with $F_\infty$ at continuity points of $F_\infty$ just
below and just above that quantile, which exist as these points are dense
(`MathlibExt.Probability.CdfContinuityPoints.dense_cdf_continuityPoints`), shows that the
quantile functions converge there. The quantile function is monotone on $(0, 1)$, so it is
continuous at all but countably many levels, and the convergence holds almost everywhere.

## Main results

* `skorokhod_representation_real`: the Skorokhod representation on the real line.

## Supporting lemmas

* `tendsto_cdfQuantile_of_tendsto_cdf`: if the distribution functions (`cdf`) of measures
  $\nu_n$ converge to that of a probability measure $\nu$ at every continuity point of the latter,
  the quantile functions converge at every level in $(0, 1)$ at which the quantile function of
  $\nu$ is continuous.
* `ae_tendsto_cdfQuantile_of_tendsto_cdf`: under the same hypothesis, the quantile functions
  converge almost everywhere on $[0, 1]$.
* `measureReal_cdfQuantile_le`: under Lebesgue measure on $[0, 1]$, the quantile function of the
  law of a distribution function $F$ has distribution function $F$.

## Implementation notes

The general theorem `MathlibExt.Probability.SkorokhodRepresentationWanted.skorokhod_representation`
assumes weak convergence of the laws. On $\mathbb{R}$ it follows from the convergence of the
distribution functions at the continuity points of the limit, but as of main `37b5509` neither
Mathlib nor this library proves that implication, and its usual proof is the construction made
here.

The proofs of `tendsto_cdfQuantile_of_tendsto_cdf` and `ae_tendsto_cdfQuantile_of_tendsto_cdf`
adapt the private lemmas `tendsto_cdfQuantile_of_continuousAt` and `ae_tendsto_cdfQuantile` of
`MathlibExt/Probability/SkorokhodRepresentation.lean`. Those prove the same quantile step inside the
general theorem's proof, but they are private, in a file synced from earlier work, so they cannot be
used from here. The lower and upper halves of the pointwise step, and the exceptional set of the
almost-everywhere step, follow them. The change is the hypothesis: convergence at the continuity
points of the limit distribution function, as in the source, instead of at the points that the
limit law does not charge. So the comparison points come from the dense set of continuity points
(`MathlibExt.Probability.CdfContinuityPoints.dense_cdf_continuityPoints`) instead of the dense set
of points without an atom. The adapted lemmas also drop the assumption, unused by the step, that
the measures $\nu_n$ are probability measures.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019);
  numbering of the author's PDF of 11 January 2019 (the version read): Section 3.2 (p. 116) and
  Theorem 3.2.8 (pp. 118–119).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

-- If the distribution functions `cdf (ν n)` of measures `ν n` converge to `cdf ν₀`, for a
-- probability measure `ν₀`, at every continuity point of `cdf ν₀`, the quantile functions converge
-- at every level `u ∈ (0, 1)` at which the quantile function of `ν₀` is continuous: compare the
-- distribution functions at continuity points just below and just above the quantile of `ν₀`
-- (steps (a) and (b) of the proof of Durrett's Theorem 3.2.8, p. 119).
theorem tendsto_cdfQuantile_of_tendsto_cdf (ν : ℕ → Measure ℝ) (ν₀ : Measure ℝ)
    [IsProbabilityMeasure ν₀]
    (hconv : ∀ t, ContinuousAt (cdf ν₀) t → Tendsto (fun n => cdf (ν n) t) atTop (𝓝 (cdf ν₀ t)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hcont : ContinuousAt (cdfQuantile ν₀) u) :
    Tendsto (fun n => cdfQuantile (ν n) u) atTop (𝓝 (cdfQuantile ν₀ u)) := by
  have hdense := MathlibExt.Probability.CdfContinuityPoints.dense_cdf_continuityPoints ν₀
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨t, ht, hat, htQ⟩ := hdense.exists_between ha
    have hFt : cdf ν₀ t < u := not_le.1 fun h => not_le.2 htQ ((cdfQuantile_le_iff ν₀ hu).2 h)
    filter_upwards [(hconv t ht).eventually_lt_const hFt] with n hn
    exact hat.trans (not_le.1 fun h => not_le.2 hn ((cdfQuantile_le_iff (ν n) hu).1 h))
  · intro b hb
    obtain ⟨v, huv, hvb, hv1⟩ :=
      ((hcont.eventually_lt continuousAt_const hb).and (Iio_mem_nhds hu.2)).exists_gt
    obtain ⟨t, ht, hvt, htb⟩ := hdense.exists_between hvb
    have huF : u < cdf ν₀ t :=
      huv.trans_le ((cdfQuantile_le_iff ν₀ ⟨hu.1.trans huv, hv1⟩).1 hvt.le)
    filter_upwards [(hconv t ht).eventually_const_lt huF] with n hn
    exact ((cdfQuantile_le_iff (ν n) hu).2 hn.le).trans_lt htb

-- Under the hypothesis of `tendsto_cdfQuantile_of_tendsto_cdf`, the quantile functions converge
-- almost everywhere on `[0, 1]`: the quantile function of `ν₀` is monotone on `(0, 1)`, so it is
-- continuous at all but countably many levels there (the proof of Durrett's Theorem 3.2.8,
-- pp. 118–119).
theorem ae_tendsto_cdfQuantile_of_tendsto_cdf (ν : ℕ → Measure ℝ) (ν₀ : Measure ℝ)
    [IsProbabilityMeasure ν₀]
    (hconv : ∀ t, ContinuousAt (cdf ν₀) t → Tendsto (fun n => cdf (ν n) t) atTop (𝓝 (cdf ν₀ t))) :
    ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun n => cdfQuantile (ν n) u) atTop (𝓝 (cdfQuantile ν₀ u)) := by
  have hcount : ({u ∈ Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt (cdfQuantile ν₀) (Ioo 0 1) u} ∪
      {0, 1} : Set ℝ).Countable :=
    (cdfQuantile_monoOn ν₀).countable_not_continuousWithinAt.union
      ((countable_singleton 1).insert 0)
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hcount.measure_zero volume)),
    ae_restrict_mem measurableSet_Icc] with u hgood hu01
  simp only [mem_union, mem_sep_iff, mem_insert_iff, mem_singleton_iff, not_or, not_and,
    not_not] at hgood
  obtain ⟨hcw, hu0, hu1⟩ := hgood
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu01.1 (Ne.symm hu0), lt_of_le_of_ne hu01.2 hu1⟩
  exact tendsto_cdfQuantile_of_tendsto_cdf ν ν₀ hconv hu
    ((hcw hu).continuousAt (Ioo_mem_nhds hu.1 hu.2))

-- Under Lebesgue measure on `[0, 1]`, the quantile function of the law of a distribution
-- function `F` has distribution function `F` (inverse transform sampling,
-- `map_cdfQuantile_restrict_Icc`).
theorem measureReal_cdfQuantile_le {F : StieltjesFunction ℝ} (hF : IsDistributionFunction F)
    (y : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)).real {u | cdfQuantile F.measure u ≤ y} = F y := by
  have := F.isProbabilityMeasure hF.tendsto_atBot hF.tendsto_atTop
  have hset : {u : ℝ | cdfQuantile F.measure u ≤ y} = cdfQuantile F.measure ⁻¹' Iic y := rfl
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_cdfQuantile _) measurableSet_Iic,
    map_cdfQuantile_restrict_Icc, F.measure_Iic hF.tendsto_atBot, sub_zero,
    ENNReal.toReal_ofReal (hF.nonneg y)]

/-- **Skorokhod representation on the real line.** Let $F_n$, $n \in \mathbb{N}$, and $F_\infty$
be distribution functions on $\mathbb{R}$, that is, nondecreasing right-continuous functions with
limit $0$ at $-\infty$ and $1$ at $+\infty$, such that $F_n(y) \to F_\infty(y)$ at every point $y$
at which $F_\infty$ is continuous. Then there are a probability space $(\Omega, P)$ and random
variables $Y_n$, $n \in \mathbb{N}$, and $Y_\infty$ on it such that $P(Y_n \le y) = F_n(y)$ and
$P(Y_\infty \le y) = F_\infty(y)$ for every $y \in \mathbb{R}$, and $Y_n \to Y_\infty$ almost
surely.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019);
numbering of the author's PDF of 11 January 2019 (the version read): Section 3.2, Theorem 3.2.8
(p. 118). -/
theorem skorokhod_representation_real (F : ℕ → StieltjesFunction ℝ) (G : StieltjesFunction ℝ)
    (hF : ∀ n, IsDistributionFunction (F n)) (hG : IsDistributionFunction G)
    (hconv : ∀ y, ContinuousAt G y → Tendsto (fun n => F n y) atTop (𝓝 (G y))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (Y : ℕ → Ω → ℝ) (Yinf : Ω → ℝ), (∀ n, Measurable (Y n)) ∧ Measurable Yinf ∧
        (∀ n y, P.real {ω | Y n ω ≤ y} = F n y) ∧ (∀ y, P.real {ω | Yinf ω ≤ y} = G y) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Yinf ω)) := by
  have : IsProbabilityMeasure G.measure :=
    G.isProbabilityMeasure hG.tendsto_atBot hG.tendsto_atTop
  have hcdf : ∀ n, cdf (F n).measure = F n := fun n =>
    cdf_measure_stieltjesFunction (F n) (hF n).tendsto_atBot (hF n).tendsto_atTop
  have hcdfG : cdf G.measure = G :=
    cdf_measure_stieltjesFunction G hG.tendsto_atBot hG.tendsto_atTop
  have hae := ae_tendsto_cdfQuantile_of_tendsto_cdf (fun n => (F n).measure) G.measure
    (by simpa only [hcdf, hcdfG] using hconv)
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact ⟨ℝ, inferInstance, volume.restrict (Icc (0 : ℝ) 1), inferInstance,
    fun n => cdfQuantile (F n).measure, cdfQuantile G.measure,
    fun n => measurable_cdfQuantile _, measurable_cdfQuantile _,
    fun n y => measureReal_cdfQuantile_le (hF n) y, fun y => measureReal_cdfQuantile_le hG y, hae⟩

end ProbabilityTheory
