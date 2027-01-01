/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Statistics.GlivenkoCantelli
public import MathlibExt.Probability.Statistics.Measurement.Scales
import Mathlib.Topology.Order.MonotoneContinuity
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.Probability.Copula.Basic

/-!
# The rank-based inverse normal transformation

Let `W : Fin n → α` be a sample in a linearly ordered set, with the competition (minimum) ranks
`MathlibExt.Probability.Statistics.Measurement.sampleRank W i = 1 + #{k | W k < W i}`, and let `c`
be a real offset. The rank-based inverse normal transformation sends `W i` to
`Φ⁻¹ ((sampleRank W i - c) / (n + 1 - 2 c))`, where `Φ⁻¹ = cdfQuantile (gaussianReal 0 1)` is the
standard normal quantile function.

## Main definitions

* `ProbabilityTheory.rankInverseNormal c W i`: the transformed value of `W i`.

## Main results

* `ProbabilityTheory.fractionalRank_mem_Ioo`: for `c < 1` and `1 ≤ r ≤ n`, the fractional rank
  `(r - c) / (n + 1 - 2 c)` lies in `(0, 1)`.
* `ProbabilityTheory.cdf_rankInverseNormal`: for `c < 1`, the standard normal distribution function
  at `rankInverseNormal c W i` is the fractional rank of `W i`.
* `ProbabilityTheory.rankInverseNormal_eq_neg_of_sampleRank_add_sampleRank_eq`: for every offset,
  two observations whose ranks add up to `n + 1` have opposite transformed values.
* `ProbabilityTheory.sum_rankInverseNormal_eq_zero`: for every offset, the transformed values of a
  sample without ties add up to `0`.
* `ProbabilityTheory.ae_tendsto_rankInverseNormal`: for an independent sequence with a common law
  whose distribution function `F` is continuous, every offset and a fixed index `i`, the transformed
  value of `W i` in the sample of the first `n + i + 1` observations tends almost surely to
  `Φ⁻¹ (F (W i))`, which is standard normal.
* `ProbabilityTheory.tendstoInDistribution_rankInverseNormal`: in the same setting, `F (W i)` is
  uniform on `(0, 1)`, the empirical distribution functions converge to `F` uniformly almost surely,
  and the transformed value of `W i` converges in distribution to a standard normal random variable.

## Implementation notes

The ranks are the competition ranks of `sampleRank`; the definition takes every sample, ties
included. The offset is any real number; the quotient is `0` when `n + 1 = 2 c`, and `Φ⁻¹` is `0`
off `(0, 1)`. Each statement assumes only the offsets it needs: `c < 1` for the fractional ranks and
for `cdf_rankInverseNormal`, none for the symmetry, the sum and the limits.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter Set
open scoped Topology
open MathlibExt.Probability.Statistics.Measurement (sampleRank sampleRank_lt_sampleRank_iff)
open MathlibExt.Probability.Statistics.GlivenkoCantelliWanted (empiricalCount glivenko_cantelli)

section Sample

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- **Rank-based inverse normal transformation.** Let $n$ be a natural number, let
$W = (W_1, \dots, W_n)$ be a sample of $n$ observations in a linearly ordered set, and let
$\operatorname{rank}(W_i) = 1 + \#\{k : W_k < W_i\}$ be the rank of $W_i$ (tied observations
share the smallest rank of their group). Let $\Phi$ be the standard normal distribution function
and $\Phi^{-1}$ its quantile function,
$\Phi^{-1}(u) = \inf \lbrace x \in \mathbb{R} : u \le \Phi(x) \rbrace$ for $u \in (0, 1)$ and
$\Phi^{-1}(u) = 0$ for $u \notin (0, 1)$. For a real offset $c$, the rank-based inverse normal
transformation of $W_i$ is

$$\mathrm{INT}(W_i) = \Phi^{-1}\left(\frac{\operatorname{rank}(W_i) - c}{n + 1 - 2c}\right),$$

where the quotient is read as $0$ when $n + 1 = 2c$.

Source: the ATLAS roadmap page *Rank-based inverse normal transformation*, which gives this formula
for samples without ties and offsets $c \in [0, 1/2]$, and cites [Z. R. McCaw, J. M. Lane, R.
Saxena, S. Redline and X. Lin, *Operating characteristics of the rank-based inverse normal
transformation for quantitative trait analysis in genome-wide association studies*, Biometrics 76
(2020)][mccaw2020operating] (not read; unverified), and the preprint version of that article, [Z. R.
McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, *Operating characteristics of the rank-based
inverse normal transformation for quantitative trait analysis in genome-wide association studies*,
preprint version (section 2.3, Equation (3))][mccaw-operating-preprint] (not read; unverified). The
extension to observations in any linearly ordered set, to samples with ties and to every real
offset, and the two conventions above, are derived here. -/
noncomputable def rankInverseNormal (c : ℝ) (W : Fin n → α) (i : Fin n) : ℝ :=
  cdfQuantile (gaussianReal 0 1) (((sampleRank W i : ℝ) - c) / ((n : ℝ) + 1 - 2 * c))

-- The defining equation of `rankInverseNormal`, for modules that cannot unfold its body.
theorem rankInverseNormal_def (c : ℝ) (W : Fin n → α) (i : Fin n) :
    rankInverseNormal c W i =
      cdfQuantile (gaussianReal 0 1) (((sampleRank W i : ℝ) - c) / ((n : ℝ) + 1 - 2 * c)) := by
  rw [rankInverseNormal]

-- Every rank is at most the sample size: `W i` itself is not below `W i`. Adapted from the rank
-- bound in the private `sampleRank_mem_range_of_injective` of
-- `MathlibExt.Probability.Statistics.Nonparametric.RankFreeness`.
private theorem sampleRank_le (W : Fin n → α) (i : Fin n) : sampleRank W i ≤ n := by
  have hss : (Finset.univ.filter fun k => W k < W i) ⊂ Finset.univ :=
    Finset.filter_ssubset.2 ⟨i, Finset.mem_univ i, lt_irrefl (W i)⟩
  have hlt := Finset.card_lt_card hss
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  unfold sampleRank
  omega

/-- **Fractional ranks lie strictly between 0 and 1.** Let $n$ and $r$ be natural numbers with
$1 \le r \le n$, and let $c < 1$ be a real number. Then

$$0 < \frac{r - c}{n + 1 - 2c} < 1.$$

In particular this holds for every offset $c \in [0, 1/2]$.

Source: the ATLAS roadmap page *Rank-based inverse normal transformation*, which states this as its
Property 1 for offsets $c \in [0, 1/2]$ and cites [Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline
and X. Lin, *Operating characteristics of the rank-based inverse normal transformation for
quantitative trait analysis in genome-wide association studies*, Biometrics 76
(2020)][mccaw2020operating] (not read; unverified); the case of every offset $c < 1$ is derived
here. -/
theorem fractionalRank_mem_Ioo {r : ℕ} {c : ℝ} (hc : c < 1) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ((r : ℝ) - c) / ((n : ℝ) + 1 - 2 * c) ∈ Ioo 0 1 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hnum : 0 < (r : ℝ) - c := by linarith
  have hden : (r : ℝ) - c < (n : ℝ) + 1 - 2 * c := by linarith
  exact ⟨div_pos hnum (hnum.trans hden), (div_lt_one (hnum.trans hden)).2 hden⟩

/-- **The standard normal distribution function inverts the transformation.** Let
$W = (W_1, \dots, W_n)$ be a sample of $n$ observations in a linearly ordered set, with ranks
$\operatorname{rank}(W_i) = 1 + \#\{k : W_k < W_i\}$, let $\Phi$ be the standard normal
distribution function and $\Phi^{-1}$ its quantile function, and let $c < 1$ be a real offset. For
every $i$, the rank-based inverse normal transformation
$\mathrm{INT}(W_i) = \Phi^{-1}((\operatorname{rank}(W_i) - c)/(n + 1 - 2c))$ satisfies

$$\Phi(\mathrm{INT}(W_i)) = \frac{\operatorname{rank}(W_i) - c}{n + 1 - 2c}.$$

Source: the ATLAS roadmap page *Rank-based inverse normal transformation*, whose Property 1 states
that all transformed values are finite for samples without ties and offsets $c \in [0, 1/2]$, and
which cites [Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, *Operating characteristics
of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide
association studies*, Biometrics 76 (2020)][mccaw2020operating] (not read; unverified); the identity
above, which makes that clause precise, and its extension to observations in any linearly ordered
set, to samples with ties and to every offset $c < 1$ are derived here. -/
theorem cdf_rankInverseNormal {c : ℝ} (hc : c < 1) (W : Fin n → α) (i : Fin n) :
    cdf (gaussianReal 0 1) (rankInverseNormal c W i) =
      ((sampleRank W i : ℝ) - c) / ((n : ℝ) + 1 - 2 * c) :=
  cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
    (fractionalRank_mem_Ioo hc (Nat.le_add_right 1 _ : 1 ≤ sampleRank W i) (sampleRank_le W i))

-- The standard normal quantiles at the fractional ranks of `r` and `s` are opposite when
-- `r + s = n + 1`; when `n + 1 = 2 c` both quotients are `0`, and so are both quantiles.
private theorem cdfQuantile_fractionalRank_eq_neg (c : ℝ) {r s : ℝ} (h : r + s = (n : ℝ) + 1) :
    cdfQuantile (gaussianReal 0 1) ((s - c) / ((n : ℝ) + 1 - 2 * c)) =
      -cdfQuantile (gaussianReal 0 1) ((r - c) / ((n : ℝ) + 1 - 2 * c)) := by
  rcases eq_or_ne ((n : ℝ) + 1 - 2 * c) 0 with hD | hD
  · simp [hD, cdfQuantile]
  · rw [← cdfQuantile_gaussianReal_one_sub]
    congr 1
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hD]
    linarith

/-- **Opposite ranks give opposite transformed values.** Let $W = (W_1, \dots, W_n)$ be a sample of
$n$ observations in a linearly ordered set, with ranks
$\operatorname{rank}(W_i) = 1 + \#\{k : W_k < W_i\}$, let $\Phi^{-1}$ be the standard normal
quantile function, with $\Phi^{-1}(u) = 0$ for $u \notin (0, 1)$, and let $c$ be a real offset. Let
$\mathrm{INT}(W_k) = \Phi^{-1}((\operatorname{rank}(W_k) - c)/(n + 1 - 2c))$ be the rank-based
inverse normal transformation of $W_k$, where the quotient is read as $0$ when $n + 1 = 2c$. If two
observations have ranks adding up to $n + 1$, that is
$\operatorname{rank}(W_i) + \operatorname{rank}(W_j) = n + 1$, then their transformed values are
opposite: $\mathrm{INT}(W_j) = -\mathrm{INT}(W_i)$.

Source: the ATLAS roadmap page *Rank-based inverse normal transformation*, which states this as its
Property 2 for samples without ties and offsets $c \in [0, 1/2]$ and cites [Z. R. McCaw, J. M. Lane,
R. Saxena, S. Redline and X. Lin, *Operating characteristics of the rank-based inverse normal
transformation for quantitative trait analysis in genome-wide association studies*, Biometrics 76
(2020)][mccaw2020operating] (not read; unverified); the extension to observations in any linearly
ordered set, to samples with ties and to every real offset is derived here. -/
theorem rankInverseNormal_eq_neg_of_sampleRank_add_sampleRank_eq (c : ℝ) {W : Fin n → α}
    {i j : Fin n} (h : sampleRank W i + sampleRank W j = n + 1) :
    rankInverseNormal c W j = -rankInverseNormal c W i := by
  have h' : (sampleRank W i : ℝ) + sampleRank W j = (n : ℝ) + 1 := by exact_mod_cast h
  exact cdfQuantile_fractionalRank_eq_neg c h'

/-- **The transformed sample sums to zero.** Let $W = (W_1, \dots, W_n)$ be a sample of $n$
observations in a linearly ordered set without ties ($W_i \ne W_j$ for $i \ne j$), with ranks
$\operatorname{rank}(W_i) = 1 + \#\{k : W_k < W_i\}$, let $\Phi^{-1}$ be the standard normal
quantile function, with $\Phi^{-1}(u) = 0$ for $u \notin (0, 1)$, and let $c$ be a real offset.
Then the rank-based inverse normal transformations
$\mathrm{INT}(W_i) = \Phi^{-1}((\operatorname{rank}(W_i) - c)/(n + 1 - 2c))$, where the quotient is
read as $0$ when $n + 1 = 2c$, add up to zero:

$$\sum_{i=1}^{n} \mathrm{INT}(W_i) = 0.$$

Source: the ATLAS roadmap page *Rank-based inverse normal transformation*, which states this as its
Property 2 for offsets $c \in [0, 1/2]$ and cites [Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline
and X. Lin, *Operating characteristics of the rank-based inverse normal transformation for
quantitative trait analysis in genome-wide association studies*, Biometrics 76
(2020)][mccaw2020operating] (not read; unverified); the extension to observations in any linearly
ordered set and to every real offset is derived here. -/
theorem sum_rankInverseNormal_eq_zero (c : ℝ) {W : Fin n → α} (hW : Function.Injective W) :
    ∑ i, rankInverseNormal c W i = 0 := by
  set g : ℕ → ℝ := fun r =>
    cdfQuantile (gaussianReal 0 1) (((r : ℝ) - c) / ((n : ℝ) + 1 - 2 * c)) with hg
  -- Without ties the ranks are distinct, so `i ↦ sampleRank W i - 1` is a permutation of `Fin n`.
  -- `hinj`, `e` and `he` are adapted from the private `sampleRank_injective_of_injective` and
  -- `sampleRank_mem_range_of_injective` of
  -- `MathlibExt.Probability.Statistics.Nonparametric.RankFreeness`.
  have hinj : Function.Injective (sampleRank W) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (hW.ne hne) with hlt | hlt
    · exact ((sampleRank_lt_sampleRank_iff W i j).2 hlt).ne hij
    · exact ((sampleRank_lt_sampleRank_iff W j i).2 hlt).ne hij.symm
  let e : Fin n → Fin n := fun i =>
    ⟨sampleRank W i - 1, by have := sampleRank_le W i; have := i.isLt; omega⟩
  have he : Function.Bijective e := by
    refine Finite.injective_iff_bijective.mp fun i j hij => hinj ?_
    have h1 : 1 ≤ sampleRank W i := Nat.le_add_right 1 _
    have h2 : 1 ≤ sampleRank W j := Nat.le_add_right 1 _
    have h3 : sampleRank W i - 1 = sampleRank W j - 1 := congrArg Fin.val hij
    omega
  have hsum : ∑ i, rankInverseNormal c W i = ∑ k ∈ Finset.range n, g (k + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (k + 1)) n]
    refine Fintype.sum_bijective e he _ _ fun i => ?_
    have h1 : 1 ≤ sampleRank W i := Nat.le_add_right 1 _
    simp only [e, hg, Nat.sub_add_cancel h1]
    rfl
  -- Reflecting the ranks, `k + 1 ↦ n - k`, negates every term.
  have hneg : ∑ k ∈ Finset.range n, g (k + 1) = -∑ k ∈ Finset.range n, g (k + 1) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    simp only [hg]
    apply cdfQuantile_fractionalRank_eq_neg c
    rw [show n - 1 - k + 1 = n - k by omega, Nat.cast_sub hk'.le]
    push_cast
    ring
  rw [hsum]
  linarith

end Sample

section Asymptotics

-- The standard normal quantile function is continuous on `(0, 1)`: it is monotone there, and it
-- maps `(0, 1)` onto `ℝ` because it inverts the strictly increasing standard normal cdf.
private theorem continuousAt_cdfQuantile_gaussianReal {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (cdfQuantile (gaussianReal 0 1)) u := by
  have hs := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (cdfQuantile_monoOn _)
    (Ioo_mem_nhds hu.1 hu.2) ?_
  have himage : cdfQuantile (gaussianReal 0 1) '' Ioo 0 1 = univ := by
    refine eq_univ_of_forall fun y => ⟨cdf (gaussianReal 0 1) y, ⟨?_, ?_⟩,
      cdfQuantile_cdf_of_strictMono _ hs y⟩
    · exact (cdf_nonneg _ (y - 1)).trans_lt (hs (sub_one_lt y))
    · exact (hs (lt_add_one y)).trans_le (cdf_le_one _ (y + 1))
  rw [himage]
  exact univ_mem

-- The transformed value of the `j`-th of the first `m` observations is measurable.
private theorem measurable_rankInverseNormal {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Ω → ℝ}
    (hMeas : ∀ k, Measurable (W k)) (c : ℝ) (m : ℕ) (j : Fin m) :
    Measurable fun ω => rankInverseNormal c (fun k : Fin m => W k ω) j := by
  have hrank : Measurable fun ω => (sampleRank (fun k : Fin m => W k ω) j : ℝ) := by
    have h : (fun ω => (sampleRank (fun k : Fin m => W k ω) j : ℝ)) =
        fun ω => 1 + ∑ k : Fin m, if W k ω < W j ω then (1 : ℝ) else 0 := by
      funext ω
      simp only [sampleRank, Finset.card_filter, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_zero]
    rw [h]
    refine measurable_const.add (Finset.measurable_sum _ fun k _ => ?_)
    exact Measurable.ite (measurableSet_lt (hMeas k) (hMeas j)) measurable_const measurable_const
  exact (measurable_cdfQuantile _).comp ((hrank.sub_const c).div_const _)

/-- **Almost sure limit of the transformed value of a fixed observation.** Let
$W_0, W_1, W_2, \dots$ be independent real random variables on a probability space $(\Omega, P)$
with a common law whose distribution function $F$ is continuous, and let $c$ be a real offset. Let
$\Phi^{-1}$ be the standard normal quantile function: $\Phi^{-1}(u)$ is the infimum of the
$x \in \mathbb{R}$ with $u \le \Phi(x)$ for $u \in (0, 1)$, where $\Phi$ is the standard normal
distribution function, and $\Phi^{-1}(u) = 0$ otherwise. Fix an index $i$, and for
$n = 0, 1, 2, \dots$ let $\mathrm{INT}_n(W_i)$ be the rank-based inverse normal transformation of
$W_i$ in the sample $W_0, \dots, W_{n+i}$ of the first $m = n + i + 1$ observations,

$$\mathrm{INT}_n(W_i) = \Phi^{-1}\left(\frac{1 + \#\{k < m : W_k < W_i\} - c}{m + 1 - 2c}\right),$$

where the quotient is read as $0$ when $m + 1 = 2c$. Then, almost surely,
$\mathrm{INT}_n(W_i) \to \Phi^{-1}(F(W_i))$ as $n \to \infty$, and $\Phi^{-1}(F(W_i))$ has the
standard normal law.

Source: derived here. -/
theorem ae_tendsto_rankInverseNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hMeas : ∀ k, Measurable (W k))
    (hIndep : iIndepFun W P) (hIdent : ∀ k, IdentDistrib (W k) (W 0) P P)
    (hF : Continuous (cdf (P.map (W 0)))) (c : ℝ) (i : ℕ) :
    (∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => rankInverseNormal c (fun k : Fin (n + i + 1) => W k ω) ⟨i, by omega⟩)
      atTop (𝓝 (cdfQuantile (gaussianReal 0 1) (cdf (P.map (W 0)) (W i ω))))) ∧
    HasLaw (fun ω => cdfQuantile (gaussianReal 0 1) (cdf (P.map (W 0)) (W i ω)))
      (gaussianReal 0 1) P := by
  set F := cdf (P.map (W 0)) with hFdef
  have hFm : Measurable F := (monotone_cdf _).measurable
  have hFW : Measurable fun ω => F (W i ω) := hFm.comp (hMeas i)
  -- The probability integral transform: `F (W i)` is uniform on `[0, 1]`.
  have hU : P.map (fun ω => F (W i ω)) = volume.restrict (Icc (0 : ℝ) 1) := by
    change P.map (F ∘ W i) = _
    rw [← Measure.map_map hFm (hMeas i), (hIdent i).map_eq]
    exact MathlibExt.Probability.map_cdf_eq_uniform _ hF
  have hlaw :
      HasLaw (fun ω => cdfQuantile (gaussianReal 0 1) (F (W i ω))) (gaussianReal 0 1) P := by
    refine ⟨((measurable_cdfQuantile _).comp hFW).aemeasurable, ?_⟩
    change P.map (cdfQuantile (gaussianReal 0 1) ∘ fun ω => F (W i ω)) = _
    rw [← Measure.map_map (measurable_cdfQuantile _) hFW, hU]
    exact map_cdfQuantile_restrict_Icc _
  refine ⟨?_, hlaw⟩
  have hmem : ∀ᵐ ω ∂P, F (W i ω) ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ u ∂(P.map fun ω => F (W i ω)), u ∈ Ioo (0 : ℝ) 1 := by
      rw [hU, ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))]
      exact ae_restrict_mem measurableSet_Ioo
    exact ae_of_ae_map hFW.aemeasurable h1
  -- The Glivenko–Cantelli theorem for the reflected sequence `-W`.
  set V : ℕ → Ω → ℝ := fun k ω => -W k ω with hV
  have hVm : ∀ k, Measurable (V k) := fun k => (hMeas k).neg
  have hVi : iIndepFun V P := hIndep.comp (fun _ x => -x) fun _ => measurable_neg
  have hVd : ∀ k, IdentDistrib (V k) (V 0) P P := fun k => (hIdent k).comp measurable_neg
  filter_upwards [glivenko_cantelli V hVm hVi hVd, hmem] with ω hω hmω
  -- `P(-W 0 ≤ -W i ω) = P(W 0 ≥ W i ω) = 1 - F (W i ω)`: the law of `W 0` has no atoms.
  have hnull : (P.map (W 0)) {W i ω} = 0 :=
    (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      _ (W i ω)).1 hF.continuousAt
  have hG : (P (V 0 ⁻¹' Iic (-W i ω))).toReal = 1 - F (W i ω) := by
    have hpre : V 0 ⁻¹' Iic (-W i ω) = W 0 ⁻¹' (Iio (W i ω))ᶜ := by
      ext ω'
      simp [hV]
    rw [hpre, ← measureReal_def, ← map_measureReal_apply (hMeas 0) measurableSet_Iio.compl,
      measureReal_compl measurableSet_Iio, probReal_univ,
      measureReal_congr (Iio_ae_eq_Iic' hnull), hFdef, cdf_eq_real]
  -- The proportion of the first `n + i + 1` observations at least `W i ω` tends to
  -- `1 - F (W i ω)`.
  have hS : Tendsto
      (fun n : ℕ => (empiricalCount V (n + i) ω (-W i ω) : ℝ) / ((n + i + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 - F (W i ω))) := by
    rw [← hG]
    have hlim : Tendsto (fun N : ℕ => (empiricalCount V N ω (-W i ω) : ℝ) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (P (V 0 ⁻¹' Iic (-W i ω))).toReal) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hω ε hε
      exact ⟨N, fun N' hN' => by rw [Real.dist_eq]; exact hN N' hN' (-W i ω)⟩
    exact hlim.comp (tendsto_add_atTop_nat i)
  -- The rank of `W i` among the first `m = n + i + 1` observations is
  -- `1 + m - #{k < m | W i ≤ W k}`.
  have hrank : ∀ n : ℕ, (sampleRank (fun k : Fin (n + i + 1) => W k ω) ⟨i, by omega⟩ : ℝ) =
      1 + ((n + i + 1 : ℕ) : ℝ) - (empiricalCount V (n + i) ω (-W i ω) : ℝ) := by
    intro n
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + i + 1)))) fun k => W k ω < W i ω
    have hcnt : (Finset.univ.filter fun k : Fin (n + i + 1) => ¬W k ω < W i ω).card =
        empiricalCount V (n + i) ω (-W i ω) := by
      unfold empiricalCount
      rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hV]
    rw [Finset.card_univ, Fintype.card_fin, hcnt] at hsplit
    have hsplit' : ((Finset.univ.filter fun k : Fin (n + i + 1) => W k ω < W i ω).card : ℝ) +
        (empiricalCount V (n + i) ω (-W i ω) : ℝ) = ((n + i + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    change ((1 + (Finset.univ.filter fun k : Fin (n + i + 1) => W k ω < W i ω).card : ℕ) : ℝ) = _
    push_cast at hsplit' ⊢
    linarith
  -- So the fractional rank of `W i` tends to `F (W i ω)`.
  have hm : ∀ n : ℕ, ((n + i + 1 : ℕ) : ℝ) ≠ 0 := fun n => by positivity
  have hinv : Tendsto (fun n : ℕ => (((n + i + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    refine ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat (i + 1))).congr fun n => ?_
    simp [add_assoc]
  have hlimit := (((hinv.const_mul (1 - c)).add_const 1).sub hS).div
    ((hinv.const_mul (1 - 2 * c)).const_add 1) (by norm_num)
  simp only [mul_zero, zero_add, add_zero, div_one, sub_sub_cancel] at hlimit
  have hfrac : Tendsto (fun n : ℕ =>
      ((sampleRank (fun k : Fin (n + i + 1) => W k ω) ⟨i, by omega⟩ : ℝ) - c) /
        (((n + i + 1 : ℕ) : ℝ) + 1 - 2 * c)) atTop (𝓝 (F (W i ω))) := by
    refine hlimit.congr fun n => ?_
    have hm0 := hm n
    have e1 : (1 - c) * (((n + i + 1 : ℕ) : ℝ))⁻¹ + 1 -
        (empiricalCount V (n + i) ω (-W i ω) : ℝ) / ((n + i + 1 : ℕ) : ℝ) =
        (1 + ((n + i + 1 : ℕ) : ℝ) - (empiricalCount V (n + i) ω (-W i ω) : ℝ) - c) *
          (((n + i + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp
      ring
    have e2 : 1 + (1 - 2 * c) * (((n + i + 1 : ℕ) : ℝ))⁻¹ =
        (((n + i + 1 : ℕ) : ℝ) + 1 - 2 * c) * (((n + i + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp
      ring
    simp only [Pi.div_apply]
    rw [e1, e2, mul_div_mul_right _ _ (inv_ne_zero hm0), hrank n]
  exact (continuousAt_cdfQuantile_gaussianReal hmω).tendsto.comp hfrac

/-- **Asymptotic normality of the rank-based inverse normal transformation.** Let
$W_0, W_1, W_2, \dots$ be independent real random variables on a probability space $(\Omega, P)$
with a common law whose distribution function $F$ is continuous, let $c$ be a real offset, fix an
index $i$, and let $Y$ be a random variable on a probability space with the standard normal law. For
$n = 0, 1, 2, \dots$ let $F_n(x) = \#\{k \le n : W_k \le x\}/(n + 1)$ be the empirical
distribution function of $W_0, \dots, W_n$, and let $\mathrm{INT}_n(W_i)$ be the rank-based inverse
normal transformation of $W_i$ in the sample $W_0, \dots, W_{n+i}$ of the first $m = n + i + 1$
observations,

$$\mathrm{INT}_n(W_i) = \Phi^{-1}\left(\frac{1 + \#\{k < m : W_k < W_i\} - c}{m + 1 - 2c}\right),$$

where the quotient is read as $0$ when $m + 1 = 2c$, and $\Phi^{-1}$ is the standard normal quantile
function: $\Phi^{-1}(u)$ is the infimum of the $x \in \mathbb{R}$ with $u \le \Phi(x)$ for
$u \in (0, 1)$, with $\Phi$ the standard normal distribution function, and $\Phi^{-1}(u) = 0$
otherwise. Then:

- $F(W_i)$ has the uniform law on $(0, 1)$;
- almost surely, $F_n$ converges to $F$ uniformly on $\mathbb{R}$;
- $\mathrm{INT}_n(W_i)$ converges in distribution to $Y$ as $n \to \infty$: it is asymptotically
  standard normal, whatever the continuous distribution function $F$.

Source: the ATLAS roadmap page *Rank-based inverse normal transformation*, which states these three
conclusions as its Property 3 for offsets $c \in [0, 1/2]$ and cites [Z. R. McCaw, J. M. Lane, R.
Saxena, S. Redline and X. Lin, *Operating characteristics of the rank-based inverse normal
transformation for quantitative trait analysis in genome-wide association studies*, Biometrics 76
(2020)][mccaw2020operating] (not read; unverified); the almost sure form of the uniform convergence,
the convergence along the samples of the first $n + i + 1$ observations and the case of every real
offset are derived here. -/
theorem tendstoInDistribution_rankInverseNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hMeas : ∀ k, Measurable (W k))
    (hIndep : iIndepFun W P) (hIdent : ∀ k, IdentDistrib (W k) (W 0) P P)
    (hF : Continuous (cdf (P.map (W 0)))) (c : ℝ) (i : ℕ) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P') :
    HasLaw (fun ω => cdf (P.map (W 0)) (W i ω)) (volume.restrict (Ioo 0 1)) P ∧
    (∀ᵐ ω ∂P, TendstoUniformly
      (fun (n : ℕ) (x : ℝ) => (empiricalCount W n ω x : ℝ) / ((n : ℝ) + 1))
      (cdf (P.map (W 0))) atTop) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => rankInverseNormal c (fun k : Fin (n + i + 1) => W k ω) ⟨i, by omega⟩)
      atTop Y (fun _ => P) P' := by
  obtain ⟨hae, hlaw⟩ := ae_tendsto_rankInverseNormal hMeas hIndep hIdent hF c i
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨((monotone_cdf _).measurable.comp (hMeas i)).aemeasurable, ?_⟩
    change P.map (cdf (P.map (W 0)) ∘ W i) = _
    rw [← Measure.map_map (monotone_cdf _).measurable (hMeas i), (hIdent i).map_eq,
      MathlibExt.Probability.map_cdf_eq_uniform _ hF]
    exact Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)).symm
  · filter_upwards [glivenko_cantelli W hMeas hIndep hIdent] with ω hω
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hω ε hε
    refine eventually_atTop.2 ⟨N, fun n hn x => ?_⟩
    have h := hN n hn x
    rw [dist_comm, Real.dist_eq, cdf_eq_real, map_measureReal_apply (hMeas 0) measurableSet_Iic,
      measureReal_def]
    push_cast at h
    exact h
  · have h := tendstoInDistribution_of_ae_tendsto
      (fun n => (measurable_rankInverseNormal hMeas c (n + i + 1) ⟨i, by omega⟩).aemeasurable)
      hlaw.aemeasurable hae
    refine ⟨h.forall_aemeasurable, hY.aemeasurable, ?_⟩
    have heq : (⟨P.map fun ω => cdfQuantile (gaussianReal 0 1) (cdf (P.map (W 0)) (W i ω)),
        inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Y, inferInstance⟩ :=
      Subtype.ext (hlaw.map_eq.trans hY.map_eq.symm)
    exact heq ▸ h.tendsto

end Asymptotics

end ProbabilityTheory
