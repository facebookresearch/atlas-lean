/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.FrechetVariance
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Synchrony as normalized Fréchet variance

A population distributed over a state space `(M, d)` (cell-cycle phases, developmental stages,
positions) is described by a probability measure `π` on `M`. Its synchrony is
`F(π) = 1 - Var(π)^{1/2} / ν`, where `Var(π) = inf_α ∫ d(x, α)² dπ(x)` is the Fréchet variance
of `π` and `ν = sup_{π'} Var(π')^{1/2}` is the synchrony normalizer of `M`; `1 - F(π)` is the
asynchrony of `π`.

## Main definitions

* `synchronyNormalizer`: the normalizer `ν` of a state space.
* `synchrony`: the synchrony `F(π)` of a probability measure.

## Main results

* `synchrony_mem_Icc`: `0 ≤ F(π) ≤ 1`.
* `synchronyNormalizer_pos`: on an extended metric space with at least two points, `ν > 0`.
* `synchronyNormalizer_lt_top`: on a bounded pseudometric space, `ν` is finite.
* `exists_frechetVariance_rpow_eq_synchronyNormalizer`: on a nonempty compact metric space the
  supremum defining `ν` is attained.
* `continuous_synchrony`: on a compact pseudometric space, `F` is continuous for the weak*
  topology of probability measures.
* `synchrony_eq_one_iff`: on a compact metric space, `F(π) = 1` exactly when `π` is a Dirac mass.
* `synchrony_eq_zero_iff`: on a compact metric space with at least two points, `F(π) = 0`
  exactly when `Var(π)^{1/2} = ν`, that is, when `π` is maximally asynchronous.
* `synchrony_map_dilationEquiv`: pushing `π` forward by a bijection that multiplies all
  distances by the same positive factor leaves `F(π)` unchanged; in particular `F` does not
  change when `d` is replaced by `λ d` for some `λ > 0`.

## Implementation notes

`Var` and `ν` take values in `[0, ∞]`, so the definitions need no compactness. The synchrony
is real-valued: `Var(π)^{1/2}` and `ν` enter through their real parts, an infinite value being
read as `0`, and a quotient by `0` is `0`. On a compact metric space with at least two points
both are finite and `ν > 0`, so `F` is the source's synchrony; on a one-point space `ν = 0` and
`F = 1`, the values the source gives there (§2, p. 6).

## References

* [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
  Synchrony* (§§2–3, Appendices A–C)][motta2024synchrony]
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

open MathlibExt.MeasureTheory.OptimalTransport.FrechetVariance

namespace Domains.Biology.PopulationDynamics.PopulationSynchrony

section General

variable {M : Type*} [PseudoEMetricSpace M] [MeasurableSpace M]

variable (M) in
/-- **Synchrony normalizer.** For an extended pseudometric space $(M, d)$, the synchrony
normalizer is $\nu = \sup_{\pi'} \operatorname{Var}(\pi')^{1/2}$, a value in $[0, \infty]$, the
supremum running over the probability measures $\pi'$ on $M$ (so $\nu = 0$ when $M$ is empty),
where $\operatorname{Var}(\pi') = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi'(x)$ is the
Fréchet variance of $\pi'$.

Source: introduced here, for the normalization factor $\nu_{(M,d)}$ of [F. C. Motta, K. McGoff,
B. Cummins and S. B. Haase, *Generalized Measures of Population Synchrony* (§2, Definition 1 and
(2.2), p. 5)][motta2024synchrony], which is defined there for compact metric spaces with at
least two points. -/
noncomputable def synchronyNormalizer : ℝ≥0∞ :=
  ⨆ π : ProbabilityMeasure M, frechetVariance π ^ (1 / 2 : ℝ)

/-- **Synchrony.** For a probability measure $\pi$ on an extended pseudometric space $(M, d)$,
the synchrony of $\pi$ is $F(\pi) = 1 - \operatorname{Var}(\pi)^{1/2} / \nu$, where
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x) \in [0, \infty]$
is the Fréchet variance of $\pi$ and $\nu = \sup_{\pi'} \operatorname{Var}(\pi')^{1/2}$, the
supremum running over all probability measures $\pi'$ on $M$; an infinite value of
$\operatorname{Var}(\pi)^{1/2}$ or of $\nu$ is read as $0$, and a quotient by $0$ is $0$. The
asynchrony of $\pi$ is $1 - F(\pi)$.

Source: introduced here, for the synchrony of [F. C. Motta, K. McGoff, B. Cummins and
S. B. Haase, *Generalized Measures of Population Synchrony* (§2, Definition 1 and (2.1),
pp. 5–6)][motta2024synchrony], which is defined there for Borel probability measures on compact
metric spaces with at least two points and set to $1$ on a one-point space. -/
noncomputable def synchrony (π : ProbabilityMeasure M) : ℝ :=
  1 - (frechetVariance π ^ (1 / 2 : ℝ)).toReal / (synchronyNormalizer M).toReal

-- Each Fréchet standard deviation is at most the normalizer.
private theorem frechetVariance_rpow_le (π : ProbabilityMeasure M) :
    frechetVariance π ^ (1 / 2 : ℝ) ≤ synchronyNormalizer M :=
  le_iSup (fun π' : ProbabilityMeasure M => frechetVariance π' ^ (1 / 2 : ℝ)) π

/-- **Synchrony lies between zero and one.** For every probability measure $\pi$ on an extended
pseudometric space $(M, d)$, the synchrony $F(\pi) = 1 - \operatorname{Var}(\pi)^{1/2} / \nu$
satisfies $0 \le F(\pi) \le 1$, where
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$,
$\nu = \sup_{\pi'} \operatorname{Var}(\pi')^{1/2}$ over all probability measures $\pi'$ on $M$,
infinite values of $\operatorname{Var}(\pi)^{1/2}$ and $\nu$ are read as $0$, and a quotient by
$0$ is $0$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§2, property (2), p. 5, and §3.2, p. 7)][motta2024synchrony], where it is stated for
compact metric spaces. -/
theorem synchrony_mem_Icc (π : ProbabilityMeasure M) : synchrony π ∈ Icc (0 : ℝ) 1 := by
  set a := (frechetVariance π ^ (1 / 2 : ℝ)).toReal
  set n := (synchronyNormalizer M).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hle : a / n ≤ 1 := by
    rcases hn.eq_or_lt with h | h
    · rw [← h, div_zero]
      exact zero_le_one
    · exact div_le_one_of_le₀
        (ENNReal.toReal_mono (ENNReal.toReal_pos_iff.1 h).2.ne (frechetVariance_rpow_le π)) hn
  have hpos : 0 ≤ a / n := div_nonneg ha hn
  exact ⟨by simp only [synchrony]; linarith, by simp only [synchrony]; linarith⟩

/-- **The synchrony normalizer is positive.** Let $(M, d)$ be an extended metric space with at
least two points whose σ-algebra contains the open sets. Then the synchrony normalizer
$\nu = \sup_{\pi} \operatorname{Var}(\pi)^{1/2}$, the supremum over the probability measures
$\pi$ on $M$ of the square root of the Fréchet variance
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$, satisfies
$\nu > 0$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§2, p. 5)][motta2024synchrony], which states it for compact metric spaces with at
least two points. -/
theorem synchronyNormalizer_pos {M : Type*} [EMetricSpace M] [Nontrivial M] [MeasurableSpace M]
    [OpensMeasurableSpace M] : 0 < synchronyNormalizer M := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  -- The population split evenly between the two distinct states `a` and `b`.
  let μ : ProbabilityMeasure M :=
    ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b), ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩
  -- Its Fréchet variance is at least a quarter of the squared distance between the two states.
  have hbound : edist a b ^ 2 ≤ 4 * frechetVariance μ := by
    rw [frechetVariance, ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun α => ?_
    have hm : Measurable fun x : M => edist x α ^ 2 := measurable_edist_left.pow_const 2
    have hint : ∫⁻ x, edist x α ^ 2 ∂(μ : Measure M) =
        (2 : ℝ≥0∞)⁻¹ * (edist a α ^ 2 + edist b α ^ 2) := by
      change ∫⁻ x, edist x α ^ 2 ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)) = _
      rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' a hm,
        lintegral_dirac' b hm, smul_eq_mul]
    have htri : edist a b ≤ edist a α + edist b α :=
      (edist_triangle a α b).trans_eq (by rw [edist_comm α b])
    have hsq : (edist a α + edist b α) ^ 2 ≤ 2 * (edist a α ^ 2 + edist b α ^ 2) := by
      have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (edist a α) (edist b α) (p := 2)
        (by norm_num)
      norm_num at h
      simpa only [ENNReal.rpow_two] using h
    have h4 : (4 : ℝ≥0∞) * (2⁻¹ * (edist a α ^ 2 + edist b α ^ 2)) =
        2 * (edist a α ^ 2 + edist b α ^ 2) := by
      rw [← mul_assoc, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc 2 2,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    calc edist a b ^ 2 ≤ (edist a α + edist b α) ^ 2 := by gcongr
      _ ≤ 2 * (edist a α ^ 2 + edist b α ^ 2) := hsq
      _ = 4 * ∫⁻ x, edist x α ^ 2 ∂(μ : Measure M) := by rw [hint, h4]
  have hV : frechetVariance μ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hbound
    exact (ENNReal.pow_pos (edist_pos.2 hab) 2).ne' (le_antisymm hbound zero_le)
  exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hV) (by norm_num)).trans_le
    (frechetVariance_rpow_le μ)

end General

/-- **The synchrony normalizer is finite.** On a bounded pseudometric space $(M, d)$, the
synchrony normalizer $\nu = \sup_{\pi} \operatorname{Var}(\pi)^{1/2}$, the supremum over the
probability measures $\pi$ on $M$ of the square root of the Fréchet variance
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$, is finite.

Source: derived here; [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures
of Population Synchrony* (§3.2, p. 7)][motta2024synchrony] state that the generalized variances
on a compact metric space are bounded. -/
theorem synchronyNormalizer_lt_top {M : Type*} [PseudoMetricSpace M] [BoundedSpace M]
    [MeasurableSpace M] : synchronyNormalizer M < ∞ := by
  have hD : Metric.ediam (univ : Set M) ≠ ∞ :=
    Metric.isBounded_iff_ediam_ne_top.1 BoundedSpace.bounded_univ
  refine lt_of_le_of_lt (iSup_le fun π => ?_) (lt_top_iff_ne_top.2 hD)
  calc frechetVariance π ^ (1 / 2 : ℝ) ≤ (Metric.ediam (univ : Set M) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (frechetVariance_le_ediam_sq π) (by norm_num)
    _ = Metric.ediam (univ : Set M) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- **The synchrony normalizer is attained.** Let $(M, d)$ be a nonempty compact metric space
with its Borel σ-algebra. Then there is a probability measure $\pi^*$ on $M$ with
$\operatorname{Var}(\pi^*)^{1/2} = \nu$, where
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$ is the Fréchet
variance and $\nu = \sup_{\pi} \operatorname{Var}(\pi)^{1/2}$ the supremum over all probability
measures on $M$: the supremum is a maximum.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§2, p. 6, and §3.2, p. 7)][motta2024synchrony]. -/
theorem exists_frechetVariance_rpow_eq_synchronyNormalizer {M : Type*} [MetricSpace M]
    [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] :
    ∃ π : ProbabilityMeasure M, frechetVariance π ^ (1 / 2 : ℝ) = synchronyNormalizer M := by
  have hcont : Continuous fun π : ProbabilityMeasure M => frechetVariance π ^ (1 / 2 : ℝ) :=
    ENNReal.continuous_rpow_const.comp continuous_frechetVariance
  have : Nonempty (ProbabilityMeasure M) := ⟨diracProba (Classical.arbitrary M)⟩
  obtain ⟨π, -, hπ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  exact ⟨π, le_antisymm (frechetVariance_rpow_le π) (iSup_le fun π' => hπ (mem_univ π'))⟩

/-- **Continuity of synchrony.** Let $(M, d)$ be a compact pseudometric space whose σ-algebra
contains the open sets. Then the synchrony $F(\pi) = 1 - \operatorname{Var}(\pi)^{1/2} / \nu$ is
a continuous real function on the space of probability measures on $M$ with the weak* topology,
in which $\pi_i \to \pi$ when $\int_M f \, d\pi_i \to \int_M f \, d\pi$ for every continuous
$f : M \to \mathbb{R}$, where
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$ and
$\nu = \sup_{\pi'} \operatorname{Var}(\pi')^{1/2}$ over all probability measures $\pi'$ on $M$,
with a quotient by $0$ read as $0$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§3.1, Proposition 1, p. 6)][motta2024synchrony], which is stated there for compact
metric spaces. -/
theorem continuous_synchrony {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] :
    Continuous (synchrony : ProbabilityMeasure M → ℝ) := by
  have hfin (π : ProbabilityMeasure M) : frechetVariance π ^ (1 / 2 : ℝ) ∈ {a | a ≠ ∞} :=
    ((frechetVariance_rpow_le π).trans_lt synchronyNormalizer_lt_top).ne
  have h : Continuous fun π : ProbabilityMeasure M => (frechetVariance π ^ (1 / 2 : ℝ)).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous
      (ENNReal.continuous_rpow_const.comp continuous_frechetVariance) hfin
  exact continuous_const.sub (h.div_const _)

section Compact

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M]

/-- **Synchrony one characterizes Dirac masses.** Let $(M, d)$ be a compact metric space whose
σ-algebra contains the open sets, and $\pi$ a probability measure on $M$. Then the synchrony
$F(\pi) = 1 - \operatorname{Var}(\pi)^{1/2} / \nu$ equals $1$ if and only if $\pi = \delta_\alpha$
is the Dirac mass at some point $\alpha \in M$, where
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$ and
$\nu = \sup_{\pi'} \operatorname{Var}(\pi')^{1/2}$ over all probability measures $\pi'$ on $M$,
with a quotient by $0$ read as $0$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§2, property (2), p. 5, §3.2 and Proposition 2, p. 7)][motta2024synchrony]. -/
theorem synchrony_eq_one_iff (π : ProbabilityMeasure M) :
    synchrony π = 1 ↔ ∃ α, π = diracProba α := by
  have hν : synchronyNormalizer M ≠ ∞ := synchronyNormalizer_lt_top.ne
  have hV : frechetVariance π ^ (1 / 2 : ℝ) ≠ ∞ :=
    ((frechetVariance_rpow_le π).trans_lt synchronyNormalizer_lt_top).ne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [← frechetVariance_eq_zero_iff, synchrony, sub_eq_self, div_eq_zero_iff,
    ENNReal.toReal_eq_zero_iff, ENNReal.toReal_eq_zero_iff, or_iff_left hV, or_iff_left hν]
  constructor
  · rintro (h | h)
    · exact (ENNReal.rpow_eq_zero_iff_of_pos hhalf).1 h
    · have h' := frechetVariance_rpow_le π
      rw [h, nonpos_iff_eq_zero] at h'
      exact (ENNReal.rpow_eq_zero_iff_of_pos hhalf).1 h'
  · intro h
    exact Or.inl (by rw [h, ENNReal.zero_rpow_of_pos hhalf])

/-- **Synchrony zero characterizes maximal asynchrony.** Let $(M, d)$ be a compact metric space
with at least two points whose σ-algebra contains the open sets, and $\pi$ a probability measure
on $M$. Then the synchrony $F(\pi) = 1 - \operatorname{Var}(\pi)^{1/2} / \nu$ equals $0$ if and
only if $\operatorname{Var}(\pi)^{1/2} = \nu$, that is, if and only if $\pi$ maximizes the Fréchet
variance $\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$, where
$\nu = \sup_{\pi'} \operatorname{Var}(\pi')^{1/2}$ over all probability measures $\pi'$ on $M$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§2, property (2), p. 5, and §3.2, p. 7)][motta2024synchrony], which state that a
maximizer of the Fréchet variance has synchrony $0$; the converse is derived here. -/
theorem synchrony_eq_zero_iff [Nontrivial M] (π : ProbabilityMeasure M) :
    synchrony π = 0 ↔ frechetVariance π ^ (1 / 2 : ℝ) = synchronyNormalizer M := by
  have hν : synchronyNormalizer M ≠ ∞ := synchronyNormalizer_lt_top.ne
  have hν0 : (synchronyNormalizer M).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨synchronyNormalizer_pos.ne', hν⟩
  have hV : frechetVariance π ^ (1 / 2 : ℝ) ≠ ∞ :=
    ((frechetVariance_rpow_le π).trans_lt synchronyNormalizer_lt_top).ne
  rw [synchrony, sub_eq_zero, eq_comm, div_eq_one_iff_eq hν0,
    ENNReal.toReal_eq_toReal_iff' hV hν]

end Compact

section Dilation

variable {M N : Type*} [PseudoEMetricSpace M] [PseudoEMetricSpace N] [MeasurableSpace M]
  [MeasurableSpace N] [BorelSpace M] [BorelSpace N]

-- A bijective dilation of ratio `r` multiplies the normalizer by `r`.
private theorem synchronyNormalizer_of_dilationEquiv (e : M ≃ᵈ N) :
    synchronyNormalizer N = (Dilation.ratio e : ℝ≥0∞) * synchronyNormalizer M := by
  have he : Measurable e := (Dilation.toContinuous e).measurable
  have he' : Measurable e.symm := (Dilation.toContinuous e.symm).measurable
  have hsurj : Function.Surjective fun π : ProbabilityMeasure M => π.map e := by
    intro π'
    refine ⟨π'.map e.symm, Subtype.ext ?_⟩
    change ((π' : Measure N).map e.symm).map e = (π' : Measure N)
    have hid : (e ∘ e.symm : N → N) = id := funext e.apply_symm_apply
    rw [Measure.map_map he he', hid, Measure.map_id]
  rw [synchronyNormalizer, ← hsurj.iSup_comp, synchronyNormalizer, ENNReal.mul_iSup]
  refine iSup_congr fun π => ?_
  rw [frechetVariance_map_dilationEquiv e π, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Synchrony is invariant under rescaling the metric.** Let $(M, d_M)$ and $(N, d_N)$ be
extended pseudometric spaces with their Borel σ-algebras, and $e : M \to N$ a bijection with
$d_N(e(x), e(y)) = r \, d_M(x, y)$ for all $x, y \in M$, for a real number $r > 0$ (for
instance, $N$ the set $M$ with the metric $\lambda d_M$ for some $\lambda > 0$, and $e$ the
identity). Then $F_N(e_*\pi) = F_M(\pi)$ for every probability measure $\pi$ on $M$, where
$e_*\pi$ is the image measure and $F = 1 - \operatorname{Var}^{1/2} / \nu$ is the synchrony in
the respective space, with $\operatorname{Var}(\pi) = \inf_{\alpha} \int d(x, \alpha)^2 \, d\pi(x)$,
$\nu = \sup_{\pi'} \operatorname{Var}(\pi')^{1/2}$ over all probability measures $\pi'$, infinite
values read as $0$ and a quotient by $0$ read as $0$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§3.3, Proposition 3, p. 7)][motta2024synchrony], which states the case $N = M$ with
the metric $\lambda d_M$ and $e$ the identity. -/
theorem synchrony_map_dilationEquiv (e : M ≃ᵈ N) (π : ProbabilityMeasure M) :
    synchrony (π.map e) = synchrony π := by
  have hr : (Dilation.ratio e : ℝ) ≠ 0 := by exact_mod_cast Dilation.ratio_ne_zero e
  rw [synchrony, synchrony, synchronyNormalizer_of_dilationEquiv e,
    frechetVariance_map_dilationEquiv e π, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast (Dilation.ratio e : ℝ≥0∞) 2, ← ENNReal.rpow_mul]
  norm_num
  rw [mul_div_mul_left _ _ hr]

end Dilation

end Domains.Biology.PopulationDynamics.PopulationSynchrony
