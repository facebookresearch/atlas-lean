/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import Mathlib.Topology.Algebra.Order.Field

/-!
# Logarithmic regret from threshold pull-count bounds with Bernoulli divergences

Let `ν` be a stochastic `k`-armed bandit with finite means `μ_1, …, μ_k`, all in the open
interval `(0, 1)`, let `μ* = max_i μ_i`, let `Δ_i = μ* - μ_i` and let `d(p, q)` be the binary
relative entropy (`InformationTheory.binaryRelativeEntropy`). Suppose that a policy `π` satisfies,
for every suboptimal arm `i` and every two thresholds `μ_i < x < y < μ*`, a bound
`𝔼[T_i(T)] ≤ C + log T / d(x, y)` for all horizons `T ≥ 1`, with a constant `C` depending on
`i`, `x` and `y`. Then the regret satisfies `limsup_T R_T / log T ≤ ∑_i Δ_i / d(μ_i, μ*)`.

## Main statements

* `eventually_regret_div_log_le_add`: under the threshold bounds, for every `ε > 0`, eventually
  `R_T / log T ≤ ∑_i Δ_i / d(μ_i, μ*) + ε`.
* `limsup_regret_div_log_le`: under the threshold bounds, `R_T / log T` is bounded above and
  below along the horizons, and its upper limit is at most `∑_i Δ_i / d(μ_i, μ*)`.
* `limsup_regret_div_log_le_of_unique_best`: the same upper limit bound with a unique optimal arm
  `i*`, the threshold bounds assumed for the arms `i ≠ i*` and the sum taken over them.

## Conventions

Arms are indexed by `Fin k`, the arm `i ∈ {1, …, k}` of the source being stored as `i - 1`, as in
`CSLibExt.MachineLearning.Bandit.CanonicalModel`. The means are given as points `p i` of the unit
interval with `μ_i = p i`, and `μ*` as a point `q` with `μ* = q`, since `d` takes arguments in the
unit interval. Real division has `a / 0 = 0`, so an optimal arm, whose gap is `0`, adds `0` to the
sum, and the real logarithm has `log 0 = 0`, so the horizon `T = 0` and the bound at `T = 1` play
no role in the upper limit.

## References

* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5),
  2017, DOI 10.1145/3088510; corrected author copy
  http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf: unique optimal arm (Section 1.3,
  p. A:4), Theorem 1.1 (p. A:5), Definitions 2.2 and 2.4 (p. A:7), Lemma 2.12 (p. A:10),
  inequality (7) (p. A:11) and the choice of thresholds (p. A:12) in the proof of Theorem 1.1
  (Section 2.1, pp. A:8–A:12). The source does not state the results of this module, which take
  the pull-count bounds as hypotheses for an arbitrary policy.
-/

public section

open MeasureTheory Filter Finset InformationTheory Topology

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/- The logarithmic formula `a log (a / b) + (1 - a) log ((1 - a) / (1 - b))` of the binary
relative entropy in nats. -/
private noncomputable def binaryKL (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/- The binary relative entropy on the open unit square, as a real number, is the logarithmic
formula. -/
private theorem toReal_binaryRelativeEntropy_of_mem {x y : unitInterval} (hx0 : 0 < (x : ℝ))
    (hx1 : (x : ℝ) < 1) (hy0 : 0 < (y : ℝ)) (hy1 : (y : ℝ) < 1) :
    (binaryRelativeEntropy x y).toReal = binaryKL x y := by
  rw [(binaryRelativeEntropy_spec x y).2.2.2.1 hx0 hx1 hy0 hy1, EReal.toReal_coe, binaryKL]

/- The logarithmic formula is positive at two distinct points of the open unit interval. -/
private theorem binaryKL_pos {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hab : a ≠ b) : 0 < binaryKL a b := by
  have hc0 : 0 < 1 - a := by linarith
  have hd0 : 0 < 1 - b := by linarith
  have hba : b / a ≠ 1 := fun h ↦ hab ((div_eq_one_iff_eq ha0.ne').1 h).symm
  have hlt : Real.log (b / a) < b / a - 1 := Real.log_lt_sub_one_of_pos (div_pos hb0 ha0) hba
  have hle : Real.log ((1 - b) / (1 - a)) ≤ (1 - b) / (1 - a) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hd0 hc0)
  have h1 : a * Real.log (a / b) = -(a * Real.log (b / a)) := by
    rw [← inv_div b a, Real.log_inv, mul_neg]
  have h2 : (1 - a) * Real.log ((1 - a) / (1 - b)) =
      -((1 - a) * Real.log ((1 - b) / (1 - a))) := by
    rw [← inv_div (1 - b) (1 - a), Real.log_inv, mul_neg]
  have h3 : a * Real.log (b / a) < b - a := by
    calc a * Real.log (b / a) < a * (b / a - 1) := mul_lt_mul_of_pos_left hlt ha0
      _ = b - a := by rw [mul_sub, mul_div_cancel₀ b ha0.ne', mul_one]
  have h4 : (1 - a) * Real.log ((1 - b) / (1 - a)) ≤ a - b := by
    calc (1 - a) * Real.log ((1 - b) / (1 - a)) ≤ (1 - a) * ((1 - b) / (1 - a) - 1) :=
          mul_le_mul_of_nonneg_left hle hc0.le
      _ = a - b := by rw [mul_sub, mul_div_cancel₀ (1 - b) hc0.ne', mul_one]; ring
  rw [binaryKL, h1, h2]
  linarith

/- For two points `a < b` of the open unit interval and `η > 0`, there are thresholds
`a < x < y < b` at which the reciprocal of the logarithmic formula exceeds its value at `(a, b)`
by at most `η`. -/
private theorem exists_thresholds {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) {η : ℝ}
    (hη : 0 < η) :
    ∃ x y : unitInterval, a < x ∧ (x : ℝ) < y ∧ (y : ℝ) < b ∧
      1 / binaryKL x y ≤ 1 / binaryKL a b + η := by
  have hb0 : 0 < b := ha0.trans hab
  have ha1 : a < 1 := hab.trans hb1
  have hpos : 0 < binaryKL a b := binaryKL_pos ha0 ha1 hb0 hb1 hab.ne
  have hu : ContinuousAt (fun s : ℝ ↦ a + s) 0 := (continuous_const.add continuous_id).continuousAt
  have hv : ContinuousAt (fun s : ℝ ↦ b - s) 0 := (continuous_const.sub continuous_id).continuousAt
  have hu' : ContinuousAt (fun s : ℝ ↦ 1 - (a + s)) 0 := continuousAt_const.sub hu
  have hv' : ContinuousAt (fun s : ℝ ↦ 1 - (b - s)) 0 := continuousAt_const.sub hv
  have hr1 : ContinuousAt (fun s : ℝ ↦ (a + s) / (b - s)) 0 :=
    hu.div hv (by simp only [sub_zero]; exact hb0.ne')
  have hr2 : ContinuousAt (fun s : ℝ ↦ (1 - (a + s)) / (1 - (b - s))) 0 :=
    hu'.div hv' (by simp only [sub_zero]; exact (show (0 : ℝ) < 1 - b by linarith).ne')
  have hl1 : ContinuousAt (fun s : ℝ ↦ Real.log ((a + s) / (b - s))) 0 :=
    hr1.log (by simp only [add_zero, sub_zero]; exact (div_pos ha0 hb0).ne')
  have hl2 : ContinuousAt (fun s : ℝ ↦ Real.log ((1 - (a + s)) / (1 - (b - s)))) 0 :=
    hr2.log (by
      simp only [add_zero, sub_zero]
      exact (div_pos (show (0 : ℝ) < 1 - a by linarith) (show (0 : ℝ) < 1 - b by linarith)).ne')
  have hφ : ContinuousAt (fun s : ℝ ↦ binaryKL (a + s) (b - s)) 0 := by
    change ContinuousAt (fun s : ℝ ↦ (a + s) * Real.log ((a + s) / (b - s)) +
      (1 - (a + s)) * Real.log ((1 - (a + s)) / (1 - (b - s)))) 0
    exact (hu.mul hl1).add (hu'.mul hl2)
  have hψ : ContinuousAt (fun s : ℝ ↦ 1 / binaryKL (a + s) (b - s)) 0 :=
    continuousAt_const.div hφ (by simp only [add_zero, sub_zero]; exact hpos.ne')
  have hψt := hψ.tendsto
  simp only [add_zero, sub_zero] at hψt
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 1 / binaryKL (a + s) (b - s) < 1 / binaryKL a b + η :=
    hψt.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), s < (b - a) / 2 := gt_mem_nhds (by linarith)
  have hev' : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (1 / binaryKL (a + s) (b - s) < 1 / binaryKL a b + η ∧ s < (b - a) / 2) ∧
        s ∈ Set.Ioi 0 :=
    ((hev.and hsmall).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := hev'.exists
  have hs0' : 0 < s := hs0
  refine ⟨⟨a + s, Set.mem_Icc.2 ⟨by linarith, by linarith⟩⟩,
    ⟨b - s, Set.mem_Icc.2 ⟨by linarith, by linarith⟩⟩, ?_, ?_, ?_, ?_⟩
  · change a < a + s
    linarith
  · change a + s < b - s
    linarith
  · change b - s < b
    linarith
  · exact hs1.le

/-- **Upper limit of the logarithmic regret from threshold pull-count bounds, eventual form.**
Let $\nu$ be a stochastic $k$-armed bandit with $k \ge 1$ arms and finite means $\mu_i$, given as
points $p_i$ of $[0, 1]$ with $\mu_i = p_i$ and $0 < p_i < 1$ for every arm $i$, and let $q$ be the
point of $[0, 1]$ equal to the largest mean $\mu^* = \max_i \mu_i$. Let $d(x, y)$ be the binary
relative entropy in nats, `InformationTheory.binaryRelativeEntropy`, an extended real number, and
$d(x, y)_{\mathbb{R}}$ its real value (`EReal.toReal`). Let $\pi$ be a policy, $T_i(T)$ the number
of rounds among the first $T$ in which arm $i$ is chosen, $\mathbb{E}$ the expectation under the
canonical bandit model and $R_T$ the regret over $T$ rounds. Suppose that for every arm $i$ with
$\mu_i < \mu^*$ and all $x, y \in [0, 1]$ with $\mu_i < x < y < \mu^*$ there is a real constant
$C$ such that $\mathbb{E}[T_i(T)] \le C + \log T / d(x, y)_{\mathbb{R}}$ for every horizon
$T \ge 1$. Then for every $\varepsilon > 0$, for all large enough horizons $T$,

$$R_T / \log T \le \sum_i (\mu^* - \mu_i) / d(p_i, q)_{\mathbb{R}} + \varepsilon,$$

where real division has $a / 0 = 0$, so an arm with $\mu_i = \mu^*$ adds $0$ to the sum.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Theorem 1.1 (p. A:5) and, in its proof
(Section 2.1, pp. A:8–A:12), the thresholds $\mu_i < x_i < y_i < \mu_1$ (Definition 2.4,
p. A:7), the term $L_i(T) = \ln T / d(x_i, y_i)$ (Lemma 2.12, p. A:10), inequality (7)
(p. A:11) and the choice of thresholds after it (p. A:12). The source states, for Thompson
Sampling with Beta priors and a unique optimal arm $1$ (Section 1.3, p. A:4), a bound of the
hypothesis's form on $\mathbb{E}[k_i(T)]$, where $k_i(T)$ is the number of plays of arm $i$
before round $T$ (Definition 2.2, p. A:7), and, for each fixed $\varepsilon \in (0, 1)$, the
regret bound
$(1 + \varepsilon) \sum_{i = 2}^N \Delta_i \ln T / d(\mu_i, \mu_1) + O(N / \varepsilon^2)$;
the source does not state this implication for an arbitrary policy, nor for several optimal
arms. -/
theorem eventually_regret_div_log_le_add [NeZero k] (ν : StochasticBandit k) (π : Policy k)
    (hν : ν.HasFiniteMeans) (p : Fin k → unitInterval) (hp : ∀ i, ν.mean i = p i)
    (hpI : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (q : unitInterval) (hq : ν.maxMean = q)
    (hT : ∀ i, ν.mean i < ν.maxMean → ∀ x y : unitInterval, ν.mean i < x → (x : ℝ) < y →
      (y : ℝ) < ν.maxMean → ∃ C : ℝ, ∀ T : ℕ, 0 < T →
        ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T ≤
          C + Real.log T / (binaryRelativeEntropy x y).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, regret ν π T / Real.log T ≤
      ∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal + ε := by
  have hΔ0 : ∀ i, 0 ≤ ν.maxMean - ν.mean i := fun i ↦ sub_nonneg.2 (ν.mean_le_maxMean i)
  obtain ⟨j, hj⟩ := ν.exists_mean_eq_maxMean
  have hq0 : 0 < (q : ℝ) := by rw [← hq, ← hj, hp j]; exact (hpI j).1
  have hq1 : (q : ℝ) < 1 := by rw [← hq, ← hj, hp j]; exact (hpI j).2
  -- the slack `η` on each reciprocal divergence
  obtain ⟨η, hη, hηS⟩ : ∃ η : ℝ, 0 < η ∧ η * ∑ i, (ν.maxMean - ν.mean i) ≤ ε / 2 := by
    have hS : 0 ≤ ∑ i, (ν.maxMean - ν.mean i) := sum_nonneg fun i _ ↦ hΔ0 i
    have hS1 : 0 < ∑ i, (ν.maxMean - ν.mean i) + 1 := by linarith
    have hpos : 0 < ε / (2 * (∑ i, (ν.maxMean - ν.mean i) + 1)) := div_pos hε (by linarith)
    refine ⟨ε / (2 * (∑ i, (ν.maxMean - ν.mean i) + 1)), hpos, ?_⟩
    calc ε / (2 * (∑ i, (ν.maxMean - ν.mean i) + 1)) * ∑ i, (ν.maxMean - ν.mean i)
        ≤ ε / (2 * (∑ i, (ν.maxMean - ν.mean i) + 1)) * (∑ i, (ν.maxMean - ν.mean i) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = ε / 2 := by rw [div_mul_eq_mul_div, mul_div_mul_right ε 2 hS1.ne']
  -- the bound on each term of the regret decomposition
  have harm : ∀ i, ∃ C : ℝ, ∀ T : ℕ, 0 < T →
      (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T ≤
        C + ((ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal +
          η * (ν.maxMean - ν.mean i)) * Real.log T := by
    intro i
    by_cases hi : ν.mean i < ν.maxMean
    · have ha0 : 0 < (p i : ℝ) := (hpI i).1
      have hab : (p i : ℝ) < q := by rw [← hp i, ← hq]; exact hi
      obtain ⟨x, y, hx, hxy, hy, hxyη⟩ := exists_thresholds ha0 hab hq1 hη
      obtain ⟨C, hC⟩ := hT i hi x y (by rw [hp i]; exact hx) hxy (by rw [hq]; exact hy)
      refine ⟨(ν.maxMean - ν.mean i) * C, fun T hT0 ↦ ?_⟩
      have hlog : 0 ≤ Real.log T := Real.log_natCast_nonneg T
      have hx0 : 0 < (x : ℝ) := ha0.trans hx
      have hy1 : (y : ℝ) < 1 := hy.trans hq1
      have hdxy := toReal_binaryRelativeEntropy_of_mem hx0 (hxy.trans hy1) (hx0.trans hxy) hy1
      have hDi := toReal_binaryRelativeEntropy_of_mem ha0 (hpI i).2 hq0 hq1
      have hmul : 0 ≤ (ν.maxMean - ν.mean i) * Real.log T := mul_nonneg (hΔ0 i) hlog
      calc (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T
          ≤ (ν.maxMean - ν.mean i) * (C + Real.log T / (binaryRelativeEntropy x y).toReal) :=
            mul_le_mul_of_nonneg_left (hC T hT0) (hΔ0 i)
        _ = (ν.maxMean - ν.mean i) * C + (ν.maxMean - ν.mean i) * Real.log T *
              (1 / (binaryRelativeEntropy x y).toReal) := by ring
        _ ≤ (ν.maxMean - ν.mean i) * C + (ν.maxMean - ν.mean i) * Real.log T *
              (1 / (binaryRelativeEntropy (p i) q).toReal + η) := by
            rw [hdxy, hDi]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxyη hmul)
        _ = (ν.maxMean - ν.mean i) * C + ((ν.maxMean - ν.mean i) /
              (binaryRelativeEntropy (p i) q).toReal + η * (ν.maxMean - ν.mean i)) *
                Real.log T := by ring
    · have h0 : ν.maxMean - ν.mean i = 0 :=
        le_antisymm (by linarith [not_lt.1 hi]) (hΔ0 i)
      exact ⟨0, fun T _ ↦ by rw [h0]; simp⟩
  choose C hC using harm
  -- the bound on the regret
  have hreg : ∀ T : ℕ, 0 < T → regret ν π T ≤ ∑ i, C i +
      (∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal +
        η * ∑ i, (ν.maxMean - ν.mean i)) * Real.log T := by
    intro T hT0
    rw [regret_eq_sum_sub_mul_integral_pullCount ν π hν T]
    calc ∑ i, (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T
        ≤ ∑ i, (C i + ((ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal +
            η * (ν.maxMean - ν.mean i)) * Real.log T) := sum_le_sum fun i _ ↦ hC i T hT0
      _ = ∑ i, C i +
            (∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal +
              η * ∑ i, (ν.maxMean - ν.mean i)) * Real.log T := by
          rw [sum_add_distrib, ← sum_mul, sum_add_distrib, ← mul_sum]
  -- dividing by `log T → ∞`
  have hlogtend : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ T : ℕ in atTop, (∑ i, C i) / Real.log T < ε / 2 :=
    (tendsto_const_nhds.div_atTop hlogtend).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall, hlogtend.eventually_gt_atTop 0, eventually_gt_atTop 0] with
    T hTs hTlog hT0
  rw [div_le_iff₀ hTlog]
  have h1 := hreg T hT0
  have h2 : ∑ i, C i < ε / 2 * Real.log T := (div_lt_iff₀ hTlog).1 hTs
  have h3 : η * (∑ i, (ν.maxMean - ν.mean i)) * Real.log T ≤ ε / 2 * Real.log T :=
    mul_le_mul_of_nonneg_right hηS hTlog.le
  calc regret ν π T
      ≤ ∑ i, C i + (∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal +
          η * ∑ i, (ν.maxMean - ν.mean i)) * Real.log T := h1
    _ = ∑ i, C i + (∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal) *
          Real.log T + η * (∑ i, (ν.maxMean - ν.mean i)) * Real.log T := by ring
    _ ≤ ε / 2 * Real.log T + (∑ i, (ν.maxMean - ν.mean i) /
          (binaryRelativeEntropy (p i) q).toReal) * Real.log T + ε / 2 * Real.log T := by
        linarith
    _ = (∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal + ε) *
          Real.log T := by ring

/-- **Upper limit of the logarithmic regret from threshold pull-count bounds.**
Let $\nu$ be a stochastic $k$-armed bandit with $k \ge 1$ arms and finite means $\mu_i$, given as
points $p_i$ of $[0, 1]$ with $\mu_i = p_i$ and $0 < p_i < 1$ for every arm $i$, and let $q$ be the
point of $[0, 1]$ equal to the largest mean $\mu^* = \max_i \mu_i$. Let $d(x, y)$ be the binary
relative entropy in nats, `InformationTheory.binaryRelativeEntropy`, an extended real number, and
$d(x, y)_{\mathbb{R}}$ its real value (`EReal.toReal`). Let $\pi$ be a policy, $T_i(T)$ the number
of rounds among the first $T$ in which arm $i$ is chosen, $\mathbb{E}$ the expectation under the
canonical bandit model and $R_T$ the regret over $T$ rounds. Suppose that for every arm $i$ with
$\mu_i < \mu^*$ and all $x, y \in [0, 1]$ with $\mu_i < x < y < \mu^*$ there is a real constant
$C$ such that $\mathbb{E}[T_i(T)] \le C + \log T / d(x, y)_{\mathbb{R}}$ for every horizon
$T \ge 1$. Then the sequence $R_T / \log T$, indexed by the horizons $T \in \mathbb{N}$ with
$\log 0 = 0$ and $a / 0 = 0$, is eventually bounded above and eventually bounded below, and its
upper limit in $\mathbb{R}$ satisfies

$$\limsup_{T \to \infty} R_T / \log T \le \sum_i (\mu^* - \mu_i) / d(p_i, q)_{\mathbb{R}},$$

an arm with $\mu_i = \mu^*$ adding $0$ to the sum.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Theorem 1.1 (p. A:5) and, in its proof
(Section 2.1, pp. A:8–A:12), the thresholds $\mu_i < x_i < y_i < \mu_1$ (Definition 2.4,
p. A:7), the term $L_i(T) = \ln T / d(x_i, y_i)$ (Lemma 2.12, p. A:10), inequality (7)
(p. A:11) and the choice of thresholds after it (p. A:12). The source states, for Thompson
Sampling with Beta priors and a unique optimal arm $1$ (Section 1.3, p. A:4), a bound of the
hypothesis's form on $\mathbb{E}[k_i(T)]$, where $k_i(T)$ is the number of plays of arm $i$
before round $T$ (Definition 2.2, p. A:7), and, for each fixed $\varepsilon \in (0, 1)$, the
regret bound
$(1 + \varepsilon) \sum_{i = 2}^N \Delta_i \ln T / d(\mu_i, \mu_1) + O(N / \varepsilon^2)$;
the source does not state the upper limit form, nor the implication for an arbitrary policy or
for several optimal arms. -/
theorem limsup_regret_div_log_le [NeZero k] (ν : StochasticBandit k) (π : Policy k)
    (hν : ν.HasFiniteMeans) (p : Fin k → unitInterval) (hp : ∀ i, ν.mean i = p i)
    (hpI : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (q : unitInterval) (hq : ν.maxMean = q)
    (hT : ∀ i, ν.mean i < ν.maxMean → ∀ x y : unitInterval, ν.mean i < x → (x : ℝ) < y →
      (y : ℝ) < ν.maxMean → ∃ C : ℝ, ∀ T : ℕ, 0 < T →
        ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T ≤
          C + Real.log T / (binaryRelativeEntropy x y).toReal) :
    IsBoundedUnder (· ≤ ·) atTop (fun T : ℕ ↦ regret ν π T / Real.log T) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun T : ℕ ↦ regret ν π T / Real.log T) ∧
    limsup (fun T : ℕ ↦ regret ν π T / Real.log T) atTop ≤
      ∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal := by
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, regret ν π T / Real.log T ≤
      ∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal + ε :=
    fun ε hε ↦ eventually_regret_div_log_le_add ν π hν p hp hpI q hq hT hε
  have hnonneg : ∀ T : ℕ, 0 ≤ regret ν π T / Real.log T := fun T ↦
    div_nonneg (regret_nonneg ν π hν T) (Real.log_natCast_nonneg T)
  refine ⟨isBoundedUnder_of_eventually_le (hev 1 one_pos),
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hnonneg), ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall hnonneg)) (hev ε hε)

/-- **Upper limit of the logarithmic regret from threshold pull-count bounds, unique best arm.**
Let $\nu$ be a stochastic $k$-armed bandit with $k \ge 1$ arms and finite means $\mu_i$, given as
points $p_i$ of $[0, 1]$ with $\mu_i = p_i$ and $0 < p_i < 1$ for every arm $i$, with an arm $i^*$
whose mean is larger than the mean of every other arm. Let $d(x, y)$ be the binary relative
entropy in nats, `InformationTheory.binaryRelativeEntropy`, an extended real number, and
$d(x, y)_{\mathbb{R}}$ its real value (`EReal.toReal`). Let $\pi$ be a policy, $T_i(T)$ the number
of rounds among the first $T$ in which arm $i$ is chosen, $\mathbb{E}$ the expectation under the
canonical bandit model and $R_T$ the regret over $T$ rounds. Suppose that for every arm
$i \ne i^*$ and all $x, y \in [0, 1]$ with $\mu_i < x < y < \mu_{i^*}$ there is a real constant
$C$ such that $\mathbb{E}[T_i(T)] \le C + \log T / d(x, y)_{\mathbb{R}}$ for every horizon
$T \ge 1$. Then the sequence $R_T / \log T$, indexed by the horizons $T \in \mathbb{N}$ with
$\log 0 = 0$ and $a / 0 = 0$, is eventually bounded above and eventually bounded below, and its
upper limit in $\mathbb{R}$ satisfies

$$\limsup_{T \to \infty} R_T / \log T \le \sum_{i \ne i^*} \Delta_i / d(p_i, p_{i^*})_\mathbb{R},$$

where $\Delta_i = \mu_{i^*} - \mu_i$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Theorem 1.1 (p. A:5) and, in its proof
(Section 2.1, pp. A:8–A:12), the thresholds $\mu_i < x_i < y_i < \mu_1$ (Definition 2.4,
p. A:7), the term $L_i(T) = \ln T / d(x_i, y_i)$ (Lemma 2.12, p. A:10), inequality (7)
(p. A:11) and the choice of thresholds after it (p. A:12). The source states, for Thompson
Sampling with Beta priors and a unique optimal arm $1$ (Section 1.3, p. A:4), a bound of the
hypothesis's form on $\mathbb{E}[k_i(T)]$, where $k_i(T)$ is the number of plays of arm $i$
before round $T$ (Definition 2.2, p. A:7), and, for each fixed $\varepsilon \in (0, 1)$, the
regret bound
$(1 + \varepsilon) \sum_{i = 2}^N \Delta_i \ln T / d(\mu_i, \mu_1) + O(N / \varepsilon^2)$;
the source does not state the upper limit form, nor the implication for an arbitrary
policy. -/
theorem limsup_regret_div_log_le_of_unique_best [NeZero k] (ν : StochasticBandit k)
    (π : Policy k) (hν : ν.HasFiniteMeans) (p : Fin k → unitInterval) (hp : ∀ i, ν.mean i = p i)
    (hpI : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (istar : Fin k)
    (hbest : ∀ i, i ≠ istar → ν.mean i < ν.mean istar)
    (hT : ∀ i, i ≠ istar → ∀ x y : unitInterval, ν.mean i < x → (x : ℝ) < y →
      (y : ℝ) < ν.mean istar → ∃ C : ℝ, ∀ T : ℕ, 0 < T →
        ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T ≤
          C + Real.log T / (binaryRelativeEntropy x y).toReal) :
    IsBoundedUnder (· ≤ ·) atTop (fun T : ℕ ↦ regret ν π T / Real.log T) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun T : ℕ ↦ regret ν π T / Real.log T) ∧
    limsup (fun T : ℕ ↦ regret ν π T / Real.log T) atTop ≤
      ∑ i ∈ univ.erase istar,
        (ν.mean istar - ν.mean i) / (binaryRelativeEntropy (p i) (p istar)).toReal := by
  have hmax : ν.maxMean = ν.mean istar := by
    refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (ν.mean_le_maxMean istar)
    by_cases h : i = istar
    · rw [h]
    · exact (hbest i h).le
  have hT' : ∀ i, ν.mean i < ν.maxMean → ∀ x y : unitInterval, ν.mean i < x → (x : ℝ) < y →
      (y : ℝ) < ν.maxMean → ∃ C : ℝ, ∀ T : ℕ, 0 < T →
        ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T ≤
          C + Real.log T / (binaryRelativeEntropy x y).toReal := by
    intro i hi x y hx hxy hy
    have hne : i ≠ istar := fun h ↦ by rw [h, hmax] at hi; exact lt_irrefl _ hi
    exact hT i hne x y hx hxy (by rw [← hmax]; exact hy)
  obtain ⟨h1, h2, h3⟩ :=
    limsup_regret_div_log_le ν π hν p hp hpI (p istar) (by rw [hmax, hp istar]) hT'
  refine ⟨h1, h2, h3.trans_eq ?_⟩
  rw [← add_sum_erase _ _ (mem_univ istar), hmax, sub_self, zero_div, zero_add]

end Cslib.MachineLearning.Bandit
