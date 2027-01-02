/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.SharpStabilityBound
public import CSLibExt.Crypto.Privacy.Basic

/-!
# Differentially private learners are uniformly stable in expectation

A randomized learning algorithm $A$ maps a sample $S$ of $n \ge 1$ examples to a probability law
$M(S)$ on its outputs $\omega$. Suppose that $A$ is $(\varepsilon, \delta)$-differentially private,
with $\varepsilon \ge 0$ and $\delta \ge 0$, for samples differing in at most one example, and that
its loss $\ell(\omega, z)$, measurable in $\omega$, takes values in $[0, 1]$. Then the averaged
loss $S \mapsto \mathbb{E}_{\omega \sim M(S)}[\ell(\omega, z)]$ is
$(e^\varepsilon - 1 + \delta)$-uniformly stable. If the loss is jointly measurable and the
averaged loss is measurable in $(S, z)$, then the sharp bound for uniformly stable algorithms gives,
for an i.i.d. sample $S \sim \nu^n$ and $\delta' > 0$, with probability at least
$1 - \delta'$, the generalization gap averaged over the algorithm,
$G(S) = \mathbb{E}_{\omega \sim M(S)}[R(\omega) - \hat R_S(\omega)]$, satisfies
$|G(S)| \le 600 (e^\varepsilon - 1 + \delta) \lambda \ln n + 16 \sqrt{\lambda/n}$ with
$\lambda = 1 + \ln(1/\delta')$. For $\delta' \ge 1$ the probability claim is trivial; square
roots of negative arguments are read as $0$.

* `integral_sub_integral_le_of_differentiallyPrivate`: the expectation of a $[0, 1]$-valued function
  changes by at most $e^\varepsilon - 1 + \delta$ between neighbours.
* `isUniformlyStable_of_differentiallyPrivate`,
  `abs_integral_sub_integral_le_of_differentiallyPrivate`: the averaged loss is uniformly stable.
* `measureReal_abs_integral_risk_sub_empiricalRisk_le`,
  `measureReal_abs_integral_risk_sub_empiricalRisk_le_of_le_one`: the generalization bound, and its
  form for $\varepsilon \le 1$.

The proof bounds $\mathbb{E}_{M(x)}[f]$ by $e^\varepsilon \mathbb{E}_{M(y)}[f] + \delta$
(`dp_integral_le`, which applies the privacy inequality to each event $\{f > t\}$ of
$\mathbb{E}[f] = \int_0^1 \Pr[f > t] \, dt$); the averaged loss is a deterministic algorithm with
values in the probability laws, to which `highProbability_generalization_of_uniformlyStable`
applies.

## References

* V. Feldman and J. Vondrak, *High Probability Generalization Bounds for Uniformly Stable Algorithms
  with Nearly Optimal Rate*, COLT 2019, arXiv:1902.10710, Section 4.2 and Theorem 4.10.
* R. Bassily, K. Nissim, A. Smith, T. Steinke, U. Stemmer and J. Ullman, *Algorithmic Stability for
  Adaptive Data Analysis*, STOC 2016, arXiv:1511.02513, Definition 2.3 and Lemma 3.1.
* O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable Algorithms*,
  COLT 2020, arXiv:1910.07833.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.GeneralizationBounds

open MeasureTheory
open Cslib.Crypto.Privacy (DifferentiallyPrivate hammingAdj dp_integral_le)

variable {𝒵 Ω : Type*} [MeasurableSpace 𝒵] [MeasurableSpace Ω]

-- the integral of a `[0, 1]`-valued measurable function under a probability measure
private theorem integral_mem_Icc {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    Integrable f μ ∧ 0 ≤ ∫ ω, f ω ∂μ ∧ ∫ ω, f ω ∂μ ≤ 1 := by
  have hi : Integrable f μ :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ fun ω ↦ ⟨hf0 ω, hf1 ω⟩)
  refine ⟨hi, integral_nonneg hf0, ?_⟩
  calc ∫ ω, f ω ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hi (integrable_const 1) hf1
    _ = 1 := by simp

/-- **For an $(\varepsilon, \delta)$-differentially private mechanism $M$ for a neighbouring
relation, with $\varepsilon \ge 0$ and $\delta \ge 0$, probability laws $M(x)$, neighbours $x$ and
$y$ and a measurable function $f$ with values in $[0, 1]$:
$\mathbb{E}_{M(x)}[f] - \mathbb{E}_{M(y)}[f] \le e^\varepsilon - 1 + \delta$.**

Source: R. Bassily, K. Nissim, A. Smith, T. Steinke, U. Stemmer and J. Ullman, *Algorithmic
Stability for Adaptive Data Analysis*, STOC 2016, arXiv:1511.02513, Lemma 3.1, in substance; V.
Feldman and J. Vondrak, *High Probability Generalization Bounds for Uniformly Stable Algorithms with
Nearly Optimal Rate*, COLT 2019, arXiv:1902.10710, Section 4.2, in substance. -/
theorem integral_sub_integral_le_of_differentiallyPrivate {X : Type*} {Adj : X → X → Prop}
    {M : X → Measure Ω} [∀ x, IsProbabilityMeasure (M x)] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : DifferentiallyPrivate Adj M ε (ENNReal.ofReal δ)) {x y : X} (hxy : Adj x y)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    ∫ ω, f ω ∂(M x) - ∫ ω, f ω ∂(M y) ≤ Real.exp ε - 1 + δ := by
  have h := dp_integral_le hM hxy hf hf0 hf1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hδ] at h
  obtain ⟨-, -, hy1⟩ := integral_mem_Icc (μ := M y) hf hf0 hf1
  have he : 0 ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
  nlinarith [mul_le_mul_of_nonneg_left hy1 he]

omit [MeasurableSpace 𝒵] in
-- samples that differ in the example `i` only are neighbours for the Hamming adjacency
private theorem hammingAdj_update {n : ℕ} (S : Fin n → 𝒵) (i : Fin n) (z' : 𝒵) :
    hammingAdj (Function.update S i z') S :=
  Or.inr ⟨i, fun _ hj ↦ Function.update_of_ne hj z' S⟩

omit [MeasurableSpace 𝒵] in
/-- **Private learners are uniformly stable. For a randomized algorithm $A$, given by the
probability laws $M(S)$ of its outputs on the samples $S$ of size $n$ and
$(\varepsilon, \delta)$-differentially private for samples differing in at most one example, with
$\varepsilon \ge 0$ and $\delta \ge 0$, and a loss $\ell(\omega, z)$ with values in $[0, 1]$,
measurable in $\omega$: the rule $S \mapsto \mathbb{E}_{\omega \sim M(S)}[\ell(\omega, \cdot)]$ is
$(e^\varepsilon - 1 + \delta)$-uniformly stable**; for $\delta = 0$ the parameter is
$e^\varepsilon - 1$. The condition $\varepsilon \ge 0$ is needed: for $\varepsilon = -1$ and
$\delta = 1$, a learner sending one sample to a point mass and the others to another point mass is
private, and the loss equal to $1$ at the first point changes by $1 > e^{-1} - 1 + 1$.

Source: V. Feldman and J. Vondrak, *High Probability Generalization Bounds for Uniformly Stable
Algorithms with Nearly Optimal Rate*, COLT 2019, arXiv:1902.10710, Section 4.2, in substance; R.
Bassily, K. Nissim, A. Smith, T. Steinke, U. Stemmer and J. Ullman, *Algorithmic Stability for
Adaptive Data Analysis*, STOC 2016, arXiv:1511.02513, Definition 2.3 and Lemma 3.1, in substance. -/
theorem isUniformlyStable_of_differentiallyPrivate {n : ℕ} {M : (Fin n → 𝒵) → Measure Ω}
    [∀ S, IsProbabilityMeasure (M S)] {ℓ : Ω → 𝒵 → ℝ} (hℓ : ∀ z, Measurable fun ω ↦ ℓ ω z)
    (hℓ01 : ∀ ω z, ℓ ω z ∈ Set.Icc (0 : ℝ) 1) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : DifferentiallyPrivate hammingAdj M ε (ENNReal.ofReal δ)) :
    IsUniformlyStable (fun μ z ↦ ∫ ω, ℓ ω z ∂μ) M (Real.exp ε - 1 + δ) := fun S i z' z ↦
  integral_sub_integral_le_of_differentiallyPrivate hε hδ hM (hammingAdj_update S i z') (hℓ z)
    (fun ω ↦ (hℓ01 ω z).1) (fun ω ↦ (hℓ01 ω z).2)

omit [MeasurableSpace 𝒵] in
/-- **For a randomized algorithm $A$, given by the probability laws $M(S)$ of its outputs on the
samples $S$ of size $n$ and $(\varepsilon, \delta)$-differentially private for samples differing in
at most one example, with $\varepsilon \ge 0$ and $\delta \ge 0$, and a loss $\ell(\omega, z)$ with
values in $[0, 1]$, measurable in $\omega$, samples $S$ and $S'$ differing in at most one example
and a point $z$:
$|\mathbb{E}[\ell(A(S), z)] - \mathbb{E}[\ell(A(S'), z)]| \le e^\varepsilon - 1 + \delta$.**

Source: V. Feldman and J. Vondrak, *High Probability Generalization Bounds for Uniformly Stable
Algorithms with Nearly Optimal Rate*, COLT 2019, arXiv:1902.10710, Section 4.2, in substance. -/
theorem abs_integral_sub_integral_le_of_differentiallyPrivate {n : ℕ}
    {M : (Fin n → 𝒵) → Measure Ω} [∀ S, IsProbabilityMeasure (M S)] {ℓ : Ω → 𝒵 → ℝ}
    (hℓ : ∀ z, Measurable fun ω ↦ ℓ ω z) (hℓ01 : ∀ ω z, ℓ ω z ∈ Set.Icc (0 : ℝ) 1) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : DifferentiallyPrivate hammingAdj M ε (ENNReal.ofReal δ))
    {S S' : Fin n → 𝒵} (hSS' : hammingAdj S S') (z : 𝒵) :
    |∫ ω, ℓ ω z ∂(M S) - ∫ ω, ℓ ω z ∂(M S')| ≤ Real.exp ε - 1 + δ := by
  have hS'S : hammingAdj S' S := by
    rcases hSS' with h | ⟨i, hi⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨i, fun j hj ↦ (hi j hj).symm⟩
  rw [abs_le]
  constructor
  · linarith [integral_sub_integral_le_of_differentiallyPrivate hε hδ hM hS'S (hℓ z)
      (fun ω ↦ (hℓ01 ω z).1) (fun ω ↦ (hℓ01 ω z).2)]
  · exact integral_sub_integral_le_of_differentiallyPrivate hε hδ hM hSS' (hℓ z)
      (fun ω ↦ (hℓ01 ω z).1) (fun ω ↦ (hℓ01 ω z).2)

-- the risk and the empirical risk of the averaged loss are the averages over the algorithm
private theorem risk_sub_empiricalRisk_eq {n : ℕ} [NeZero n] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ] {ℓ : Ω → 𝒵 → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (hℓ01 : ∀ ω z, ℓ ω z ∈ Set.Icc (0 : ℝ) 1)
    (S : Fin n → 𝒵) :
    risk (fun μ z ↦ ∫ ω, ℓ ω z ∂μ) ν μ - empiricalRisk (fun μ z ↦ ∫ ω, ℓ ω z ∂μ) S μ =
      ∫ ω, (risk ℓ ν ω - empiricalRisk ℓ S ω) ∂μ := by
  have hint : Integrable (Function.uncurry ℓ) (μ.prod ν) :=
    Integrable.of_bound hℓ.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      change ‖ℓ p.1 p.2‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hℓ01 p.1 p.2).1]
      exact (hℓ01 p.1 p.2).2)
  have hz : ∀ z, Measurable fun ω ↦ ℓ ω z := fun z ↦ hℓ.comp (measurable_id.prodMk measurable_const)
  have hiz : ∀ z, Integrable (fun ω ↦ ℓ ω z) μ := fun z ↦
    (integral_mem_Icc (μ := μ) (hz z) (fun ω ↦ (hℓ01 ω z).1) (fun ω ↦ (hℓ01 ω z).2)).1
  have hrisk : Integrable (fun ω ↦ risk ℓ ν ω) μ := hint.integral_prod_left
  have hemp : Integrable (fun ω ↦ empiricalRisk ℓ S ω) μ := by
    unfold empiricalRisk
    exact (integrable_finsetSum _ fun i _ ↦ hiz (S i)).const_mul _
  rw [integral_sub hrisk hemp]
  congr 1
  · unfold risk
    exact (integral_integral_swap hint).symm
  · unfold empiricalRisk
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hiz (S i)]

/-- **Generalization of private learners. For a probability law $\nu$ on the examples, $n \ge 1$, a
randomized algorithm $A$, given by the probability laws $M(S)$ of its outputs on the samples $S$ of
size $n$ and $(\varepsilon, \delta)$-differentially private for samples differing in at most one
example, with $\varepsilon \ge 0$ and $\delta \ge 0$, and a loss $\ell(\omega, z)$ with values in
$[0, 1]$, jointly measurable, with a measurable averaged loss
$(S, z) \mapsto \mathbb{E}_{\omega \sim M(S)}[\ell(\omega, z)]$, and $\delta' > 0$: with probability
at least $1 - \delta'$ over $S \sim \nu^n$, the generalization gap averaged over the algorithm,
$G(S) = \mathbb{E}_{\omega \sim M(S)}[R(\omega) - \hat R_S(\omega)]$, satisfies
$|G(S)| \le 600 \gamma \lambda \ln n + 16 \sqrt{\lambda / n}$, with
$\gamma = e^\varepsilon - 1 + \delta$, $\lambda = 1 + \ln(1/\delta')$, $R$ the risk under $\nu$ and
$\hat R_S$ the empirical risk on $S$:**
$$
\big|\mathbb{E}_{\omega \sim M(S)}[R(\omega) - \hat R_S(\omega)]\big| \le
600 (e^\varepsilon - 1 + \delta) \lambda \ln n + 16 \sqrt{\frac{\lambda}{n}}.
$$
For $\delta' \ge 1$ the probability claim is trivial; square roots of negative arguments are read
as $0$.

Source: V. Feldman and J. Vondrak, *High Probability Generalization Bounds for Uniformly Stable
Algorithms with Nearly Optimal Rate*, COLT 2019, arXiv:1902.10710, Theorem 4.10, in substance; O.
Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable Algorithms*, COLT
2020, arXiv:1910.07833, in substance, for the bound for uniformly stable algorithms. -/
theorem measureReal_abs_integral_risk_sub_empiricalRisk_le {n : ℕ} [NeZero n] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] {M : (Fin n → 𝒵) → Measure Ω} [∀ S, IsProbabilityMeasure (M S)]
    {ℓ : Ω → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ ω z, ℓ ω z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 ↦ ∫ ω, ℓ ω p.2 ∂(M p.1)) {ε δ δ' : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ' : 0 < δ')
    (hM : DifferentiallyPrivate hammingAdj M ε (ENNReal.ofReal δ)) :
    1 - δ' ≤ (Measure.pi fun _ : Fin n ↦ ν).real {S |
      |∫ ω, (risk ℓ ν ω - empiricalRisk ℓ S ω) ∂(M S)| ≤
        600 * (Real.exp ε - 1 + δ) * Real.log n * (1 + Real.log (1 / δ')) +
          16 * √((1 + Real.log (1 / δ')) / n)} := by
  have hz : ∀ z, Measurable fun ω ↦ ℓ ω z := fun z ↦ hℓ.comp (measurable_id.prodMk measurable_const)
  have h := highProbability_generalization_of_uniformlyStable ν (fun μ z ↦ ∫ ω, ℓ ω z ∂μ) M
    (Real.exp ε - 1 + δ) 1 δ' hδ' hmeas (fun S z ↦ ⟨(integral_mem_Icc (μ := M S) (hz z)
      (fun ω ↦ (hℓ01 ω z).1) (fun ω ↦ (hℓ01 ω z).2)).2.1, (integral_mem_Icc (μ := M S) (hz z)
      (fun ω ↦ (hℓ01 ω z).1) (fun ω ↦ (hℓ01 ω z).2)).2.2⟩)
    (isUniformlyStable_of_differentiallyPrivate hz hℓ01 hε hδ hM)
  refine h.trans (measureReal_mono fun S hS ↦ ?_)
  simp only [Set.mem_ofPred_eq, mul_one] at hS ⊢
  rwa [← risk_sub_empiricalRisk_eq ν (M S) hℓ hℓ01 S]

/-- **Generalization of private learners for $\varepsilon \le 1$. For a probability law $\nu$ on the
examples, $n \ge 1$, a randomized algorithm given by the probability laws $M(S)$ of its outputs and
$(\varepsilon, \delta)$-differentially private for samples differing in at most one example, with
$0 \le \varepsilon \le 1$ and $\delta \ge 0$, a jointly measurable loss with values in $[0, 1]$
whose average over the outputs is measurable in the sample and the example, and $\delta' > 0$: with
probability at least $1 - \delta'$ over $S \sim \nu^n$, the generalization gap $G(S)$ averaged over
the algorithm satisfies
$|G(S)| \le 1200 (\varepsilon + \delta) \lambda \ln n + 16 \sqrt{\lambda / n}$ with
$\lambda = 1 + \ln(1/\delta')$.** With $\delta = 0$ the first term is
$1200\, \varepsilon \lambda \ln n$. For $\delta' \ge 1$ the probability claim is trivial;
square roots of negative arguments are read as $0$.

Source: V. Feldman and J. Vondrak, *High Probability Generalization Bounds for Uniformly Stable
Algorithms with Nearly Optimal Rate*, COLT 2019, arXiv:1902.10710, Theorem 4.10, in substance. -/
theorem measureReal_abs_integral_risk_sub_empiricalRisk_le_of_le_one {n : ℕ} [NeZero n]
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] {M : (Fin n → 𝒵) → Measure Ω}
    [∀ S, IsProbabilityMeasure (M S)] {ℓ : Ω → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ ω z, ℓ ω z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 ↦ ∫ ω, ℓ ω p.2 ∂(M p.1)) {ε δ δ' : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ' : 0 < δ')
    (hM : DifferentiallyPrivate hammingAdj M ε (ENNReal.ofReal δ)) :
    1 - δ' ≤ (Measure.pi fun _ : Fin n ↦ ν).real {S |
      |∫ ω, (risk ℓ ν ω - empiricalRisk ℓ S ω) ∂(M S)| ≤
        1200 * (ε + δ) * Real.log n * (1 + Real.log (1 / δ')) +
          16 * √((1 + Real.log (1 / δ')) / n)} := by
  rcases le_or_gt 1 δ' with h1 | h1
  · exact (by linarith : 1 - δ' ≤ 0).trans measureReal_nonneg
  refine (measureReal_abs_integral_risk_sub_empiricalRisk_le ν hℓ hℓ01 hmeas hε hδ hδ' hM).trans
    (measureReal_mono fun S hS ↦ (Set.mem_ofPred_eq ▸ hS).trans ?_)
  have hexp : Real.exp ε - 1 ≤ 2 * ε := by
    have h := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_nonneg hε]; exact hε1)
    rw [abs_of_nonneg hε] at h
    exact (le_abs_self _).trans h
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlam : 0 ≤ 1 + Real.log (1 / δ') := by
    have : 0 ≤ Real.log (1 / δ') := Real.log_nonneg (by rw [le_div_iff₀ hδ']; linarith)
    linarith
  have : 600 * (Real.exp ε - 1 + δ) ≤ 1200 * (ε + δ) := by linarith
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hlog hlam)
  nlinarith

end CSLibExt.MachineLearning.GeneralizationBounds
