/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile

/-!
# The quantile projection

For an integer `N ≥ 1`, a quantile distribution is the uniform probability measure
`(1/N) ∑ᵢ δ_{θᵢ}` on `N` real atoms `θ₀, …, θ_{N-1}`. The quantile projection of a Borel
probability measure `ν` on `ℝ` is the quantile distribution whose atoms are the values of the
quantile function `F_ν⁻¹` (`ProbabilityTheory.cdfQuantile`) at the quantile midpoints
`(2i + 1)/(2N)`, `i = 0, …, N - 1`.

## Main definitions

* `quantileDistribution`: the uniform probability measure on `N` real atoms.
* `quantileProj`: the quantile projection of a Borel probability measure on `ℝ`.

## Main statements

* `quantileProj_dirac`: the quantile projection fixes Dirac masses.

## References

* W. Dabney, M. Rowland, M. G. Bellemare and R. Munos, *Distributional Reinforcement Learning
  With Quantile Regression*, AAAI 2018, pp. 2892–2901.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExt.Probability.QuantileProjection

variable {N : ℕ} [NeZero N]

/-- **Quantile distribution.** Let $N \ge 1$ be an integer. For real numbers
$\theta_1, \dots, \theta_N$, the quantile distribution with atoms $\theta_1, \dots, \theta_N$ is the
uniform probability distribution $\frac1N \sum_{i=1}^N \delta_{\theta_i}$ on $\mathbb{R}$.

The atoms need not be distinct: an atom repeated $k$ times has mass $k/N$. In Lean the atoms are
indexed by `Fin N`, from $0$ to $N - 1$.

Source: W. Dabney, M. Rowland, M. G. Bellemare and R. Munos, *Distributional Reinforcement Learning
With Quantile Regression*, AAAI 2018, p. 2894: "we take uniform weights, so that $q_i = 1/N$ for
each $i = 1, \dots, N$. Effectively, our new approximation aims to estimate quantiles of the target
distribution. Accordingly, we will call it a quantile distribution, and let $\mathcal{Z}_Q$ be the
space of quantile distributions for fixed $N$." The source's quantile distributions are value
distributions: one "maps each state-action pair $(x, a)$ to a uniform probability distribution
supported on $\{\theta_i(x, a)\}$. That is, $Z_\theta(x, a) := \frac1N \sum_{i=1}^N
\delta_{\theta_i(x, a)}$, (7)" (p. 2894). Here a quantile distribution is a single law. -/
noncomputable def quantileDistribution (θ : Fin N → ℝ) : ProbabilityMeasure ℝ :=
  ⟨(N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (θ i), ⟨by
    simpa using ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne N) (ENNReal.natCast_ne_top N)⟩⟩

@[simp] theorem coe_quantileDistribution (θ : Fin N → ℝ) :
    (quantileDistribution θ : Measure ℝ) = (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (θ i) :=
  rfl

-- Every quantile midpoint `(2i + 1)/(2N)`, for `i : Fin N`, lies in `(0, 1)`.
theorem quantileMidpoint_mem_Ioo (i : Fin N) :
    (2 * (i : ℝ) + 1) / (2 * N) ∈ Ioo (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

/-- **Quantile projection.** Let $N \ge 1$ be an integer and let
$\hat\tau_i = \frac{2i - 1}{2N}$ for $1 \le i \le N$ be the quantile midpoints. For a Borel
probability measure $\nu$ on $\mathbb{R}$ with quantile function
$F_\nu^{-1}(u) = \inf \lbrace x \in \mathbb{R} : u \le F_\nu(x) \rbrace$ for $u \in (0, 1)$, the
quantile projection of $\nu$ is the quantile distribution
$\Pi_{W_1} \nu = \frac1N \sum_{i=1}^N \delta_{F_\nu^{-1}(\hat\tau_i)}$; every midpoint
$\hat\tau_i$ lies in $(0, 1)$.

The quantile function is `ProbabilityTheory.cdfQuantile`, which is the infimum above for
$u \in (0, 1)$ and $0$ outside $(0, 1)$; the midpoints lie in $(0, 1)$
(`quantileMidpoint_mem_Ioo`), so only the infimum is used. In Lean the atom of index `i : Fin N`
is at the level $(2i + 1)/(2N)$, the midpoint $\hat\tau_{i+1}$. No moment condition on $\nu$ is
needed.

Source: W. Dabney, M. Rowland, M. G. Bellemare and R. Munos, *Distributional Reinforcement Learning
With Quantile Regression*, AAAI 2018. They define the projection as a minimizer,
"$\Pi_{W_1} Z := \arg\min_{Z_\theta \in \mathcal{Z}_Q} W_1(Z, Z_\theta)$" (p. 2895), for "a
distribution with bounded first moment" (p. 2895), write "These quantile midpoints will be denoted
by $\hat\tau_i = \frac{\tau_{i-1} + \tau_i}{2}$ for $1 \le i \le N$." (p. 2895), with
$\tau_i = i/N$, and use the resulting formula in the proof of their Lemma 4: "we have that
$\Pi_{W_1} \nu_k = \sum_{i=1}^n \frac1n \delta_{F_{\nu_k}^{-1}(\frac{2i-1}{2n})}$" (p. 2901).
Here the formula is the definition, for every Borel probability measure on $\mathbb{R}$. -/
noncomputable def quantileProj (N : ℕ) [NeZero N] (ν : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ :=
  quantileDistribution fun i : Fin N ↦
    cdfQuantile (ν : Measure ℝ) ((2 * (i : ℝ) + 1) / (2 * N))

theorem quantileProj_eq (ν : ProbabilityMeasure ℝ) :
    quantileProj N ν =
      quantileDistribution fun i : Fin N ↦
        cdfQuantile (ν : Measure ℝ) ((2 * (i : ℝ) + 1) / (2 * N)) :=
  rfl

-- The quantile function of a Dirac mass is constant on `(0, 1)`.
private theorem cdfQuantile_dirac (c : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile (Measure.dirac c) u = c := by
  have key : ∀ x : ℝ, cdfQuantile (Measure.dirac c) u ≤ x ↔ c ≤ x := by
    intro x
    rw [cdfQuantile_le_iff _ hu, cdf_eq_real]
    by_cases hx : c ≤ x
    · simp [hx, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, hu.2.le]
    · simp [hx, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, hu.1]
  exact le_antisymm ((key c).2 le_rfl) ((key _).1 le_rfl)

/-- **The quantile projection fixes Dirac masses.** For every integer $N \ge 1$ and every
$c \in \mathbb{R}$, the quantile projection of the Dirac mass $\delta_c$ is $\delta_c$:
$\Pi_{W_1} \delta_c = \delta_c$. -/
theorem quantileProj_dirac {c : ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : (ν : Measure ℝ) = Measure.dirac c) : quantileProj N ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  have h (i : Fin N) : cdfQuantile (Measure.dirac c) ((2 * (i : ℝ) + 1) / (2 * N)) = c :=
    cdfQuantile_dirac c (quantileMidpoint_mem_Ioo i)
  rw [quantileProj_eq, coe_quantileDistribution, hν]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne N) (ENNReal.natCast_ne_top N), one_smul]

end MathlibExt.Probability.QuantileProjection
