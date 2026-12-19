/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

/-!
# The maximal Wasserstein metric on return-distribution functions

For a real exponent `p` and return-distribution functions `η, μ`, the maximal Wasserstein metric
`maximalWasserstein p η μ` is the supremum, over all state–action pairs, of the Wasserstein
distances `MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein p` of their
components. It lies in `[0, ∞]`.

## Main statements

* `ReturnDistribution.exists_wasserstein_eq_maximalWasserstein`: on finite nonempty sets of
  states and actions, the supremum is attained, so it is a maximum.
* `ReturnDistribution.maximalWasserstein_self`, `ReturnDistribution.maximalWasserstein_comm`,
  `ReturnDistribution.maximalWasserstein_triangle` and
  `ReturnDistribution.eq_of_maximalWasserstein_eq_zero`: for `1 ≤ p`, the maximal Wasserstein
  metric is an extended metric on return-distribution functions. Each follows componentwise from
  the corresponding property of the Wasserstein distance.
* `ReturnDistribution.maximalWasserstein_lt_top`: on finite sets of states and actions, it is
  finite between return-distribution functions with finite `p`-th moments.

## References

* M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
  Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.2 and Lemma 2.
* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.3,
  Definition 2.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace ReturnDistribution

variable {S A : Type*}

/-- **Maximal Wasserstein metric.** Let $\mathcal{X}$ and $\mathcal{A}$ be sets of states and
actions, not necessarily finite or nonempty, and let $p$ be a real number. For return-distribution
functions $\eta$ and $\mu$, the maximal $p$-Wasserstein metric is
$\bar d_p(\eta, \mu) = \sup_{(x, a) \in \mathcal{X} \times \mathcal{A}}
W_p(\eta^{(x,a)}, \mu^{(x,a)}) \in [0, \infty]$, where $W_p$ is the Wasserstein distance of order
$p$ on Borel probability measures on $\mathbb{R}$ with the metric $|s - t|$,
$W_p(\nu, \nu') = \bigl(\inf_\pi \int |s - t|^p \, \pi(ds, dt)\bigr)^{1/p}$ over the couplings
$\pi$ of $\nu$ and $\nu'$, computed in $[0, \infty]$ with $1/0 = 0$ and $x^0 = 1$; the supremum is
taken in $[0, \infty]$, so it is $0$ when there is no state–action pair.

The metric properties hold for $1 \le p$ (`maximalWasserstein_self`, `maximalWasserstein_comm`,
`maximalWasserstein_triangle`, `eq_of_maximalWasserstein_eq_zero`); on finite nonempty sets the
supremum is a maximum (`exists_wasserstein_eq_maximalWasserstein`), and, for $1 \le p$, on finite
sets it is finite between return-distribution functions with finite $p$-th moments
(`maximalWasserstein_lt_top`).

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.2 (p. 3), with $1 \le p \le \infty$
(Section 3.1, p. 3); the case $p = \infty$ is not covered here, as $p$ is real: "Let
$\mathcal{Z}$ denote the space of value distributions with bounded moments. For two value
distributions $Z_1, Z_2 \in \mathcal{Z}$ we will make use of a maximal form of the Wasserstein
metric: $\bar d_p(Z_1, Z_2) := \sup_{x,a} d_p(Z_1(x, a), Z_2(x, a))$." The
finite exponents and finite sets of states and actions are those of M. Rowland, M. G. Bellemare,
W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement
Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.3, Definition 2 (p. 3), which defines the
supremum-$p$-Wasserstein metric, for $p \ge 1$, on $\mathscr{P}_p(\mathbb{R})^{\mathcal{X} \times
\mathcal{A}}$. -/
noncomputable def maximalWasserstein (p : ℝ) (η μ : ReturnDistribution S A) : ℝ≥0∞ :=
  ⨆ (x : S) (a : A), wasserstein p (η x a) (μ x a)

-- Each component distance is at most the maximal Wasserstein metric, for every exponent.
theorem wasserstein_le_maximalWasserstein (p : ℝ) (η μ : ReturnDistribution S A) (x : S) (a : A) :
    wasserstein p (η x a) (μ x a) ≤ maximalWasserstein p η μ :=
  le_iSup₂ (f := fun x a ↦ wasserstein p (η x a) (μ x a)) x a

/-- **The maximal Wasserstein metric is a maximum on finite sets.** Let $\mathcal{X}$ and
$\mathcal{A}$ be finite nonempty sets of states and actions and $p$ a real number. For
return-distribution functions $\eta$ and $\mu$ there is a state–action pair $(x, a)$ with
$W_p(\eta^{(x,a)}, \mu^{(x,a)}) = \bar d_p(\eta, \mu)$, so that
$\bar d_p(\eta, \mu) = \max_{(x, a) \in \mathcal{X} \times \mathcal{A}}
W_p(\eta^{(x,a)}, \mu^{(x,a)})$. -/
theorem exists_wasserstein_eq_maximalWasserstein [Finite S] [Finite A] [Nonempty S] [Nonempty A]
    (p : ℝ) (η μ : ReturnDistribution S A) :
    ∃ x a, wasserstein p (η x a) (μ x a) = maximalWasserstein p η μ := by
  obtain ⟨⟨x, a⟩, h⟩ := exists_eq_ciSup_of_finite
    (f := fun q : S × A ↦ wasserstein p (η q.1 q.2) (μ q.1 q.2))
  exact ⟨x, a, h.trans (iSup_prod (f := fun q : S × A ↦ wasserstein p (η q.1 q.2) (μ q.1 q.2)))⟩

/-- **The maximal Wasserstein metric vanishes on the diagonal.** Let $p > 0$. For every
return-distribution function $\eta$, $\bar d_p(\eta, \eta) = 0$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Lemma 2 (p. 3): "$\bar d_p$ is a metric over value
distributions", for $1 \le p \le \infty$ (Section 3.1) on the value distributions with bounded
moments (Section 3.2). The exponents $0 < p < 1$ and return-distribution functions without bounded
moments are derived here. -/
theorem maximalWasserstein_self {p : ℝ} (hp : 0 < p) (η : ReturnDistribution S A) :
    maximalWasserstein p η η = 0 := by
  simp [maximalWasserstein, wasserstein_self hp]

/-- **Symmetry of the maximal Wasserstein metric.** Let $p$ be a real number. For
return-distribution functions $\eta$ and $\mu$, $\bar d_p(\eta, \mu) = \bar d_p(\mu, \eta)$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Lemma 2 (p. 3): "$\bar d_p$ is a metric over value
distributions", for $1 \le p \le \infty$ (Section 3.1) on the value distributions with bounded
moments (Section 3.2). The other real exponents and return-distribution functions without bounded
moments are derived here. -/
theorem maximalWasserstein_comm (p : ℝ) (η μ : ReturnDistribution S A) :
    maximalWasserstein p η μ = maximalWasserstein p μ η := by
  simp only [maximalWasserstein, wasserstein_comm p (η _ _)]

/-- **Triangle inequality for the maximal Wasserstein metric.** Let $p \ge 1$. For
return-distribution functions $\eta$, $\mu$ and $\nu$,
$\bar d_p(\eta, \nu) \le \bar d_p(\eta, \mu) + \bar d_p(\mu, \nu)$, in $[0, \infty]$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Lemma 2 (p. 3): "$\bar d_p$ is a metric over value
distributions", on the value distributions with bounded moments (Section 3.2), whose proof
(Appendix B) checks only this inequality. Return-distribution functions without bounded moments,
with values in $[0, \infty]$, are derived here. -/
theorem maximalWasserstein_triangle {p : ℝ} (hp : 1 ≤ p) (η μ ν : ReturnDistribution S A) :
    maximalWasserstein p η ν ≤ maximalWasserstein p η μ + maximalWasserstein p μ ν := by
  refine iSup₂_le fun x a ↦ (wasserstein_triangle hp _ (μ x a) _).trans ?_
  exact add_le_add (wasserstein_le_maximalWasserstein p η μ x a)
    (wasserstein_le_maximalWasserstein p μ ν x a)

/-- **The maximal Wasserstein metric separates return-distribution functions.** Let $p \ge 1$. For
return-distribution functions $\eta$ and $\mu$, if $\bar d_p(\eta, \mu) = 0$ then $\eta = \mu$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Lemma 2 (p. 3): "$\bar d_p$ is a metric over value
distributions", on the value distributions with bounded moments (Section 3.2).
Return-distribution functions without bounded moments are derived here. -/
theorem eq_of_maximalWasserstein_eq_zero {p : ℝ} (hp : 1 ≤ p) {η μ : ReturnDistribution S A}
    (h : maximalWasserstein p η μ = 0) : η = μ := by
  funext x a
  refine eq_of_wasserstein_eq_zero hp (le_antisymm ?_ bot_le)
  exact h ▸ wasserstein_le_maximalWasserstein p η μ x a

/-- **The maximal Wasserstein metric is finite on finite moments.** Let $\mathcal{X}$ and
$\mathcal{A}$ be finite sets of states and actions and $1 \le p < \infty$. For
return-distribution functions $\eta$ and $\mu$ whose components all have finite $p$-th absolute
moments, $\bar d_p(\eta, \mu) < \infty$.

In Lean the moment condition is `HasFiniteMoment (ENNReal.ofReal p)`.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 2.3, Definition 2 (p. 3), which defines the
supremum-$p$-Wasserstein metric on $\mathscr{P}_p(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$
for finite $\mathcal{X}$ and $\mathcal{A}$. -/
theorem maximalWasserstein_lt_top [Finite S] [Finite A] {p : ℝ} (hp : 1 ≤ p)
    {η μ : ReturnDistribution S A} (hη : η.HasFiniteMoment (ENNReal.ofReal p))
    (hμ : μ.HasFiniteMoment (ENNReal.ofReal p)) :
    maximalWasserstein p η μ < ⊤ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    simpa using zero_lt_one.trans_le hp
  -- The `p`-th moment of a component, about the base point `0`.
  have moment (ν : ReturnDistribution S A) (hν : ν.HasFiniteMoment (ENNReal.ofReal p))
      (x : S) (a : A) : ∫⁻ t, edist (0 : ℝ) t ^ p ∂(ν x a : Measure ℝ) < ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top
      (hν.2.2 x a).eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)] at h
    simpa [edist_comm, edist_zero_right] using h
  have hfin (x : S) (a : A) : wasserstein p (η x a) (μ x a) < ⊤ :=
    wasserstein_lt_top hp 0 (moment η hη x a) (moment μ hμ x a)
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [maximalWasserstein]
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [maximalWasserstein]
  obtain ⟨x, a, h⟩ := exists_wasserstein_eq_maximalWasserstein p η μ
  exact h ▸ hfin x a

end ReturnDistribution

end Cslib.Algorithms.Lean.MarkovDecision
