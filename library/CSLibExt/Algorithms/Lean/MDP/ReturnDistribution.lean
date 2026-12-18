/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF

/-! # Return-distribution functions

A return-distribution function assigns a Borel probability law on `ℝ` to each state–action
pair. The laws need not be realized by any prescribed policy or on a common probability space.
For the state–action family and its name, see Rowland, Bellemare, Dabney, Munos and Teh,
*An Analysis of Categorical Distributional Reinforcement Learning* (AISTATS 2018),
[arXiv:1802.08163v1](https://arxiv.org/abs/1802.08163v1), §2.2, equation (2).

The moment restriction is separate from the family of laws. Rowland et al., §2.3, Definition 2,
use componentwise finite moments for their Wasserstein domain; here we explicitly restrict to
finite exponents at least one and use absolute moments. The mean agrees with the expectation
when the component law has a finite first absolute moment, while the cumulative distribution
function requires no moment assumption.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Return-distribution function.** Let $\mathcal{X}$ and $\mathcal{A}$ be sets of states and
actions, not necessarily finite or nonempty, and write $\mathscr{P}(\mathbb{R})$ for the set of
Borel probability measures on $\mathbb{R}$. A *return-distribution function* is a family
$\eta = (\eta^{(x,a)})_{(x,a) \in \mathcal{X} \times \mathcal{A}}$ of elements of
$\mathscr{P}(\mathbb{R})$, one for each state–action pair; the set of them is
$\mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$.

The family is curried: `η s a : ProbabilityMeasure ℝ` is the law $\eta^{(s,a)}$.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of
Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, which works
with finite spaces, "We consider a Markov decision process (MDP) with a finite state space
$\mathcal{X}$, a finite action space $\mathcal{A}$, and a transition kernel
$p : \mathcal{X} \times \mathcal{A} \to \mathscr{P}(\mathbb{R} \times \mathcal{X})$ that defines a
joint distribution over immediate reward and next state given a current state-action pair."
(Section 2.1, p. 2), and names the family of the return laws of a policy: "Although Bellemare et
al. [2017a] referred to the object $\eta_\pi$ as a *value distribution*, here we favour the more
technically correct name *return distribution function*, to highlight that $\eta_\pi$ is a
function mapping state-action pairs to probability distributions over returns." (Section 2.2,
p. 2). <https://arxiv.org/abs/1802.08163v1> -/
abbrev ReturnDistribution (S A : Type*) := S → A → ProbabilityMeasure ℝ

namespace ReturnDistribution

variable {S A : Type*}

/-- `η.HasFiniteMoment q` holds exactly when $1 \le q < \infty$ and, for every state $s$ and action
$a$, the absolute moment $\int |x|^q\,\eta(s,a)(dx)$ is finite. For an admissible $q$, this
finiteness is expressed by `MemLp id q (η s a : Measure ℝ)`, with real exponent `q.toReal` in the
integral. The predicate is false for $q < 1$ or $q = \infty$, even for bounded laws. -/
def HasFiniteMoment (η : ReturnDistribution S A) (q : ℝ≥0∞) : Prop :=
  1 ≤ q ∧ q < ∞ ∧ ∀ s a, MemLp (id : ℝ → ℝ) q (η s a : Measure ℝ)

/-- At an admissible exponent, the moment condition is exactly integrability of `|x| ^ q`
under every component law. -/
theorem hasFiniteMoment_iff_integrable_abs_rpow (η : ReturnDistribution S A) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqfin : q < ∞) :
    η.HasFiniteMoment q ↔
      ∀ s a, Integrable (fun x : ℝ ↦ |x| ^ q.toReal) (η s a : Measure ℝ) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  simp only [HasFiniteMoment, hq, hqfin, true_and]
  refine forall_congr' fun s ↦ forall_congr' fun a ↦ ?_
  simpa only [id_eq, Real.norm_eq_abs] using
    (integrable_norm_rpow_iff (f := id) (μ := (η s a : Measure ℝ))
      measurable_id.aestronglyMeasurable hq0 hqfin.ne).symm

/-- A finite first absolute moment is precisely integrability of the identity in each law. -/
theorem hasFiniteMoment_one_iff (η : ReturnDistribution S A) :
    η.HasFiniteMoment 1 ↔ ∀ s a, Integrable (id : ℝ → ℝ) (η s a : Measure ℝ) := by
  simp only [HasFiniteMoment, le_refl, ENNReal.one_lt_top, true_and, memLp_one_iff_integrable]

/-- Finite absolute moments on probability laws imply all lower absolute moments of order at
least one. -/
theorem HasFiniteMoment.mono {η : ReturnDistribution S A} {p q : ℝ≥0∞}
    (hη : η.HasFiniteMoment q) (hp : 1 ≤ p) (hpq : p ≤ q) : η.HasFiniteMoment p :=
  ⟨hp, hpq.trans_lt hη.2.1, fun s a ↦ (hη.2.2 s a).mono_exponent hpq⟩

/-- The mean at state $s$ and action $a$ is the Bochner integral $\int x\,\eta(s,a)(dx)$. It is the
expectation when the identity is integrable under that component law. Otherwise Mathlib's Bochner
integral returns $0$ at that component, not a finite expectation. -/
noncomputable def mean (η : ReturnDistribution S A) : S → A → ℝ :=
  fun s a ↦ ∫ x, x ∂(η s a : Measure ℝ)

/-- The cumulative distribution function of the law at $(s, a)$ is Mathlib's
`ProbabilityTheory.cdf`, bundled as a Stieltjes function. At $t \in \mathbb{R}$ its real value
equals $\eta(s,a)((-\infty,t])$, the mass of the closed lower half-line. -/
noncomputable def cdf (η : ReturnDistribution S A) (s : S) (a : A) : StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (η s a : Measure ℝ)

/-- Evaluating the CDF gives the mass of the closed lower half-line. -/
theorem cdf_apply (η : ReturnDistribution S A) (s : S) (a : A) (t : ℝ) :
    η.cdf s a t = (η s a : Measure ℝ).real (Iic t) :=
  ProbabilityTheory.cdf_eq_real (η s a : Measure ℝ) t

/-- A deterministic return table gives the Dirac law at each tabulated return. -/
noncomputable def deterministic (r : S → A → ℝ) : ReturnDistribution S A :=
  fun s a ↦ ⟨Measure.dirac (r s a), inferInstance⟩

/-- Deterministic return tables have finite absolute moments at every admissible exponent. -/
theorem hasFiniteMoment_deterministic (r : S → A → ℝ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqfin : q < ∞) : (deterministic r).HasFiniteMoment q :=
  ⟨hq, hqfin, fun _ _ ↦ memLp_dirac (by simp)⟩

@[simp]
theorem mean_deterministic (r : S → A → ℝ) (s : S) (a : A) :
    (deterministic r).mean s a = r s a :=
  integral_dirac id (r s a)

@[simp]
theorem cdf_deterministic (r : S → A → ℝ) (s : S) (a : A) (t : ℝ) :
    (deterministic r).cdf s a t = if r s a ≤ t then 1 else 0 := by
  by_cases h : r s a ≤ t <;>
    simp [cdf_apply, measureReal_def, deterministic, h]

end ReturnDistribution
end Cslib.Algorithms.Lean.MarkovDecision
