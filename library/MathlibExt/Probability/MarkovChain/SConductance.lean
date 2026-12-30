/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# s-conductance and warm initial distributions

The ergodic flow of a transition kernel between two sets, the s-conductance of a transition kernel
with a probability measure, which ignores the sets of small measure, and the warm initial
distributions. Under an invariant probability measure of a Markov kernel, the flow out of a
measurable set equals the flow into it, so the s-conductance is an infimum over the sets of measure
at most one half; an initial distribution is warm exactly when it has a density bounded by the
warmth constant.
-/

public section

namespace MathlibExt.Probability.MarkovChain.SConductance

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α]

/-- **Ergodic flow.** Let $P$ be a transition kernel on a measurable space
$(\mathcal X, \mathcal B)$ and let $\pi$ be a measure on $\mathcal X$. For sets
$A, B \subseteq \mathcal X$, the ergodic flow from $A$ to $B$ is

$$
Q(A, B) = \int_A P(x, B)\, \pi(dx) \in [0, \infty];
$$

the ergodic flow out of a set $A \in \mathcal B$ is $Q(A, A^c)$.

The page writes $Q(A, A^c)$, $Q(A, A)$ and $Q(A^c, A)$; defining $Q(A, B)$ for any two sets is
introduced here. The definition does not require the page's assumptions that $P$ is a Markov
transition kernel, that $\pi$ is a probability measure invariant for $P$, and that $A$ and $B$ are
measurable.

Source: as defined on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`s-conductance-and-warm-start-mixing.md`,
which credits [L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume
algorithm* (§1)][lovasz1993random] (not read; unverified). -/
noncomputable def ergodicFlow (P : Kernel α α) (π : Measure α) (A B : Set α) : ℝ≥0∞ :=
  ∫⁻ x in A, P x B ∂π

/-- **$s$-conductance.** Let $P$ be a transition kernel on a measurable space
$(\mathcal X, \mathcal B)$, let $\pi$ be a probability measure on $\mathcal X$, let
$Q(A, A^c) = \int_A P(x, A^c)\, \pi(dx)$ be the ergodic flow out of a set $A$, and let
$s \in [0, 1/2)$ be a cutoff parameter. The $s$-conductance of $(P, \pi)$ is

$$
\Phi_s = \inf \left\{ \frac{Q(A, A^c)}{\min(\pi(A), \pi(A^c)) - s} :
  A \in \mathcal B,\ s < \pi(A) < 1 - s \right\};
$$

it ignores the measurable sets of measure at most $s$ or at least $1 - s$. For $s = 0$ the infimum
runs over the measurable sets $A$ with $0 < \pi(A) < 1$; the page notes that $\Phi_0$ recovers the
ordinary conductance $\Phi$.

Taking values in $[0, \infty]$, with the infimum of the empty set equal to $\infty$ (as when no
measurable set $A$ has $s < \pi(A) < 1 - s$), is introduced here. The definition does not require
the page's assumptions that $P$ is a Markov transition kernel and that $\pi$ is invariant for $P$.

Source: as defined on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`s-conductance-and-warm-start-mixing.md`,
which credits [L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume
algorithm* (§1)][lovasz1993random] (not read; unverified). -/
noncomputable def sConductance (P : Kernel α α) (π : ProbabilityMeasure α)
    (s : {s : ℝ≥0 // s < 2⁻¹}) : ℝ≥0∞ :=
  ⨅ (A : Set α) (_ : MeasurableSet A) (_ : ((s : ℝ≥0) : ℝ≥0∞) < (π : Measure α) A)
    (_ : (π : Measure α) A < 1 - ((s : ℝ≥0) : ℝ≥0∞)),
    ergodicFlow P π A Aᶜ / (min ((π : Measure α) A) ((π : Measure α) Aᶜ) - ((s : ℝ≥0) : ℝ≥0∞))

/-- **Warm initial distributions.** Let $\mu_0$ and $\pi$ be measures on a measurable space
$(\mathcal X, \mathcal B)$ and let $M \ge 0$ be a real constant. Then $\mu_0$ is $M$-warm with
respect to $\pi$ if $\mu_0(A) \le M\, \pi(A)$ for every $A \in \mathcal B$.

The definition does not require the page's assumptions that $\mu_0$ and $\pi$ are probability
measures and that $M \ge 1$.

Source: as defined on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`s-conductance-and-warm-start-mixing.md`,
which credits [L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume
algorithm* (§1)][lovasz1993random] (not read; unverified). -/
def IsWarm (μ₀ π : Measure α) (M : ℝ≥0) : Prop :=
  ∀ A, MeasurableSet A → μ₀ A ≤ M * π A

/-- **The ergodic flow as an integral.** Let $P$ be a transition kernel on a measurable space
$(\mathcal X, \mathcal B)$ and let $\pi$ be a measure on $\mathcal X$. For all sets
$A, B \subseteq \mathcal X$, the ergodic flow from $A$ to $B$ is the integral
$Q(A, B) = \int_A P(x, B)\, \pi(dx)$, a value in $[0, \infty]$.

Source: derived here. -/
theorem ergodicFlow_eq (P : Kernel α α) (π : Measure α) (A B : Set α) :
    ergodicFlow P π A B = ∫⁻ x in A, P x B ∂π := by
  rw [ergodicFlow]

/-- **The $s$-conductance as an infimum.** Let $P$ be a transition kernel on a measurable space
$(\mathcal X, \mathcal B)$, let $\pi$ be a probability measure on $\mathcal X$, let
$Q(A, A^c) = \int_A P(x, A^c)\, \pi(dx)$ be the ergodic flow out of a set $A$, and let
$s \in [0, 1/2)$. The $s$-conductance $\Phi_s$ of $(P, \pi)$ is the infimum in $[0, \infty]$ of
$Q(A, A^c) / (\min(\pi(A), \pi(A^c)) - s)$ over the sets $A \in \mathcal B$ with
$s < \pi(A) < 1 - s$, and it is $\infty$ when there is no such set.

Source: derived here. -/
theorem sConductance_eq_iInf (P : Kernel α α) (π : ProbabilityMeasure α)
    (s : {s : ℝ≥0 // s < 2⁻¹}) :
    sConductance P π s = ⨅ (A : Set α) (_ : MeasurableSet A)
      (_ : ((s : ℝ≥0) : ℝ≥0∞) < (π : Measure α) A)
      (_ : (π : Measure α) A < 1 - ((s : ℝ≥0) : ℝ≥0∞)),
      ergodicFlow P π A Aᶜ /
        (min ((π : Measure α) A) ((π : Measure α) Aᶜ) - ((s : ℝ≥0) : ℝ≥0∞)) := by
  rw [sConductance]

/-- **Warmth as a bound on every measurable set.** Let $\mu_0$ and $\pi$ be measures on a
measurable space $(\mathcal X, \mathcal B)$ and let $M \ge 0$ be a real constant. Then $\mu_0$ is
$M$-warm with respect to $\pi$ exactly when $\mu_0(A) \le M\, \pi(A)$ for every
$A \in \mathcal B$.

Source: derived here. -/
theorem isWarm_iff_forall {μ₀ π : Measure α} {M : ℝ≥0} :
    IsWarm μ₀ π M ↔ ∀ A, MeasurableSet A → μ₀ A ≤ M * π A :=
  Iff.rfl

/-- **The ergodic flow out of a set equals the flow into it.** Let $P$ be a Markov transition kernel
on a measurable space $(\mathcal X, \mathcal B)$, let $\pi$ be a finite measure on $\mathcal X$
invariant for $P$, and let $Q(A, B) = \int_A P(x, B)\, \pi(dx)$ be the ergodic flow. For every
$A \in \mathcal B$,

$$
Q(A, A^c) = \pi(A) - Q(A, A) = Q(A^c, A),
$$

even when $P$ is not reversible with respect to $\pi$, that is, when $Q(A, B) = Q(B, A)$ does not
hold for all $A, B \in \mathcal B$.

The theorem does not require the page's assumption that $\pi$ is a probability measure.

Source: as stated on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`s-conductance-and-warm-start-mixing.md`,
which credits [L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume
algorithm* (§1)][lovasz1993random] (not read; unverified). -/
theorem ergodicFlow_compl {P : Kernel α α} [IsMarkovKernel P] {π : Measure α} [IsFiniteMeasure π]
    (hπ : P.Invariant π) {A : Set α} (hA : MeasurableSet A) :
    ergodicFlow P π A Aᶜ = π A - ergodicFlow P π A A ∧
      ergodicFlow P π A Aᶜ = ergodicFlow P π Aᶜ A := by
  have hmA : Measurable fun x => P x A := P.measurable_coe hA
  have h1 : ergodicFlow P π A A + ergodicFlow P π A Aᶜ = π A := by
    rw [ergodicFlow, ergodicFlow, ← lintegral_add_left hmA]
    simp_rw [prob_add_prob_compl hA]
    rw [setLIntegral_const, one_mul]
  have h2 : ergodicFlow P π A A + ergodicFlow P π Aᶜ A = π A := by
    rw [ergodicFlow, ergodicFlow, lintegral_add_compl _ hA,
      ← Measure.bind_apply hA P.measurable.aemeasurable, Kernel.Invariant.def hπ]
  have hfin : ergodicFlow P π A A ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top π A) (h1 ▸ le_self_add)
  refine ⟨?_, (ENNReal.add_right_inj hfin).1 (h1.trans h2.symm)⟩
  rw [← h1, ENNReal.add_sub_cancel_left hfin]

-- A number `a` with `s < a ≤ 1/2` has `a < 1 - s`, and the smaller of `a` and `1 - a` is `a`.
private theorem lt_one_sub_of_le_half {a s : ℝ≥0∞} (hs : s < a) (ha : a ≤ 2⁻¹) :
    a < 1 - s ∧ min a (1 - a) = a := by
  have hs2 : s < 2⁻¹ := hs.trans_le ha
  refine ⟨lt_tsub_iff_right.2 ?_, min_eq_left ?_⟩
  · calc a + s < 2⁻¹ + 2⁻¹ :=
          ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (by simp) ha) ha hs2
      _ = 1 := ENNReal.inv_two_add_inv_two
  · calc a ≤ 2⁻¹ := ha
      _ = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - a := tsub_le_tsub_left ha 1

-- A number `a` with `a < 1 - s` and `1/2 < a` has `s < 1 - a ≤ 1/2`, and the smaller of `a` and
-- `1 - a` is `1 - a`.
private theorem compl_of_half_lt {a s : ℝ≥0∞} (h : a < 1 - s) (h2 : 2⁻¹ < a) :
    s < 1 - a ∧ 1 - a ≤ 2⁻¹ ∧ min a (1 - a) = 1 - a := by
  have hle : 1 - a ≤ 2⁻¹ :=
    calc 1 - a ≤ 1 - 2⁻¹ := tsub_le_tsub_left h2.le 1
      _ = 2⁻¹ := ENNReal.one_sub_inv_two
  refine ⟨lt_tsub_iff_right.2 ?_, hle, min_eq_right (hle.trans h2.le)⟩
  rw [add_comm]
  exact lt_tsub_iff_right.1 h

/-- **The $s$-conductance over the sets of measure at most one half.** Let $P$ be a Markov
transition kernel on a measurable space $(\mathcal X, \mathcal B)$ with an invariant probability
measure $\pi$, let $Q(A, A^c) = \int_A P(x, A^c)\, \pi(dx)$ be the ergodic flow out of a set $A$,
let $s \in [0, 1/2)$, and let

$$
\Phi_s = \inf \left\{ \frac{Q(A, A^c)}{\min(\pi(A), \pi(A^c)) - s} :
  A \in \mathcal B,\ s < \pi(A) < 1 - s \right\}
$$

be the $s$-conductance of $(P, \pi)$. The infimum may be restricted to the sets with
$s < \pi(A) \le 1/2$, whose denominator is $\pi(A) - s > 0$:

$$
\Phi_s = \inf \left\{ \frac{Q(A, A^c)}{\pi(A) - s} : A \in \mathcal B,\ s < \pi(A) \le 1/2 \right\},
$$

where an empty infimum is $\infty$ on both sides.

Source: as stated on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`s-conductance-and-warm-start-mixing.md`,
which credits [L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume
algorithm* (§1)][lovasz1993random] (not read; unverified). -/
theorem sConductance_eq_iInf_le_half {P : Kernel α α} [IsMarkovKernel P]
    {π : ProbabilityMeasure α} (hπ : P.Invariant π) (s : {s : ℝ≥0 // s < 2⁻¹}) :
    sConductance P π s = ⨅ (A : Set α) (_ : MeasurableSet A)
      (_ : ((s : ℝ≥0) : ℝ≥0∞) < (π : Measure α) A) (_ : (π : Measure α) A ≤ 2⁻¹),
      ergodicFlow P π A Aᶜ / ((π : Measure α) A - ((s : ℝ≥0) : ℝ≥0∞)) := by
  rw [sConductance]
  -- The flow out of a measurable set equals the flow into it (`ergodicFlow_compl`), so a set of
  -- measure above one half may be replaced by its complement.
  refine le_antisymm (le_iInf₂ fun A hA => le_iInf₂ fun hs hle => ?_)
    (le_iInf₂ fun A hA => le_iInf₂ fun hs hlt => ?_)
  · obtain ⟨hlt, hmin⟩ := lt_one_sub_of_le_half hs hle
    refine (iInf₂_le A hA).trans ((iInf₂_le hs hlt).trans ?_)
    rw [prob_compl_eq_one_sub hA, hmin]
  · by_cases hle : (π : Measure α) A ≤ 2⁻¹
    · obtain ⟨-, hmin⟩ := lt_one_sub_of_le_half hs hle
      refine (iInf₂_le A hA).trans ((iInf₂_le hs hle).trans ?_)
      rw [prob_compl_eq_one_sub hA, hmin]
    · obtain ⟨hs', hle', hmin⟩ := compl_of_half_lt hlt (not_le.1 hle)
      rw [← prob_compl_eq_one_sub hA] at hs' hle'
      refine (iInf₂_le Aᶜ hA.compl).trans ((iInf₂_le hs' hle').trans ?_)
      rw [compl_compl, ← (ergodicFlow_compl hπ hA).2, prob_compl_eq_one_sub hA, hmin]

/-- **Warm initial distributions have bounded densities.** Let $\mu_0$ and $\pi$ be σ-finite
measures on a measurable space $(\mathcal X, \mathcal B)$ and let $M \ge 0$ be a real constant.
Then $\mu_0$ is $M$-warm with respect to $\pi$, that is, $\mu_0(A) \le M\, \pi(A)$ for every
$A \in \mathcal B$, if and only if $\mu_0$ is absolutely continuous with respect to $\pi$ and the
essential supremum with respect to $\pi$ of the density $d\mu_0 / d\pi$, its $L^\infty(\pi)$ norm,
is at most $M$.

The theorem does not require the page's assumptions that $\mu_0$ and $\pi$ are probability measures
and that $M \ge 1$.

Source: as stated on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`s-conductance-and-warm-start-mixing.md`,
which credits [L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume
algorithm* (§1)][lovasz1993random] (not read; unverified). -/
theorem isWarm_iff {μ₀ π : Measure α} [SigmaFinite μ₀] [SigmaFinite π] {M : ℝ≥0} :
    IsWarm μ₀ π M ↔ μ₀ ≪ π ∧ essSup (μ₀.rnDeriv π) π ≤ M := by
  constructor
  · intro h
    have hac : μ₀ ≪ π := Measure.AbsolutelyContinuous.mk fun A hA h0 =>
      le_antisymm ((h A hA).trans (by rw [h0, mul_zero])) zero_le
    refine ⟨hac, essSup_le_of_ae_le _ ?_⟩
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun A hA _ => ?_
    rw [Measure.setLIntegral_rnDeriv' hac hA, setLIntegral_const]
    exact h A hA
  · rintro ⟨hac, hle⟩ A hA
    rw [← Measure.setLIntegral_rnDeriv' hac hA, ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae ((ENNReal.ae_le_essSup _).mono fun x hx =>
      hx.trans hle))

end MathlibExt.Probability.MarkovChain.SConductance
