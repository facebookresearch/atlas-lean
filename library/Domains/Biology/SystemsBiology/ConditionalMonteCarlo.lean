/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Conditional Monte Carlo estimator of reaction-network distributions

The conditional Monte Carlo (split-path) estimator of the law of a stochastic reaction network at
time `t` simulates `n` independent paths up to time `t - h` and, from the endpoint of each, `m`
continuations up to time `t` that are conditionally independent given that endpoint; it averages
the indicators that the continuations end in a state `x`. This module models the scheme on a
countable state space by the law of the state at time `t - h` and the law of the state at time `t`
given the state at time `t - h`. For `n, m ≥ 1` it proves that the estimator is unbiased and,
for independent groups, that its integrated mean squared error is `1 / n` times
`1 / m + (1 - 1 / m) q - ∑ₓ p(x)²`, with `p` the law at time `t` and `q` the probability that two
continuations from one endpoint end in the same state. The reaction-network dynamics behind these
laws, the cost of the scheme and the optimisation of `m` and `h` are not treated here.

## Conventions

- The state space `S` is countable with measurable singletons, so every set of states, and every
  set of finite tuples of states, is measurable.
- A scheme records the law of the state at time `t - h` (`prefixLaw`) and, for each state `y`, the
  law of the state at time `t` given the state `y` at time `t - h` (`transition`), all probability
  measures. The law at time `t` is `prefixLaw.bind transition`, and the law of the endpoints of
  the `m` continuations of one path is `prefixLaw.bind (fun y ↦ Measure.pi fun _ ↦ transition y)`.
- The simulated groups are random variables `X : Fin n → Ω → Fin m → S`, measurable, with the
  group law, and independent (`ProbabilityTheory.iIndepFun`).

## References

* [D. F. Anderson and K. W. Ehlert, *Conditional Monte Carlo for Reaction
  Networks*][anderson2022conditional] (not read; unverified).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.SystemsBiology.ConditionalMonteCarlo

/-- **Split-path scheme.** For a set $S$ of states, a split-path scheme consists of a
probability measure $\nu_{t-h}$ on $S$, the law of the state $X(t - h)$ of the process at the
split time $t - h$, and for each state $y$ a probability measure $K_y$ on $S$, the law of the
state $X(t)$ at the final time $t$ given $X(t - h) = y$. Describing the process by these two laws
is introduced here.

Source: as defined on the repository page *Conditional Monte Carlo estimator of reaction-network
distributions* (`conditional-monte-carlo-estimator-of-reaction-network-distributions.md` in
`monte-carlo-estimation-for-stochastic-reaction-networks` in
`mathematical-programming-bounds-for-the-cme` under
`graph/roadmap/Biology/systems-biology/stochastic-reaction-networks`), which credits
[D. F. Anderson and K. W. Ehlert, *Conditional Monte Carlo for Reaction Networks*
(estimator definition (Introduction) and the mean integrated squared error
theorem)][anderson2022conditional] (not read; unverified). -/
structure SplitPathScheme (S : Type*) [MeasurableSpace S] where
  /-- The law $\nu_{t-h}$ of the state at the split time. -/
  prefixLaw : Measure S
  /-- The law $K_y$ of the state at the final time given the state $y$ at the split time. -/
  transition : S → Measure S
  /-- The law at the split time is a probability measure. -/
  isProbabilityMeasure_prefixLaw : IsProbabilityMeasure prefixLaw
  /-- Each law at the final time is a probability measure. -/
  isProbabilityMeasure_transition : ∀ y, IsProbabilityMeasure (transition y)

variable {S : Type*} [MeasurableSpace S]

namespace SplitPathScheme

variable (C : SplitPathScheme S)

-- The law at the split time is a probability measure.
instance instIsProbabilityMeasurePrefixLaw : IsProbabilityMeasure C.prefixLaw :=
  C.isProbabilityMeasure_prefixLaw

-- The laws at the final time are probability measures.
instance instIsProbabilityMeasureTransition (y : S) : IsProbabilityMeasure (C.transition y) :=
  C.isProbabilityMeasure_transition y

/-- **Law at the final time.** For a split-path scheme on a set $S$ of states, with law
$\nu_{t-h}$ of the state at the split time $t - h$ and laws $K_y$ of the state at the final time
$t$ given the state $y$ at the split time, the law $p_t$ of the state at the final time:
$p_t(A) = \int K_y(A)\, d\nu_{t-h}(y)$ for every measurable set $A$ of states. This holds when
$y \mapsto K_y$ is measurable, as it is when $S$ is countable with measurable singletons; when
$y \mapsto K_y$ is not almost everywhere measurable, $p_t$ is the zero measure.

Source: as defined on the repository page *Conditional Monte Carlo estimator of reaction-network
distributions* (`conditional-monte-carlo-estimator-of-reaction-network-distributions.md` in
`monte-carlo-estimation-for-stochastic-reaction-networks` in
`mathematical-programming-bounds-for-the-cme` under
`graph/roadmap/Biology/systems-biology/stochastic-reaction-networks`), which credits
[D. F. Anderson and K. W. Ehlert, *Conditional Monte Carlo for Reaction Networks*
(estimator definition (Introduction) and the mean integrated squared error
theorem)][anderson2022conditional] (not read; unverified). -/
@[expose] noncomputable def marginal : Measure S := C.prefixLaw.bind C.transition

/-- **Law of a group of continuations.** For a split-path scheme on a set $S$ of states,
with law $\nu_{t-h}$ of the state at the split time $t - h$ and laws $K_y$ of the state at the
final time $t$ given the state $y$ at the split time, and a number $m$ of continuations, the law
on $S^m$ of the final states $(X_1(t), \dots, X_m(t))$ of $m$ continuations of one path that are
conditionally independent given its state at the split time: the state $y$ at the split time has
law $\nu_{t-h}$, and given $y$ the final states are independent with law $K_y$, so the law is
$A \mapsto \int K_y^{\otimes m}(A)\, d\nu_{t-h}(y)$ on measurable sets $A$. This holds when
$y \mapsto K_y^{\otimes m}$ is measurable, as it is when $S$ is countable with measurable
singletons; when that map is not almost everywhere measurable, the law is the zero measure.

Source: as defined on the repository page *Conditional Monte Carlo estimator of reaction-network
distributions* (`conditional-monte-carlo-estimator-of-reaction-network-distributions.md` in
`monte-carlo-estimation-for-stochastic-reaction-networks` in
`mathematical-programming-bounds-for-the-cme` under
`graph/roadmap/Biology/systems-biology/stochastic-reaction-networks`), which credits
[D. F. Anderson and K. W. Ehlert, *Conditional Monte Carlo for Reaction Networks*
(estimator definition (Introduction) and the mean integrated squared error
theorem)][anderson2022conditional] (not read; unverified). -/
@[expose] noncomputable def groupLaw (m : ℕ) : Measure (Fin m → S) :=
  C.prefixLaw.bind fun y ↦ Measure.pi fun _ : Fin m ↦ C.transition y

/-- **Coalescence probability.** For a split-path scheme on a set $S$ of states, the
probability $P(X_{11}(t) = X_{12}(t))$ that two continuations $X_{11}$ and $X_{12}$ sharing the
path up to the split time end in the same state at the final time $t$: the measure, under the law
of a group of two continuations, of the set of pairs of equal states.

Source: as defined on the repository page *Conditional Monte Carlo estimator of reaction-network
distributions* (`conditional-monte-carlo-estimator-of-reaction-network-distributions.md` in
`monte-carlo-estimation-for-stochastic-reaction-networks` in
`mathematical-programming-bounds-for-the-cme` under
`graph/roadmap/Biology/systems-biology/stochastic-reaction-networks`), which credits
[D. F. Anderson and K. W. Ehlert, *Conditional Monte Carlo for Reaction Networks*
(estimator definition (Introduction) and the mean integrated squared error
theorem)][anderson2022conditional] (not read; unverified). -/
@[expose] noncomputable def coalescenceProb : ℝ := (C.groupLaw 2).real {f | f 0 = f 1}

end SplitPathScheme

open scoped Classical in
/-- **Conditional Monte Carlo estimator.** For numbers $n$ and $m$ of paths and continuations and
final states $X_{ij}$ of the $j$-th continuation of the $i$-th path, the estimate of the
probability of a state $x$:

$$\hat p(x) = \frac1n \sum_{i=1}^n \frac1m \sum_{j=1}^m \mathbf 1\{X_{ij} = x\},$$

where $\mathbf 1\{X_{ij} = x\}$ is $1$ when $X_{ij} = x$ and $0$ otherwise. When $n = 0$ or
$m = 0$ the sums are empty and the estimate is $0$; this convention is introduced here.

Source: as defined on the repository page *Conditional Monte Carlo estimator of reaction-network
distributions* (`conditional-monte-carlo-estimator-of-reaction-network-distributions.md` in
`monte-carlo-estimation-for-stochastic-reaction-networks` in
`mathematical-programming-bounds-for-the-cme` under
`graph/roadmap/Biology/systems-biology/stochastic-reaction-networks`), which credits
[D. F. Anderson and K. W. Ehlert, *Conditional Monte Carlo for Reaction Networks*
(estimator definition (Introduction) and the mean integrated squared error
theorem)][anderson2022conditional] (not read; unverified). -/
@[expose] noncomputable def estimator {n m : ℕ} (X : Fin n → Fin m → S) (x : S) : ℝ :=
  1 / (n : ℝ) * ∑ i, 1 / (m : ℝ) * ∑ j, if X i j = x then (1 : ℝ) else 0

variable [MeasurableSingletonClass S] [Countable S]

namespace SplitPathScheme

variable (C : SplitPathScheme S)

-- The law at the final time, set by set.
private theorem marginal_apply (s : Set S) : C.marginal s = ∫⁻ y, C.transition y s ∂C.prefixLaw :=
  Measure.bind_apply (Set.to_countable s).measurableSet (measurable_of_countable _).aemeasurable

-- The law at the final time is a probability measure.
instance instIsProbabilityMeasureMarginal : IsProbabilityMeasure C.marginal :=
  isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (Filter.Eventually.of_forall fun y ↦ C.isProbabilityMeasure_transition y)

-- The law of a group of continuations is a probability measure.
instance instIsProbabilityMeasureGroupLaw (m : ℕ) : IsProbabilityMeasure (C.groupLaw m) :=
  isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

-- Each continuation of a group ends with the law at the final time.
private theorem groupLaw_map_eval {m : ℕ} (j : Fin m) :
    (C.groupLaw m).map (fun f ↦ f j) = C.marginal := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply j) hs, groupLaw,
    Measure.bind_apply (hs.preimage (measurable_pi_apply j))
      (measurable_of_countable _).aemeasurable, marginal_apply]
  congr 1
  funext y
  exact (measurePreserving_eval (fun _ : Fin m ↦ C.transition y) j).measure_preimage
    hs.nullMeasurableSet

end SplitPathScheme

-- Two independent random states agree with probability `∑ₓ P(U = x) P(V = x)`.
private theorem measure_eq_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : Ω → S}
    (hU : Measurable U) (hV : Measurable V) (hUV : IndepFun U V P) :
    P {ω | U ω = V ω} = ∑' x, P (U ⁻¹' {x}) * P (V ⁻¹' {x}) := by
  have hset : {ω | U ω = V ω} = ⋃ x, U ⁻¹' {x} ∩ V ⁻¹' {x} := by
    ext ω
    simp [eq_comm]
  rw [hset, measure_iUnion]
  · congr 1
    funext x
    exact hUV.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x)
      (measurableSet_singleton x)
  · intro x y hxy
    exact Set.disjoint_left.2 fun ω h1 h2 ↦ hxy (h1.1.symm.trans h2.1)
  · exact fun x ↦ (hU (measurableSet_singleton x)).inter (hV (measurableSet_singleton x))

namespace SplitPathScheme

variable (C : SplitPathScheme S)

-- Two distinct continuations of one group end in the same state with probability
-- `∫ ∑ₓ K_y{x}² dν(y)`.
private theorem groupLaw_coincide {m : ℕ} {j l : Fin m} (hjl : j ≠ l) :
    C.groupLaw m {f | f j = f l} = ∫⁻ y, ∑' x, C.transition y {x} ^ 2 ∂C.prefixLaw := by
  rw [groupLaw, Measure.bind_apply (Set.to_countable _).measurableSet
    (measurable_of_countable _).aemeasurable]
  congr 1
  funext y
  have hind := iIndepFun_pi (μ := fun _ : Fin m ↦ C.transition y) (X := fun _ (z : S) ↦ z)
    (fun _ ↦ measurable_id.aemeasurable)
  rw [measure_eq_eq_tsum (measurable_pi_apply j) (measurable_pi_apply l) (hind.indepFun hjl)]
  congr 1
  funext x
  rw [sq, (measurePreserving_eval (fun _ : Fin m ↦ C.transition y) j).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet,
    (measurePreserving_eval (fun _ : Fin m ↦ C.transition y) l).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet]

-- In every group, two distinct continuations end in the same state with the coalescence
-- probability.
private theorem groupLaw_real_coincide {m : ℕ} {j l : Fin m} (hjl : j ≠ l) :
    (C.groupLaw m).real {f | f j = f l} = C.coalescenceProb := by
  rw [coalescenceProb, measureReal_def, measureReal_def, C.groupLaw_coincide hjl,
    C.groupLaw_coincide (show (0 : Fin 2) ≠ 1 by decide)]

-- The coalescence probability as an integral, for the tests.
private theorem coalescenceProb_eq :
    C.coalescenceProb = (∫⁻ y, ∑' x, C.transition y {x} ^ 2 ∂C.prefixLaw).toReal := by
  rw [coalescenceProb, measureReal_def, C.groupLaw_coincide (show (0 : Fin 2) ≠ 1 by decide)]

-- Every continuation of a random group with the group law ends with the law at the final time.
private theorem map_coord_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {Y : Ω → Fin m → S} (hY : Measurable Y) (hlaw : P.map Y = C.groupLaw m) (j : Fin m) :
    P.map (fun ω ↦ Y ω j) = C.marginal := by
  rw [show (fun ω ↦ Y ω j) = (fun f : Fin m → S ↦ f j) ∘ Y from rfl,
    ← Measure.map_map (measurable_pi_apply j) hY, hlaw, C.groupLaw_map_eval]

/-- **The conditional Monte Carlo estimator is unbiased.** Let $S$ be a countable set of states,
each of whose singletons is measurable, and consider a split-path scheme on $S$, with law
$\nu_{t-h}$ of the state at the split time $t - h$, laws $K_y$ of the state at the final time $t$
given the state $y$ at the split time, and law $p_t(A) = \int K_y(A)\, d\nu_{t-h}(y)$ of the state
at the final time. Let $n, m \ge 1$ and, on a probability space, let $(X_{i1}, \dots, X_{im})$ for
$i = 1, \dots, n$ be random groups of final states, each with the law
$A \mapsto \int K_y^{\otimes m}(A)\, d\nu_{t-h}(y)$ of the final states of $m$ continuations of
one path that are conditionally independent given its state at the split time. Then for every
state $x$ the conditional Monte Carlo estimate
$\hat p(x) = \frac1n \sum_{i=1}^n \frac1m \sum_{j=1}^m \mathbf 1\{X_{ij} = x\}$, where
$\mathbf 1\{X_{ij} = x\}$ is $1$ when $X_{ij} = x$ and $0$ otherwise, has expectation $p_t(\{x\})$.

Source: as stated on the repository page *Conditional Monte Carlo estimator of reaction-network
distributions* (`conditional-monte-carlo-estimator-of-reaction-network-distributions.md` in
`monte-carlo-estimation-for-stochastic-reaction-networks` in
`mathematical-programming-bounds-for-the-cme` under
`graph/roadmap/Biology/systems-biology/stochastic-reaction-networks`), which credits
[D. F. Anderson and K. W. Ehlert, *Conditional Monte Carlo for Reaction Networks*
(estimator definition (Introduction) and the mean integrated squared error
theorem)][anderson2022conditional] (not read; unverified). -/
theorem integral_estimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {X : Fin n → Ω → Fin m → S}
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = C.groupLaw m) (x : S) :
    ∫ ω, estimator (fun i ↦ X i ω) x ∂P = C.marginal.real {x} := by
  classical
  have hset : ∀ i j, MeasurableSet {ω | X i ω j = x} := fun i j ↦
    (measurable_pi_apply j).comp (hX i) (measurableSet_singleton x)
  have hind : ∀ i j, (fun ω ↦ if X i ω j = x then (1 : ℝ) else 0) =
      Set.indicator {ω | X i ω j = x} 1 := fun i j ↦ by
    funext ω
    simp [Set.indicator_apply]
  have hint : ∀ i j, Integrable (fun ω ↦ if X i ω j = x then (1 : ℝ) else 0) P := fun i j ↦ by
    rw [hind]
    exact (integrable_const (1 : ℝ)).indicator (hset i j)
  have hval : ∀ i j, ∫ ω, (if X i ω j = x then (1 : ℝ) else 0) ∂P = C.marginal.real {x} := by
    intro i j
    rw [hind, integral_indicator_one (hset i j), ← C.map_coord_eq (hX i) (hlaw i) j,
      map_measureReal_apply (show Measurable fun ω ↦ X i ω j from
        (measurable_pi_apply j).comp (hX i)) (measurableSet_singleton x)]
    rfl
  simp only [estimator]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    (integrable_finsetSum _ fun j _ ↦ hint i j).const_mul _]
  simp only [integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint i j, Finset.sum_congr rfl fun j _ ↦ hval i j]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-- **Integrated mean squared error of the conditional Monte Carlo estimator.** Let $S$ be a
countable set of states, each of whose singletons is measurable, and consider a split-path scheme on
$S$, with law $\nu_{t-h}$ of the state at the split time $t - h$, laws $K_y$ of the state at the
final time $t$ given the state $y$ at the split time, and law $p_t(A) = \int K_y(A)\, d\nu_{t-h}(y)$
of the state at the final time; write $p_t(x)$ for $p_t(\{x\})$. Let $n, m \ge 1$ and, on a
probability space, let $(X_{i1}, \dots, X_{im})$ for $i = 1, \dots, n$ be independent random groups
of final states, each with the law $A \mapsto \int K_y^{\otimes m}(A)\, d\nu_{t-h}(y)$ of the final
states of $m$ continuations of one path that are conditionally independent given its state at the
split time. Let $\hat p(x) = \frac1n \sum_{i=1}^n \frac1m \sum_{j=1}^m \mathbf 1\{X_{ij} = x\}$ be
the conditional Monte Carlo estimate, where $\mathbf 1\{X_{ij} = x\}$ is $1$ when $X_{ij} = x$ and
$0$ otherwise, and let $P(X_{11}(t) = X_{12}(t))$ be the probability that two continuations sharing
the path up to the split time end in the same state. Then, with $\mathbb E$ the expectation on the
probability space and the sums over all states $x$,

$$\mathbb E\Bigl[\sum_x \bigl(\hat p(x) - p_t(x)\bigr)^2\Bigr] = \frac1n \Bigl[\frac1m +
\Bigl(1 - \frac1m\Bigr) P(X_{11}(t) = X_{12}(t)) - \sum_x p_t(x)^2\Bigr].$$

Source: as stated on the repository page *Conditional Monte Carlo estimator of reaction-network
distributions* (`conditional-monte-carlo-estimator-of-reaction-network-distributions.md` in
`monte-carlo-estimation-for-stochastic-reaction-networks` in
`mathematical-programming-bounds-for-the-cme` under
`graph/roadmap/Biology/systems-biology/stochastic-reaction-networks`), which credits
[D. F. Anderson and K. W. Ehlert, *Conditional Monte Carlo for Reaction Networks*
(estimator definition (Introduction) and the mean integrated squared error
theorem)][anderson2022conditional] (not read; unverified). -/
theorem integral_tsum_sq_estimator_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {X : Fin n → Ω → Fin m → S}
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = C.groupLaw m)
    (hind : iIndepFun X P) :
    ∫ ω, ∑' x, (estimator (fun i ↦ X i ω) x - C.marginal.real {x}) ^ 2 ∂P =
      1 / n * (1 / m + (1 - 1 / m) * C.coalescenceProb - ∑' x, C.marginal.real {x} ^ 2) := by
  classical
  set p : S → ℝ := fun x ↦ C.marginal.real {x} with hp_def
  set s := ∑' x, p x ^ 2 with hs_def
  set q := C.coalescenceProb with hq_def
  set a : ℝ := 1 / n * (1 / m) with ha_def
  have hp0 : ∀ x, 0 ≤ p x := fun x ↦ measureReal_nonneg
  have hp1 : ∀ x, p x ≤ 1 := fun x ↦ measureReal_le_one
  have hpsum : Summable p := by
    have h1 : ∑' x, C.marginal {x} = 1 := by
      have h := lintegral_countable' (μ := C.marginal) (fun _ ↦ (1 : ℝ≥0∞))
      simp only [lintegral_const, measure_univ, one_mul] at h
      exact h.symm
    exact ENNReal.summable_toReal (by rw [h1]; exact ENNReal.one_ne_top)
  have hp2 : Summable fun x ↦ p x ^ 2 :=
    Summable.of_nonneg_of_le (fun x ↦ sq_nonneg _) (fun x ↦ by nlinarith [hp0 x, hp1 x]) hpsum
  -- Pointwise, the summed squared error is a finite expression.
  have hpt : ∀ Y : Fin n → Fin m → S, ∑' x, (estimator Y x - p x) ^ 2 =
      a ^ 2 * ∑ i, ∑ j, ∑ k, ∑ l, (if Y k l = Y i j then (1 : ℝ) else 0) -
        2 * a * ∑ i, ∑ j, p (Y i j) + s := by
    intro Y
    set F : Finset S := Finset.univ.image fun r : Fin n × Fin m ↦ Y r.1 r.2
    have hmem : ∀ i j, Y i j ∈ F := fun i j ↦
      Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩
    have he : ∀ x, estimator Y x = a * ∑ i, ∑ j, if Y i j = x then (1 : ℝ) else 0 := by
      intro x
      rw [estimator, ← Finset.mul_sum, ← mul_assoc]
    have he0 : ∀ x ∉ F, estimator Y x = 0 := by
      intro x hx
      rw [he]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [ite_eq_right]
      rintro rfl
      exact hx (hmem i j)
    have hsum1 : Summable fun x ↦ estimator Y x ^ 2 - 2 * estimator Y x * p x :=
      summable_of_ne_finset_zero (s := F) fun x hx ↦ by rw [he0 x hx]; ring
    have hI : ∀ i j k l, (if Y k l = Y i j then (1 : ℝ) else 0) =
        ∑ x ∈ F, (if Y i j = x then (1 : ℝ) else 0) * (if Y k l = x then 1 else 0) := by
      intro i j k l
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (hmem i j)]
    have hJ : ∀ i j, p (Y i j) = ∑ x ∈ F, (if Y i j = x then (1 : ℝ) else 0) * p x := by
      intro i j
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (hmem i j)]
    have hsq : ∑ x ∈ F, estimator Y x ^ 2 =
        a ^ 2 * ∑ i, ∑ j, ∑ k, ∑ l, (if Y k l = Y i j then (1 : ℝ) else 0) := by
      have hx : ∀ x, estimator Y x ^ 2 = a ^ 2 * ∑ i, ∑ j, ∑ k, ∑ l,
          (if Y i j = x then (1 : ℝ) else 0) * (if Y k l = x then 1 else 0) := by
        intro x
        rw [he, mul_pow, sq (Finset.sum _ _)]
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl fun x _ ↦ hx x, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm (s := F)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm (s := F)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm (s := F)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm (s := F)]
      exact Finset.sum_congr rfl fun l _ ↦ (hI i j k l).symm
    have hcross : ∑ x ∈ F, 2 * estimator Y x * p x = 2 * a * ∑ i, ∑ j, p (Y i j) := by
      have hx : ∀ x, 2 * estimator Y x * p x =
          2 * a * ∑ i, ∑ j, (if Y i j = x then (1 : ℝ) else 0) * p x := by
        intro x
        rw [he]
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl fun x _ ↦ hx x, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm (s := F)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm (s := F)]
      exact Finset.sum_congr rfl fun j _ ↦ (hJ i j).symm
    calc ∑' x, (estimator Y x - p x) ^ 2
        = ∑' x, ((estimator Y x ^ 2 - 2 * estimator Y x * p x) + p x ^ 2) :=
          tsum_congr fun x ↦ by ring
      _ = ∑' x, (estimator Y x ^ 2 - 2 * estimator Y x * p x) + s := hsum1.tsum_add hp2
      _ = ∑ x ∈ F, (estimator Y x ^ 2 - 2 * estimator Y x * p x) + s := by
          rw [tsum_eq_sum (s := F) fun x hx ↦ by rw [he0 x hx]; ring]
      _ = _ := by rw [Finset.sum_sub_distrib, hsq, hcross]
  -- Expectations of the terms.
  have hmeasI : ∀ i j k l, MeasurableSet {ω | X k ω l = X i ω j} := fun i j k l ↦
    measurableSet_eq_fun ((measurable_pi_apply l).comp (hX k)) ((measurable_pi_apply j).comp (hX i))
  have hindI : ∀ i j k l, (fun ω ↦ if X k ω l = X i ω j then (1 : ℝ) else 0) =
      Set.indicator {ω | X k ω l = X i ω j} 1 := fun i j k l ↦ by
    funext ω
    simp [Set.indicator_apply]
  have hintI : ∀ i j k l, Integrable (fun ω ↦ if X k ω l = X i ω j then (1 : ℝ) else 0) P :=
    fun i j k l ↦ by
      rw [hindI]
      exact (integrable_const (1 : ℝ)).indicator (hmeasI i j k l)
  have hpbound : ∀ᵐ x ∂C.marginal, ‖p x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hp0 x)]; exact hp1 x
  have hintJ : ∀ i j, Integrable (fun ω ↦ p (X i ω j)) P := fun i j ↦
    Integrable.of_bound ((measurable_of_countable p).comp
      ((measurable_pi_apply j).comp (hX i))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hp0 _)]; exact hp1 _)
  have hcoord : ∀ i j x, P ((fun ω ↦ X i ω j) ⁻¹' {x}) = C.marginal {x} := by
    intro i j x
    rw [← Measure.map_apply (show Measurable fun ω ↦ X i ω j from
      (measurable_pi_apply j).comp (hX i)) (measurableSet_singleton x),
      C.map_coord_eq (hX i) (hlaw i) j]
  have hEI : ∀ i j k l, ∫ ω, (if X k ω l = X i ω j then (1 : ℝ) else 0) ∂P =
      if i = k then (if j = l then 1 else q) else s := by
    intro i j k l
    rw [hindI, integral_indicator_one (hmeasI i j k l)]
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        simp
      · rw [ite_eq_left rfl, ite_eq_right hjl,
          show {ω | X i ω l = X i ω j} = X i ⁻¹' {f | f l = f j} from rfl,
          ← map_measureReal_apply (hX i) (Set.to_countable _).measurableSet, hlaw i,
          C.groupLaw_real_coincide (Ne.symm hjl)]
    · rw [ite_eq_right hik]
      have hUV : IndepFun (fun ω ↦ X k ω l) (fun ω ↦ X i ω j) P :=
        (hind.indepFun (Ne.symm hik)).comp (measurable_pi_apply l) (measurable_pi_apply j)
      rw [measureReal_def, measure_eq_eq_tsum
        (show Measurable fun ω ↦ X k ω l from (measurable_pi_apply l).comp (hX k))
        (show Measurable fun ω ↦ X i ω j from (measurable_pi_apply j).comp (hX i)) hUV]
      simp only [hcoord]
      rw [ENNReal.tsum_toReal_eq fun x ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)]
      simp only [ENNReal.toReal_mul, hs_def, hp_def, measureReal_def, sq]
  have hEJ : ∀ i j, ∫ ω, p (X i ω j) ∂P = s := by
    intro i j
    have hmeas : Measurable fun ω ↦ X i ω j := (measurable_pi_apply j).comp (hX i)
    rw [← integral_map hmeas.aemeasurable (measurable_of_countable p).aestronglyMeasurable,
      C.map_coord_eq (hX i) (hlaw i) j,
      integral_countable (Integrable.of_bound (measurable_of_countable p).aestronglyMeasurable 1
        hpbound)]
    simp only [hs_def, hp_def, smul_eq_mul, sq]
  -- Integrate the pointwise expression.
  have hintA : Integrable (fun ω ↦ ∑ i, ∑ j, ∑ k, ∑ l,
      (if X k ω l = X i ω j then (1 : ℝ) else 0)) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hintI i j k l
  have hintB : Integrable (fun ω ↦ ∑ i, ∑ j, p (X i ω j)) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hintJ i j
  have hA : ∫ ω, ∑ i, ∑ j, ∑ k, ∑ l, (if X k ω l = X i ω j then (1 : ℝ) else 0) ∂P =
      ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m,
        (if i = k then (if j = l then 1 else q) else s) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hintI i j k l]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hintI i j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hintI i j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hintI i j k l]
    exact Finset.sum_congr rfl fun l _ ↦ hEI i j k l
  have hB : ∫ ω, ∑ i, ∑ j, p (X i ω j) ∂P = ∑ _i : Fin n, ∑ _j : Fin m, s := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hintJ i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hintJ i j]
    exact Finset.sum_congr rfl fun j _ ↦ hEJ i j
  have hintAB : Integrable (fun ω ↦ a ^ 2 * ∑ i, ∑ j, ∑ k, ∑ l,
      (if X k ω l = X i ω j then (1 : ℝ) else 0) - 2 * a * ∑ i, ∑ j, p (X i ω j)) P :=
    (hintA.const_mul _).sub (hintB.const_mul _)
  rw [show (fun ω ↦ ∑' x, (estimator (fun i ↦ X i ω) x - C.marginal.real {x}) ^ 2) =
      fun ω ↦ a ^ 2 * ∑ i, ∑ j, ∑ k, ∑ l, (if X k ω l = X i ω j then (1 : ℝ) else 0) -
        2 * a * ∑ i, ∑ j, p (X i ω j) + s from funext fun ω ↦ hpt fun i ↦ X i ω,
    integral_add hintAB (integrable_const s), integral_sub (hintA.const_mul _) (hintB.const_mul _),
    integral_const_mul, integral_const_mul, hA, hB, integral_const]
  -- Count the terms.
  have hite : ∀ (k : ℕ) (j : Fin k) (u v : ℝ),
      ∑ l : Fin k, (if j = l then u else v) = u + ((k : ℝ) - 1) * v := by
    intro k j u v
    have h : ∀ l : Fin k, (if j = l then u else v) = v + (if j = l then u - v else 0) := by
      intro l
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun l _ ↦ h l, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mem_univ, ite_true]
    ring
  have hinner : ∀ (i : Fin n) (j : Fin m), ∑ k, ∑ l, (if i = k then (if j = l then 1 else q)
      else s) = (1 + ((m : ℝ) - 1) * q) + ((n : ℝ) - 1) * (m * s) := by
    intro i j
    rw [← hite n i]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i = k
    · simp only [hik, ite_true]
      exact hite m j 1 q
    · simp [hik]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    probReal_univ, smul_eq_mul, ha_def]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

end SplitPathScheme

end Domains.Biology.SystemsBiology.ConditionalMonteCarlo
