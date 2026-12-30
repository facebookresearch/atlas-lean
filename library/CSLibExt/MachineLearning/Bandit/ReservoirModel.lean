/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.Integral

/-!
# Infinitely many-armed bandits with a reservoir of arms

A reservoir is a probability law $\rho$ on the set of probability laws on $[0, 1]$. The
infinitely many-armed bandit with reservoir $\rho$ has arms $\nu_0, \nu_1, \dots$ drawn
independently from $\rho$; given the arms, each arm $k$ has a stack of rewards
$X_{k,0}, X_{k,1}, \dots$, independent with law $\nu_k$, the stacks of different arms being
independent. A strategy plays one arm in each round: an arm already played or the next new arm,
as a measurable function of the earlier choices and rewards and of a random variable independent
of the arms and the rewards; the reward of a round is the next unused entry of the stack of the
arm played. The regret of the first $n$ rounds is $R_n = n \mu^* - \sum_{t < n} \mu(\nu_{k_t})$,
$\mu(\nu)$ being the mean of $\nu$.

The reservoir satisfies the mean-reward assumption with $\mu^* \in (0, 1]$ and $\beta > 0$ when
there are $a, b, \varepsilon_0 > 0$ with
$a \varepsilon^\beta \le \rho\{\nu : \mu(\nu) > \mu^* - \varepsilon\} \le b \varepsilon^\beta$
for $0 < \varepsilon \le \varepsilon_0$.

The facts below show that the model is well posed:
* the law of the stacks given the arms is a Markov kernel (`isMarkovKernel_stackKernel`), so the
  joint law of the arms and the stacks exists, and its first marginal is the product of copies of
  $\rho$ (`map_fst_armsStacksLaw`); the law of the experiment adds an independent random variable
  for the strategy (`experimentLaw`);
* the arms played before a round are exactly the first ones, numbered in the order of their first
  play (`image_history`);
* the regret is measurable (`measurable_regret`), and under the mean-reward assumption $\mu^*$ is
  the essential supremum of the mean of a draw from the reservoir
  (`MeanRewardAssumption.ae_lawMean_le`, `MeanRewardAssumption.measureReal_pos`), so that almost
  surely $0 \le R_n \le n \mu^*$ (`ae_regret_mem_Icc`).

Arms, rounds and stack entries are numbered from $0$; a law on $[0, 1]$ is a probability law on
$\mathbb{R}$ that gives $[0, 1]$ mass $1$.

## References

* Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for infinitely many-armed bandits*, Advances
  in Neural Information Processing Systems 21 (2008).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Cslib.MachineLearning.Bandit.ManyArmed

/-! ### The reservoir, the arms and the stacks -/

/-- **A reservoir: a probability law on the probability laws on $\mathbb{R}$, carried by the laws on
$[0, 1]$.** A reservoir is a probability law $\rho$ on the set of probability laws on $\mathbb{R}$
such that $\rho$-almost every law $\nu$ gives the interval $[0, 1]$ mass $1$.

Source: in substance, Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for infinitely many-armed
bandits*, Advances in Neural Information Processing Systems 21 (2008). -/
structure Reservoir where
  /-- The law of an arm. -/
  law : Measure (ProbabilityMeasure ℝ)
  /-- The law of an arm is a probability law. -/
  [isProbabilityMeasure_law : IsProbabilityMeasure law]
  /-- Almost every arm has its rewards in $[0, 1]$. -/
  ae_apply_Icc : ∀ᵐ ν : ProbabilityMeasure ℝ ∂law, (ν : Measure ℝ) (Set.Icc 0 1) = 1

attribute [instance] Reservoir.isProbabilityMeasure_law

/-- **The mean of a probability law on $\mathbb{R}$.** For a probability law $\nu$ on
$\mathbb{R}$, $\mu(\nu) = \int x \, d\nu(x)$, a Bochner integral, which is $0$ when $\nu$ has no
finite first moment.

Source: derived here. -/
noncomputable def lawMean (ν : ProbabilityMeasure ℝ) : ℝ := ∫ x, x ∂(ν : Measure ℝ)

/-- **The law of the reward stacks given the arms.** Given arms $\nu = (\nu_k)_{k \ge 0}$,
probability laws on $\mathbb{R}$, the stacks $x = (x_{k,s})_{k, s \ge 0}$ have the law under which
the entries are independent and $x_{k,s}$ has law $\nu_k$. As a function of the arms this is a
kernel.

Source: in substance, Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for infinitely many-armed
bandits*, Advances in Neural Information Processing Systems 21 (2008). -/
noncomputable def stackKernel : Kernel (ℕ → ProbabilityMeasure ℝ) (ℕ × ℕ → ℝ) where
  toFun ν := Measure.infinitePi fun p : ℕ × ℕ ↦ (ν p.1 : Measure ℝ)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        fun _ ↦ by simp) ?_
    rintro _ ⟨s, t, ht, rfl⟩
    have ht' : ∀ p, MeasurableSet (t p) := fun p ↦ ht p (Set.mem_univ p)
    simp only [Measure.infinitePi_pi _ fun p _ ↦ ht' p]
    exact Finset.measurable_prod _ fun p _ ↦
      (Measure.measurable_coe (ht' p)).comp (measurable_subtype_coe.comp (measurable_pi_apply p.1))

/-- **For arms $\nu$, the law of the stacks makes the entries independent, the entry $(k, s)$ with
law $\nu_k$.** For every sequence $\nu = (\nu_k)_{k \ge 0}$ of probability laws on $\mathbb{R}$, the
law of the stacks given $\nu$ is the product over $(k, s)$ of the laws $\nu_k$.

Source: derived here. -/
theorem stackKernel_apply (ν : ℕ → ProbabilityMeasure ℝ) :
    stackKernel ν = Measure.infinitePi fun p : ℕ × ℕ ↦ (ν p.1 : Measure ℝ) :=
  rfl

/-- **The law of the stacks given the arms is a Markov kernel.** For every sequence of probability
laws on $\mathbb{R}$, the law of the stacks is a probability law.

Source: derived here. -/
instance isMarkovKernel_stackKernel : IsMarkovKernel stackKernel :=
  ⟨fun ν ↦ by rw [stackKernel_apply]; infer_instance⟩

/-- **The joint law of the arms and their stacks.** For a reservoir $\rho$, the arms
$\nu_0, \nu_1, \dots$ are independent with law $\rho$, and given the arms the stacks have their
law given the arms: the joint law is the composition-product of the product of copies of $\rho$ with
the law of the stacks given the arms.

Source: in substance, Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for infinitely many-armed
bandits*, Advances in Neural Information Processing Systems 21 (2008). -/
noncomputable def armsStacksLaw (ρ : Reservoir) :
    Measure ((ℕ → ProbabilityMeasure ℝ) × (ℕ × ℕ → ℝ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ ρ.law) ⊗ₘ stackKernel

/-- **For a reservoir $\rho$, the joint law of the arms and the stacks is a probability law.**

Source: derived here. -/
instance (ρ : Reservoir) : IsProbabilityMeasure (armsStacksLaw ρ) := by
  rw [armsStacksLaw]
  infer_instance

/-- **For a reservoir $\rho$, the arms are independent with law $\rho$.** Under the joint law of the
arms and the stacks, the sequence of arms has the law $\bigotimes_{k \ge 0} \rho$.

Source: derived here. -/
theorem map_fst_armsStacksLaw (ρ : Reservoir) :
    (armsStacksLaw ρ).map Prod.fst = Measure.infinitePi fun _ : ℕ ↦ ρ.law := by
  rw [armsStacksLaw, ← Measure.fst, Measure.fst_compProd]

/-- **The law of the whole experiment: an independent random variable, the arms and their stacks.**
For a reservoir $\rho$ and a probability law $\lambda$ on a measurable space $U$, the value of the
random variable of a strategy has law $\lambda$ and is independent of the arms and the stacks,
which have their joint law: the law of the experiment is the product of $\lambda$ with the
joint law of the arms and the stacks.

Source: derived here. -/
noncomputable def experimentLaw (ρ : Reservoir) {U : Type*} [MeasurableSpace U] (lam : Measure U) :
    Measure (U × ((ℕ → ProbabilityMeasure ℝ) × (ℕ × ℕ → ℝ))) :=
  lam.prod (armsStacksLaw ρ)

/-- **For a reservoir and a probability law of the independent random variable, the law of the
experiment is a probability law.**

Source: derived here. -/
instance (ρ : Reservoir) {U : Type*} [MeasurableSpace U] (lam : Measure U)
    [IsProbabilityMeasure lam] : IsProbabilityMeasure (experimentLaw ρ lam) := by
  rw [experimentLaw]
  infer_instance

/-! ### Strategies -/

/-- **The number of distinct arms in a history.** For a history $h$ of $t$ rounds, each an arm and
a reward, the number of distinct arms that $h$ plays.

Source: derived here. -/
def numArms {t : ℕ} (h : Fin t → ℕ × ℝ) : ℕ := #(univ.image fun j ↦ (h j).1)

/-- **The number of plays of an arm in a history.** For a history $h$ of $t$ rounds and an arm $k$,
the number of rounds of $h$ that play $k$.

Source: derived here. -/
def playCount {t : ℕ} (h : Fin t → ℕ × ℝ) (k : ℕ) : ℕ := #(univ.filter fun j ↦ (h j).1 = k)

/-- **A strategy: in each round an arm already played or the next new arm, chosen measurably from
the earlier choices and rewards and an independent random variable.** The set $U$ is the space of
a random variable independent of the arms and the rewards (as in the law of the experiment), so that
randomized strategies are covered; a deterministic strategy takes $U$ with one point. In round $t$,
given the value $u \in U$ of that random variable and the history $h$ of the first $t$ rounds, a
strategy chooses an arm at most the number $K_t$ of distinct arms that $h$ plays; the choice is
measurable in $(u, h)$.

Source: in substance, Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for infinitely many-armed
bandits*, Advances in Neural Information Processing Systems 21 (2008). -/
structure Strategy (U : Type*) [MeasurableSpace U] where
  /-- The arm chosen in round $t$. -/
  choose : (t : ℕ) → U → (Fin t → ℕ × ℝ) → ℕ
  /-- The choice is measurable. -/
  measurable_choose : ∀ t, Measurable fun p : U × (Fin t → ℕ × ℝ) ↦ choose t p.1 p.2
  /-- An arm already played or the next new arm. -/
  choose_le : ∀ t u h, choose t u h ≤ numArms h

variable {U : Type*} [MeasurableSpace U]

/-- **The history of a strategy on reward stacks.** For a strategy $\sigma$, a value $u$ of the
independent random variable and reward stacks $x$, the history of the first $t$ rounds: round $t$
plays the arm $k$ that $\sigma$ chooses from $u$ and the history so far, and receives the entry
$x_{k, m}$, $m$ being the number of earlier plays of $k$.

Source: derived here. -/
noncomputable def history (σ : Strategy U) (u : U) (x : ℕ × ℕ → ℝ) : (t : ℕ) → Fin t → ℕ × ℝ
  | 0 => Fin.elim0
  | t + 1 =>
    Fin.snoc (history σ u x t)
      (σ.choose t u (history σ u x t),
        x (σ.choose t u (history σ u x t),
          playCount (history σ u x t) (σ.choose t u (history σ u x t))))

/-- **For every strategy, the arms played before round $t$ are exactly $0, \dots, K_t - 1$, $K_t$
being their number.** For a strategy $\sigma$, a value $u$ of the independent random variable,
reward stacks $x$ and $t \ge 0$, the set of arms that the first $t$ rounds play is
$\{0, \dots, K_t - 1\}$: a strategy plays the arms in the order of their numbers, an arm already
played or the next new arm.

Source: derived here. -/
theorem image_history (σ : Strategy U) (u : U) (x : ℕ × ℕ → ℝ) (t : ℕ) :
    univ.image (fun j ↦ (history σ u x t j).1) = range (numArms (history σ u x t)) := by
  induction t with
  | zero => simp [numArms]
  | succ t ih =>
    set k := σ.choose t u (history σ u x t) with hk
    have hle : k ≤ numArms (history σ u x t) := σ.choose_le t u _
    have himage : univ.image (fun j ↦ (history σ u x (t + 1) j).1) =
        insert k (univ.image fun j ↦ (history σ u x t j).1) := by
      ext a
      simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ', history,
        Fin.snoc_castSucc, Fin.snoc_last, hk]
      tauto
    have hrange : insert k (range (numArms (history σ u x t))) =
        range (numArms (history σ u x t) + (if k = numArms (history σ u x t) then 1 else 0)) := by
      split_ifs with h
      · rw [h, range_add_one]
      · rw [add_zero, insert_eq_of_mem (mem_range.2 (lt_of_le_of_ne hle h))]
    have hcard : numArms (history σ u x (t + 1)) =
        numArms (history σ u x t) + (if k = numArms (history σ u x t) then 1 else 0) := by
      change #(univ.image fun j ↦ (history σ u x (t + 1) j).1) = _
      rw [himage, ih, hrange, card_range]
    rw [himage, ih, hrange, hcard]

/-! ### The regret -/

/-- **The regret of a strategy.** For a reference mean $\mu^*$, a strategy $\sigma$, a value $u$
of the independent random variable, arms $\nu$, reward stacks $x$ and $n \ge 0$, the regret of the
first $n$ rounds is $R_n = n \mu^* - \sum_{t < n} \mu(\nu_{k_t})$, $k_t$ being the arm of round
$t$; it compares means of arms, not rewards.

Source: in substance, Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for infinitely many-armed
bandits*, Advances in Neural Information Processing Systems 21 (2008). -/
noncomputable def regret (μstar : ℝ) (σ : Strategy U) (u : U) (ν : ℕ → ProbabilityMeasure ℝ)
    (x : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  n * μstar - ∑ t ∈ range n, lawMean (ν (σ.choose t u (history σ u x t)))

/-- **The mean of a probability law on $\mathbb{R}$ is measurable in the law.**

Source: derived here. -/
theorem measurable_lawMean : Measurable lawMean :=
  (stronglyMeasurable_id.integral_kernel
    (κ := (⟨fun ν ↦ (ν : Measure ℝ), measurable_subtype_coe⟩ :
      Kernel (ProbabilityMeasure ℝ) ℝ))).measurable

-- The number of plays of an arm depends measurably on the history and the arm.
private theorem measurable_playCount {t : ℕ} {α : Type*} [MeasurableSpace α]
    {H : α → Fin t → ℕ × ℝ} (hH : Measurable H) {K : α → ℕ} (hK : Measurable K) :
    Measurable fun a ↦ playCount (H a) (K a) := by
  have h1 : Measurable fun q : (Fin t → ℕ) × ℕ ↦ #(univ.filter fun j ↦ q.1 j = q.2) :=
    measurable_of_countable _
  exact h1.comp ((measurable_pi_iff.2 fun j ↦ measurable_fst.comp
    ((measurable_pi_apply j).comp hH)).prodMk hK)

/-- **For every strategy, the history of the first $t$ rounds is measurable in the value of the
independent random variable and the stacks.**

Source: derived here. -/
theorem measurable_history (σ : Strategy U) (t : ℕ) :
    Measurable fun p : U × (ℕ × ℕ → ℝ) ↦ history σ p.1 p.2 t := by
  induction t with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ t ih =>
    have hk : Measurable fun p : U × (ℕ × ℕ → ℝ) ↦ σ.choose t p.1 (history σ p.1 p.2 t) :=
      (σ.measurable_choose t).comp (measurable_fst.prodMk ih)
    have hc := measurable_playCount ih hk
    have hev : Measurable fun q : (ℕ × ℕ → ℝ) × (ℕ × ℕ) ↦ q.1 q.2 :=
      measurable_from_prod_countable_left fun j ↦ measurable_pi_apply j
    have hr : Measurable fun p : U × (ℕ × ℕ → ℝ) ↦ p.2 (σ.choose t p.1 (history σ p.1 p.2 t),
        playCount (history σ p.1 p.2 t) (σ.choose t p.1 (history σ p.1 p.2 t))) :=
      hev.comp (measurable_snd.prodMk (hk.prodMk hc))
    refine measurable_pi_iff.2 fun j ↦ ?_
    induction j using Fin.lastCases with
    | last =>
      have h1 : (fun p : U × (ℕ × ℕ → ℝ) ↦ history σ p.1 p.2 (t + 1) (Fin.last t)) =
          fun p ↦ (σ.choose t p.1 (history σ p.1 p.2 t), p.2 (σ.choose t p.1 (history σ p.1 p.2 t),
            playCount (history σ p.1 p.2 t) (σ.choose t p.1 (history σ p.1 p.2 t)))) := by
        funext p
        simp only [history, Fin.snoc_last]
      rw [h1]
      exact hk.prodMk hr
    | cast j =>
      have h1 : (fun p : U × (ℕ × ℕ → ℝ) ↦ history σ p.1 p.2 (t + 1) (Fin.castSucc j)) =
          fun p ↦ history σ p.1 p.2 t j := by
        funext p
        simp only [history, Fin.snoc_castSucc]
      rw [h1]
      exact (measurable_pi_apply j).comp ih

/-- **For every strategy, reference mean $\mu^*$ and $n$, the regret is measurable in the value of
the independent random variable, the arms and the stacks.**

Source: derived here. -/
theorem measurable_regret (μstar : ℝ) (σ : Strategy U) (n : ℕ) :
    Measurable fun ω : U × ((ℕ → ProbabilityMeasure ℝ) × (ℕ × ℕ → ℝ)) ↦
      regret μstar σ ω.1 ω.2.1 ω.2.2 n := by
  have hmean : Measurable fun q : (ℕ → ProbabilityMeasure ℝ) × ℕ ↦ lawMean (q.1 q.2) :=
    measurable_from_prod_countable_left fun k ↦ measurable_lawMean.comp (measurable_pi_apply k)
  refine measurable_const.sub (Finset.measurable_sum _ fun t _ ↦ ?_)
  have hh : Measurable fun ω : U × ((ℕ → ProbabilityMeasure ℝ) × (ℕ × ℕ → ℝ)) ↦
      history σ ω.1 ω.2.2 t :=
    (measurable_history σ t).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hf : Measurable fun ω : U × ((ℕ → ProbabilityMeasure ℝ) × (ℕ × ℕ → ℝ)) ↦
      (ω.2.1, σ.choose t ω.1 (history σ ω.1 ω.2.2 t)) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((σ.measurable_choose t).comp (measurable_fst.prodMk hh))
  exact hmean.comp hf

/-! ### The mean-reward assumption -/

/-- **The mean-reward assumption with $\mu^* \in (0, 1]$ and $\beta > 0$.** A reservoir $\rho$
satisfies it when $0 < \mu^* \le 1$, $\beta > 0$, and there are $a, b, \varepsilon_0 > 0$ such that
for $0 < \varepsilon \le \varepsilon_0$,
$a \varepsilon^\beta \le \rho\{\nu : \mu(\nu) > \mu^* - \varepsilon\} \le b \varepsilon^\beta$.
It is the condition
$\rho\{\nu : \mu(\nu) > \mu^* - \varepsilon\} = \Theta(\varepsilon^\beta)$ as
$\varepsilon \to 0$, with its constants made explicit.

Source: in substance, Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for infinitely many-armed
bandits*, Advances in Neural Information Processing Systems 21 (2008). -/
def MeanRewardAssumption (ρ : Reservoir) (μstar β : ℝ) : Prop :=
  μstar ∈ Set.Ioc 0 1 ∧ 0 < β ∧ ∃ a b ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc 0 ε₀,
    a * ε ^ β ≤ ρ.law.real {ν | μstar - ε < lawMean ν} ∧
      ρ.law.real {ν | μstar - ε < lawMean ν} ≤ b * ε ^ β

/-- **Under the mean-reward assumption with $\mu^*$ and $\beta$, almost every draw from the
reservoir has mean at most $\mu^*$.**

Source: derived here. -/
theorem MeanRewardAssumption.ae_lawMean_le {ρ : Reservoir} {μstar β : ℝ}
    (h : MeanRewardAssumption ρ μstar β) : ∀ᵐ ν ∂ρ.law, lawMean ν ≤ μstar := by
  obtain ⟨-, hβ, a, b, ε₀, -, hb, hε₀, hab⟩ := h
  have hzero : ρ.law.real {ν | μstar < lawMean ν} = 0 := by
    by_contra hne
    set m := ρ.law.real {ν | μstar < lawMean ν}
    have hm : 0 < m := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hlim : Tendsto (fun ε : ℝ ↦ b * ε ^ β) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto).const_mul b
      rw [Real.zero_rpow hβ.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hεlt, hεI⟩ := ((hlim.eventually (gt_mem_nhds hm)).and
      (Ioc_mem_nhdsGT hε₀)).exists
    have hsub : {ν | μstar < lawMean ν} ⊆ {ν | μstar - ε < lawMean ν} := fun ν hν ↦ by
      simp only [Set.mem_ofPred_eq] at hν ⊢
      linarith [hεI.1]
    linarith [measureReal_mono (μ := ρ.law) hsub, (hab ε hεI).2]
  rw [measureReal_eq_zero_iff] at hzero
  rw [ae_iff]
  simpa only [not_le] using hzero

/-- **Under the mean-reward assumption with $\mu^*$ and $\beta$, for every $\varepsilon > 0$ a draw
from the reservoir has mean above $\mu^* - \varepsilon$ with positive probability.** Since almost
every draw has mean at most $\mu^*$, $\mu^*$ is the essential supremum of the mean of a draw.

Source: derived here. -/
theorem MeanRewardAssumption.measureReal_pos {ρ : Reservoir} {μstar β : ℝ}
    (h : MeanRewardAssumption ρ μstar β) {ε : ℝ} (hε : 0 < ε) :
    0 < ρ.law.real {ν | μstar - ε < lawMean ν} := by
  obtain ⟨-, hβ, a, b, ε₀, ha, -, hε₀, hab⟩ := h
  have hε' : min ε ε₀ ∈ Set.Ioc 0 ε₀ := ⟨lt_min hε hε₀, min_le_right _ _⟩
  have hsub : {ν | μstar - min ε ε₀ < lawMean ν} ⊆ {ν | μstar - ε < lawMean ν} := fun ν hν ↦ by
    simp only [Set.mem_ofPred_eq] at hν ⊢
    linarith [min_le_left ε ε₀]
  exact lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hε'.1 β))
    ((hab _ hε').1.trans (measureReal_mono hsub))

-- A law on `[0, 1]` has its mean in `[0, 1]`.
private theorem lawMean_mem_Icc {ν : ProbabilityMeasure ℝ}
    (hν : (ν : Measure ℝ) (Set.Icc 0 1) = 1) :
    lawMean ν ∈ Set.Icc (0 : ℝ) 1 := by
  have hae : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, ← Set.compl_def, prob_compl_eq_zero_iff measurableSet_Icc]
    exact hν
  exact Convex.integral_mem (convex_Icc 0 1) isClosed_Icc hae
    (Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hae)

/-- **For a reservoir under the mean-reward assumption with $\mu^*$ and $\beta$, every strategy, any
law of the independent random variable and every $n$, almost surely $0 \le R_n \le n \mu^*$.**
Under the law of the experiment, for a probability law $\lambda$ of the random variable of the
strategy, the regret of the first $n$ rounds lies in $[0, n \mu^*]$ almost surely; with its
measurability, it is integrable and its mean is well defined.

Source: derived here. -/
theorem ae_regret_mem_Icc {ρ : Reservoir} {μstar β : ℝ} (h : MeanRewardAssumption ρ μstar β)
    (σ : Strategy U) (lam : Measure U) [IsProbabilityMeasure lam] (n : ℕ) :
    ∀ᵐ ω ∂experimentLaw ρ lam, regret μstar σ ω.1 ω.2.1 ω.2.2 n ∈ Set.Icc 0 (n * μstar) := by
  -- Almost surely every arm has its mean in `[0, μ*]`.
  have hdraw : ∀ᵐ ν ∂ρ.law, lawMean ν ∈ Set.Icc 0 μstar :=
    (h.ae_lawMean_le.and ρ.ae_apply_Icc).mono fun ν hν ↦ ⟨(lawMean_mem_Icc hν.2).1, hν.1⟩
  have harms : ∀ᵐ ν ∂(Measure.infinitePi fun _ : ℕ ↦ ρ.law),
      ∀ k, lawMean (ν k) ∈ Set.Icc 0 μstar := by
    refine ae_all_iff.2 fun k ↦ ?_
    have hk := hdraw
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ.law) k] at hk
    exact ae_of_ae_map (measurable_pi_apply k).aemeasurable hk
  have hjoint : ∀ᵐ q ∂armsStacksLaw ρ, ∀ k, lawMean (q.1 k) ∈ Set.Icc 0 μstar := by
    rw [← map_fst_armsStacksLaw ρ] at harms
    exact ae_of_ae_map measurable_fst.aemeasurable harms
  have hω : ∀ᵐ ω ∂experimentLaw ρ lam, ∀ k, lawMean (ω.2.1 k) ∈ Set.Icc 0 μstar := by
    rw [experimentLaw]
    rw [← Measure.snd_prod (μ := lam) (ν := armsStacksLaw ρ), Measure.snd] at hjoint
    exact ae_of_ae_map measurable_snd.aemeasurable hjoint
  refine hω.mono fun ω hω ↦ ⟨?_, ?_⟩
  · rw [regret, sub_nonneg]
    calc ∑ t ∈ range n, lawMean (ω.2.1 (σ.choose t ω.1 (history σ ω.1 ω.2.2 t)))
        ≤ ∑ _t ∈ range n, μstar := sum_le_sum fun t _ ↦ (hω _).2
      _ = n * μstar := by simp
  · rw [regret, sub_le_self_iff]
    exact sum_nonneg fun t _ ↦ (hω _).1

end Cslib.MachineLearning.Bandit.ManyArmed
