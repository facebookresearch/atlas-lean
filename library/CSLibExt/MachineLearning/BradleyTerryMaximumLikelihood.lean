/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Softplus
public import Mathlib.Logic.Relation
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Order.Compact

/-!
# When do pairwise comparisons determine a reward?

Answers were compared in pairs: $n(y, y') \ge 0$ is the number of times $y$ won against $y'$, or any
nonnegative weight. In the Bradley–Terry model, $y$ beats $y'$ with probability $1 / (1 +
e^{-(r(y) - r(y'))})$. A fit minimizes $L(r) = \sum_{y, y'} n(y, y') \log(1 + e^{-(r(y) - r(y'))})$,
minus the log-likelihood for counts of independent comparisons and the corresponding weighted loss
for general nonnegative weights. Adding a constant to $r$ does not change $L$, so a fit can at best
be unique up to a constant. Say that $y$ beat $y'$ when $y \ne y'$ and $n(y, y') > 0$.

## Results

* `existsUnique_fit_iff`: for a finite set of answers and nonnegative weights, there is exactly
  one fit up to an additive constant if and only if there is a chain of wins from every answer to
  every other; equivalently, if and only if the answers cannot be split into two nonempty groups
  such that no answer of the first group ever beat one of the second.
* `fit_of_split`: let $S$ be a set of answers none of which ever beat an answer outside $S$. If some
  answer outside $S$ beat an answer of $S$, raising the rewards outside $S$ by any $t > 0$ lowers
  the loss, and no fit exists. If there is no win between $S$ and the rest in either direction,
  raising the rewards outside $S$ by any real $t$ does not change the loss. When both groups are
  nonempty, the loss does not determine their relative reward levels.

For preference data this means, for instance, that an answer that won at least once and never lost
(take for $S$ all the other answers), or that lost at least once and never won (take for $S$ that
answer alone), leaves no fit: no reward attains the greatest likelihood.

## Implementation notes

The weights are `n : Y → Y → ℝ` with `Fintype Y`, and the loss is `fitLoss n r`, written with
`Real.softplus`, since $\log(1 + e^{-u}) = \mathrm{softplus}(-u)$. `beat n y y'` says that `y`
beat `y'`, chains of wins are `Relation.ReflTransGen (beat n)`, and `raise S r t` raises the
rewards outside `S` by `t`.

Proof ideas. A win of $a$ over $b$ bounds $r(b) - r(a)$ by $L(r) / n(a, b)$, since every term of
$L$ is nonnegative and $\log(1 + e^{u}) \ge u$. With chains of wins in both directions, the rewards
with $r(y_0) = 0$ and $L(r) \le L(0)$ form a compact set, on which $L$ has a minimum. Two fits
agree on the differences along every win, by the strict convexity of $u \mapsto \log(1 + e^u)$,
hence everywhere along the chains. Conversely, the answers reachable from $y$ by chains of wins
never beat the others, and raising the rewards outside them does not increase the loss.

## References

* E. Zermelo, *Die Berechnung der Turnier-Ergebnisse als ein Maximumproblem der
  Wahrscheinlichkeitsrechnung*, Mathematische Zeitschrift 29, 1929 (not read; unverified).
* L. R. Ford, Jr., *Solution of a Ranking Problem from Binary Comparisons*, American Mathematical
  Monthly 64, 1957 (not read; unverified).
* R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block Designs: I. The Method of Paired
  Comparisons*, Biometrika 39(3/4), 324–345, 1952 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.BradleyTerryMaximumLikelihood

open Finset Real

variable {Y : Type*} [Fintype Y]

/-! ### Definitions -/

/-- **Loss of a reward in the Bradley–Terry model.** For a finite set $Y$ of answers, real weights
$n(y, y')$ for $y, y' \in Y$ (for instance the numbers of times $y$ won against $y'$) and a reward
$r : Y \to \mathbb{R}$, $$L(r) = \sum_{y, y' \in Y} n(y, y') \log\bigl(1 + e^{-(r(y) -
r(y'))}\bigr).$$ For numbers of wins it is minus the log-likelihood of the wins in the Bradley–Terry
model, in which $y$ beats $y'$ with probability $1 / (1 + e^{-(r(y) - r(y'))})$.

Source: minus the log-likelihood of the model of R. A. Bradley and M. E. Terry, *Rank Analysis of
Incomplete Block Designs: I. The Method of Paired Comparisons*, Biometrika 39(3/4), 324–345, 1952
(not read; unverified), with the rewards as logarithms of the strengths. -/
noncomputable def fitLoss (n : Y → Y → ℝ) (r : Y → ℝ) : ℝ :=
  ∑ y, ∑ y', n y y' * softplus (r y' - r y)

/-- **One answer beat another.** For real weights $n(y, y')$ on the pairs of answers, $y$ beat $y'$
when $y \ne y'$ and $n(y, y') > 0$.

Source: introduced here. -/
def beat (n : Y → Y → ℝ) (y y' : Y) : Prop := y ≠ y' ∧ 0 < n y y'

/-- **Rewards raised outside a set of answers.** For a finite set $S$ of answers, a reward $r$ and a
real number $t$, the reward equal to $r(y)$ for $y \in S$ and to $r(y) + t$ for $y \notin S$.

Source: introduced here. -/
def raise [DecidableEq Y] (S : Finset Y) (r : Y → ℝ) (t : ℝ) (y : Y) : ℝ :=
  if y ∈ S then r y else r y + t

/-! ### Softplus -/

private lemma softplus_pos (x : ℝ) : 0 < softplus x := by
  rw [softplus]
  exact log_pos (by linarith [exp_pos x])

private lemma le_softplus (x : ℝ) : x ≤ softplus x := by
  rw [softplus]
  calc x = log (exp x) := (log_exp x).symm
    _ ≤ log (1 + exp x) := log_le_log (exp_pos x) (by linarith)

private lemma softplus_strictMono : StrictMono softplus := fun x y h => by
  rw [softplus, softplus]
  exact log_lt_log (by positivity) (by linarith [exp_lt_exp.2 h])

private lemma continuous_softplus : Continuous softplus :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_softplus x).continuousAt

private lemma strictConvexOn_softplus : StrictConvexOn ℝ Set.univ softplus := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ continuous_softplus.continuousOn ?_
  have hderiv : deriv softplus = sigmoid := funext fun x => (hasDerivAt_softplus x).deriv
  rw [hderiv]
  exact sigmoid_strictMono.strictMonoOn _

/-! ### The loss -/

variable {n : Y → Y → ℝ}

private lemma fitLoss_nonneg (hn : ∀ y y', 0 ≤ n y y') (r : Y → ℝ) : 0 ≤ fitLoss n r :=
  sum_nonneg fun y _ => sum_nonneg fun y' _ => mul_nonneg (hn y y') (softplus_pos _).le

-- Adding a constant to the reward does not change the loss.
private lemma fitLoss_add_const (r : Y → ℝ) (c : ℝ) :
    fitLoss n (fun y => r y + c) = fitLoss n r := by
  simp only [fitLoss, add_sub_add_right_eq_sub]

private lemma continuous_fitLoss : Continuous (fitLoss n) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (continuous_softplus.comp ((continuous_apply b).sub (continuous_apply a)))

-- One win bounds the reward difference: `r b - r a ≤ L(r) / n(a, b)`.
private lemma sub_le_of_beat (hn : ∀ y y', 0 ≤ n y y') {a b : Y} (hab : 0 < n a b)
    (r : Y → ℝ) : r b - r a ≤ fitLoss n r / n a b := by
  rw [le_div_iff₀ hab]
  have h1 : n a b * softplus (r b - r a) ≤ ∑ y', n a y' * softplus (r y' - r a) :=
    single_le_sum (f := fun y' => n a y' * softplus (r y' - r a))
      (fun y' _ => mul_nonneg (hn a y') (softplus_pos _).le) (mem_univ b)
  have h2 : ∑ y', n a y' * softplus (r y' - r a) ≤ fitLoss n r :=
    single_le_sum (f := fun y => ∑ y', n y y' * softplus (r y' - r y))
      (fun y _ => sum_nonneg fun y' _ => mul_nonneg (hn y y') (softplus_pos _).le) (mem_univ a)
  nlinarith [le_softplus (r b - r a)]

-- Raising the rewards outside `S`: the pair `(a, b)`.
omit [Fintype Y] in
private lemma term_raise [DecidableEq Y] (S : Finset Y) (hS : ∀ a ∈ S, ∀ b ∉ S, n a b = 0)
    (r : Y → ℝ) (t : ℝ) (a b : Y) : n a b * softplus (raise S r t b - raise S r t a) =
      if a ∉ S ∧ b ∈ S then n a b * softplus (r b - r a - t) else
        n a b * softplus (r b - r a) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [raise, ha, hb, hS a, sub_sub]

-- Raising the rewards outside a set that never beat its complement does not increase the loss.
private lemma fitLoss_raise_le [DecidableEq Y] (hn : ∀ y y', 0 ≤ n y y') (S : Finset Y)
    (hS : ∀ a ∈ S, ∀ b ∉ S, n a b = 0) (r : Y → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fitLoss n (raise S r t) ≤ fitLoss n r := by
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [term_raise S hS]
  split_ifs
  · exact mul_le_mul_of_nonneg_left (softplus_strictMono.monotone (by linarith)) (hn a b)
  · exact le_rfl

-- The set of the answers reached from `y` by chains of wins never beat its complement.
omit [Fintype Y] in
private lemma reach_closed (hn : ∀ y y', 0 ≤ n y y') {y a b : Y}
    (ha : Relation.ReflTransGen (beat n) y a) (hb : ¬ Relation.ReflTransGen (beat n) y b) :
    n a b = 0 := by
  by_contra h
  have hpos : 0 < n a b := lt_of_le_of_ne (hn a b) (Ne.symm h)
  by_cases hab : a = b
  · exact hb (hab ▸ ha)
  · exact hb (ha.tail ⟨hab, hpos⟩)

/-! ### The theorems -/

/-- **When the comparisons determine the reward.** Let $Y$ be a finite set of answers, and for $y,
y' \in Y$ let $n(y, y') \ge 0$ be a nonnegative weight. The likelihood interpretation below is for
counts of wins in independent comparisons; otherwise the formula defines a weighted loss. The loss
of a reward $r : Y \to \mathbb{R}$ is

$$L(r) = \sum_{y, y' \in Y} n(y, y') \log\bigl(1 + e^{-(r(y) - r(y'))}\bigr),$$

minus the log-likelihood of the wins in the Bradley–Terry model, in which $y$ beats $y'$ with
probability $1 / (1 + e^{-(r(y) - r(y'))})$; a fit, or maximum-likelihood reward, is a reward that
minimizes $L$. Say that $y$ beat $y'$ when $y \ne y'$ and $n(y, y') > 0$. There is a chain of wins
from $y$ to $z$ when $z = y$, or $y$ beat $z$, or $y$ beat $y_1$, $y_1$ beat $y_2$, …, $y_k$ beat
$z$ for some answers $y_1, \dots, y_k$. Let $y_0 \in Y$. Then:

1. there is exactly one fit $r$ with $r(y_0) = 0$, in other words exactly one fit up to an additive
   constant, if and only if there is a chain of wins from every answer to every other;
2. there is a chain of wins from every answer to every other if and only if every set $S$ of answers
   such that no answer of $S$ beat an answer outside $S$ is empty or contains all the answers.

Source: for win counts, the existence of the fit and its uniqueness up to a constant when, for every
split of the answers into two nonempty groups, some answer of each group beat some answer of the
other, are known: E. Zermelo, *Die Berechnung der Turnier-Ergebnisse als ein Maximumproblem der
Wahrscheinlichkeitsrechnung*, Mathematische Zeitschrift 29, 1929 (not read; unverified), and L. R.
Ford, Jr., *Solution of a Ranking Problem from Binary Comparisons*, American Mathematical Monthly
64, 1957 (not read; unverified). Derived here: the criterion in terms of chains of wins, for
arbitrary nonnegative real weights, its converse and item 2, with their proofs. -/
theorem existsUnique_fit_iff (hn : ∀ y y', 0 ≤ n y y') (y₀ : Y) :
    ((∃! r : Y → ℝ, r y₀ = 0 ∧ ∀ r', fitLoss n r ≤ fitLoss n r') ↔
      ∀ y z, Relation.ReflTransGen (beat n) y z) ∧
    ((∀ y z, Relation.ReflTransGen (beat n) y z) ↔
      ∀ S : Finset Y, (∀ a ∈ S, ∀ b ∉ S, n a b = 0) → S = ∅ ∨ S = univ) := by
  classical
  -- chains of wins bound the reward differences on a sublevel set
  have chain : ∀ B : ℝ, ∀ y z, Relation.ReflTransGen (beat n) y z →
      ∃ D : ℝ, ∀ r, fitLoss n r ≤ B → r z - r y ≤ D := by
    intro B y z h
    induction h with
    | refl => exact ⟨0, fun r _ => by simp⟩
    | tail _ hbc ih =>
      obtain ⟨D, hD⟩ := ih
      rename_i b c _
      refine ⟨D + B / n b c, fun r hr => ?_⟩
      have h1 := sub_le_of_beat hn hbc.2 r
      have h2 : fitLoss n r / n b c ≤ B / n b c := div_le_div_of_nonneg_right hr hbc.2.le
      linarith [hD r hr]
  -- the differences of two rewards that agree on every win agree along chains
  have along : ∀ d : Y → ℝ, (∀ a b, beat n a b → d a = d b) →
      ∀ y z, Relation.ReflTransGen (beat n) y z → d y = d z := by
    intro d hd y z h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hd _ _ hbc)
  have hsplit : (∀ y z, Relation.ReflTransGen (beat n) y z) ↔
      ∀ S : Finset Y, (∀ a ∈ S, ∀ b ∉ S, n a b = 0) → S = ∅ ∨ S = univ := by
    constructor
    · intro hc S hS
      by_cases hne : S.Nonempty
      · obtain ⟨a, ha⟩ := hne
        right
        refine eq_univ_of_forall fun b => ?_
        have hmem : ∀ c, Relation.ReflTransGen (beat n) a c → c ∈ S := by
          intro c h
          induction h with
          | refl => exact ha
          | tail _ hbc ih =>
            by_contra hc'
            exact hbc.2.ne' (hS _ ih _ hc')
        exact hmem b (hc a b)
      · left
        exact not_nonempty_iff_eq_empty.1 hne
    · intro h y z
      set S := univ.filter fun w => Relation.ReflTransGen (beat n) y w
      have hS : ∀ a ∈ S, ∀ b ∉ S, n a b = 0 := fun a ha b hb =>
        reach_closed hn (by simpa [S] using ha) (by simpa [S] using hb)
      rcases h S hS with h0 | h1
      · have : y ∈ S := by simp [S, Relation.ReflTransGen.refl]
        rw [h0] at this
        simp at this
      · have : z ∈ S := by rw [h1]; exact mem_univ z
        simpa [S] using this
  refine ⟨⟨fun huniq y z => ?_, fun hc => ?_⟩, hsplit⟩
  · -- a unique fit forces chains of wins between all answers
    by_contra hyz
    obtain ⟨r, ⟨hr0, hrmin⟩, hr⟩ := huniq
    set S := univ.filter fun w => Relation.ReflTransGen (beat n) y w
    have hS : ∀ a ∈ S, ∀ b ∉ S, n a b = 0 := fun a ha b hb =>
      reach_closed hn (by simpa [S] using ha) (by simpa [S] using hb)
    have hyS : y ∈ S := by simp [S, Relation.ReflTransGen.refl]
    have hzS : z ∉ S := by simpa [S] using hyz
    set r' : Y → ℝ := fun w => raise S r 1 w - raise S r 1 y₀
    have hmin' : ∀ r'', fitLoss n r' ≤ fitLoss n r'' := fun r'' => by
      have e : fitLoss n r' = fitLoss n (raise S r 1) := by
        simp only [r', sub_eq_add_neg]
        exact fitLoss_add_const _ _
      rw [e]
      exact (fitLoss_raise_le hn S hS r zero_le_one).trans (hrmin r'')
    have heq := hr r' ⟨by simp [r'], hmin'⟩
    by_cases hy₀ : y₀ ∈ S
    · have := congrFun heq z
      simp [r', raise, hy₀, hzS, hr0] at this
    · have := congrFun heq y
      simp [r', raise, hy₀, hyS, hr0] at this
  · -- existence on a compact sublevel set
    set B := fitLoss n 0
    have hB : 0 ≤ B := fitLoss_nonneg hn 0
    set K := {r : Y → ℝ | r y₀ = 0 ∧ fitLoss n r ≤ B}
    choose D₁ hD₁ using fun z => chain B y₀ z (hc y₀ z)
    choose D₂ hD₂ using fun z => chain B z y₀ (hc z y₀)
    have hKsub : K ⊆ Metric.closedBall 0 (∑ z, (|D₁ z| + |D₂ z|)) := by
      rintro r ⟨hr0, hrB⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg
        (sum_nonneg fun z _ => by positivity)]
      intro z
      have h1 := hD₁ z r hrB
      have h2 := hD₂ z r hrB
      have h3 : |D₁ z| + |D₂ z| ≤ ∑ z, (|D₁ z| + |D₂ z|) :=
        single_le_sum (f := fun z => |D₁ z| + |D₂ z|) (fun z _ => by positivity) (mem_univ z)
      rw [Real.norm_eq_abs, abs_le]
      rw [hr0] at h1 h2
      constructor <;> linarith [le_abs_self (D₁ z), le_abs_self (D₂ z), abs_nonneg (D₁ z),
        abs_nonneg (D₂ z)]
    have hKclosed : IsClosed K :=
      (isClosed_eq (continuous_apply y₀) continuous_const).inter
        (isClosed_le continuous_fitLoss continuous_const)
    have hKcompact : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded hKclosed (Metric.isBounded_closedBall.subset hKsub)
    have h0K : (0 : Y → ℝ) ∈ K := ⟨rfl, le_rfl⟩
    obtain ⟨r, hrK, hrmin⟩ :=
      hKcompact.exists_isMinOn ⟨0, h0K⟩ continuous_fitLoss.continuousOn
    have hglobal : ∀ r', fitLoss n r ≤ fitLoss n r' := by
      intro r'
      have e : fitLoss n (fun y => r' y + -r' y₀) = fitLoss n r' := fitLoss_add_const _ _
      by_cases hr'B : fitLoss n r' ≤ B
      · rw [← e]
        exact hrmin ⟨by simp, by rw [e]; exact hr'B⟩
      · exact (hrmin h0K).trans (le_of_lt (not_le.1 hr'B))
    refine ⟨r, ⟨hrK.1, hglobal⟩, fun r₂ ⟨hr₂0, hr₂min⟩ => ?_⟩
    -- uniqueness by strict convexity along the wins
    have hagree : ∀ a b, beat n a b → (r₂ - r) a = (r₂ - r) b := by
      intro a b hab
      by_contra hne
      set m : Y → ℝ := fun y => (1 / 2 : ℝ) * r y + (1 / 2 : ℝ) * r₂ y
      have hterm : ∀ y y', n y y' * softplus (m y' - m y) ≤
          (1 / 2 : ℝ) * (n y y' * softplus (r y' - r y)) +
            (1 / 2 : ℝ) * (n y y' * softplus (r₂ y' - r₂ y)) := fun y y' => by
        have h := convexOn_softplus.2 (Set.mem_univ (r y' - r y)) (Set.mem_univ (r₂ y' - r₂ y))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h
        have e : m y' - m y = 1 / 2 * (r y' - r y) + 1 / 2 * (r₂ y' - r₂ y) := by
          simp only [m]
          ring
        rw [e]
        nlinarith [hn y y']
      have hstrict : n a b * softplus (m b - m a) <
          (1 / 2 : ℝ) * (n a b * softplus (r b - r a)) +
            (1 / 2 : ℝ) * (n a b * softplus (r₂ b - r₂ a)) := by
        have hne' : r b - r a ≠ r₂ b - r₂ a := fun h => hne (by simp only [Pi.sub_apply]; linarith)
        have h := strictConvexOn_softplus.2 (Set.mem_univ (r b - r a))
          (Set.mem_univ (r₂ b - r₂ a)) hne' (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h
        have e : m b - m a = 1 / 2 * (r b - r a) + 1 / 2 * (r₂ b - r₂ a) := by
          simp only [m]
          ring
        rw [e]
        nlinarith [hab.2]
      have hlt : fitLoss n m < (1 / 2 : ℝ) * fitLoss n r + (1 / 2 : ℝ) * fitLoss n r₂ := by
        simp only [fitLoss, mul_sum, ← sum_add_distrib]
        refine sum_lt_sum (fun y _ => sum_le_sum fun y' _ => hterm y y')
          ⟨a, mem_univ a, sum_lt_sum (fun y' _ => hterm a y') ⟨b, mem_univ b, hstrict⟩⟩
      have h1 := hglobal m
      have h2 := hglobal r₂
      have h3 := hr₂min r
      linarith
    have h := along (r₂ - r) hagree
    funext z
    have := h y₀ z (hc y₀ z)
    simp only [Pi.sub_apply, hr₂0, hrK.1] at this
    linarith

/-- **When a group never beat the others.** Let $Y$ be a finite set of answers, and for $y, y' \in
Y$ let $n(y, y') \ge 0$ be a nonnegative weight. The likelihood interpretation below is for counts
of wins in independent comparisons; otherwise the formula defines a weighted loss. The loss of a
reward $r : Y \to \mathbb{R}$ is

$$L(r) = \sum_{y, y' \in Y} n(y, y') \log\bigl(1 + e^{-(r(y) - r(y'))}\bigr),$$

minus the log-likelihood of the wins in the Bradley–Terry model, in which $y$ beats $y'$ with
probability $1 / (1 + e^{-(r(y) - r(y'))})$; a fit, or maximum-likelihood reward, is a reward that
minimizes $L$. Say that $y$ beat $y'$ when $y \ne y'$ and $n(y, y') > 0$. Let $S \subseteq Y$ be
such that no answer of $S$ beat an answer outside $S$, and for a reward $r$ and a real $t$ let $r_t$
be $r$ with the rewards outside $S$ raised by $t$. Then:

1. if some answer outside $S$ beat an answer of $S$, then $L(r_t) < L(r)$ for every reward $r$ and
   every $t > 0$, and no fit exists;
2. if no answer outside $S$ beat an answer of $S$ either, then $L(r_t) = L(r)$ for every reward $r$
   and every real $t$. When both groups are nonempty, the loss does not determine their relative
   reward levels.

Source: The obstruction from a split with no wins in one direction is the necessity argument for the
existence and uniqueness criterion of L. R. Ford, Jr., *Solution of a Ranking Problem from Binary
Comparisons*, American Mathematical Monthly 64, 1957 (not read; unverified). Here the effect of
shifting the rewards is stated explicitly for arbitrary nonnegative real weights. -/
theorem fit_of_split [DecidableEq Y] (hn : ∀ y y', 0 ≤ n y y') (S : Finset Y)
    (hS : ∀ a ∈ S, ∀ b ∉ S, n a b = 0) :
    ((∃ a ∉ S, ∃ b ∈ S, 0 < n a b) →
      (∀ r t, 0 < t → fitLoss n (raise S r t) < fitLoss n r) ∧
        ¬ ∃ r, ∀ r', fitLoss n r ≤ fitLoss n r') ∧
    ((∀ a ∉ S, ∀ b ∈ S, n a b = 0) → ∀ r t, fitLoss n (raise S r t) = fitLoss n r) := by
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ => ?_, fun h0 r t => ?_⟩
  · have hlt : ∀ r t, 0 < t → fitLoss n (raise S r t) < fitLoss n r := by
      intro r t ht
      have hle : ∀ y y', n y y' * softplus (raise S r t y' - raise S r t y) ≤
          n y y' * softplus (r y' - r y) := fun y y' => by
        rw [term_raise S hS]
        split_ifs
        · exact mul_le_mul_of_nonneg_left (softplus_strictMono.monotone (by linarith)) (hn y y')
        · exact le_rfl
      have hstr : n a b * softplus (raise S r t b - raise S r t a) <
          n a b * softplus (r b - r a) := by
        have hc : a ∉ S ∧ b ∈ S := ⟨ha, hb⟩
        rw [term_raise S hS]
        simp only [hc, and_self, not_false_eq_true, ite_true]
        exact mul_lt_mul_of_pos_left (softplus_strictMono (by linarith)) hab
      exact sum_lt_sum (fun y _ => sum_le_sum fun y' _ => hle y y')
        ⟨a, mem_univ a, sum_lt_sum (fun y' _ => hle a y') ⟨b, mem_univ b, hstr⟩⟩
    refine ⟨hlt, fun ⟨r, hr⟩ => ?_⟩
    exact (lt_irrefl _ ((hr _).trans_lt (hlt r 1 one_pos)))
  · refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    rw [term_raise S hS]
    split_ifs with h
    · rw [h0 y h.1 y' h.2, zero_mul, zero_mul]
    · rfl

end Cslib.MachineLearning.BradleyTerryMaximumLikelihood
