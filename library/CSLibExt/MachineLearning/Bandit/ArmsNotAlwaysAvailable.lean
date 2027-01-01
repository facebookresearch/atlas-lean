/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.UCB1.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Probability.HoeffdingBounded

/-!
# Bandits in which some arms are not available

In every round only some arms can be played: a server is down, a product is sold out, a tool
cannot be used. The best arm then changes with the set of available arms, so the regret is
measured against the best available arm. This file shows that UCB1 restricted to the available
arms still has a regret of order `log n`, with the smallest positive gap of each arm in place of
its gap to the best arm.

The rewards come from stacks: the `m`-th play of arm `j` (counted from `0`) yields `X j m`, and for
every arm the rewards are independent, with values in `[0, 1]` and a common mean `μ j`. The set
`S t` of arms available after `t` plays is fixed in advance. An arm sequence follows UCB1 on the
available arms when it plays, after `t` plays, an arm of `S t`: one not yet played if there is
one, and otherwise one maximizing `μ̂ i + √(2 log t / N i)`, with any choice among several such
arms. Expectations of quantities that need not be measurable are lower expectations.

* If `S t` is nonempty for every `t`, such an arm sequence exists, with fixed choices.
* For every arm `j`, every `g > 0` and every `n`, the expected number of rounds `t < n` in which
  `j` is played while an arm `i ∈ S t` with `μ i - μ j ≥ g` is available is at most
  `8 log n / g² + 3/2`.
* If `S t` is nonempty for every `t` and `0 < δ j ≤ μ i - μ j` whenever `μ j < μ i`, the expected
  regret `∑_{t < n} (max_{i ∈ S t} μ i - μ (A t))` is at most the sum, over the arms `j` of mean
  below the largest, of `16 log n / δ j + 3/2 (max_i μ i - μ j)`.

## Statements

* `isAvailableUCB1Run_availableUCB1Arm`: a run exists.
* `lintegral_card_gap_le`: the plays with a gap at least `g`.
* `lintegral_regret_le`: the regret against the best available arm.

## References

* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit
  problem*, Machine Learning 47 (2002) 235–256 (not read; unverified)
* R. Kleinberg, A. Niculescu-Mizil and Y. Sharma, *Regret bounds for sleeping experts and
  bandits*, Machine Learning 80, 2010 (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open Cslib.MachineLearning.UCB1
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit.ArmsNotAlwaysAvailable

variable {K : ℕ}

/-- **Runs of UCB1 restricted to the available arms.** Let $K$ be a number of arms, $x_{j,m}$ real
numbers, the reward of the $m$-th play of arm $j$ (counted from $0$), and $S_t$ a set of arms for
every $t$. After $t$ plays, with $N_i$ plays of the arm $i$ and $\hat\mu_i$ the mean of their
rewards, the index of $i$ is the UCB1 index $\hat\mu_i + \sqrt{2 \log t / N_i}$. An arm sequence
$A_0, A_1, \dots$ is such a run when, for every $t$, with the play counts of $A_0, \dots, A_{t-1}$:
$A_t \in S_t$; $A_t$ has not been played before whenever some arm of $S_t$ has not; and, when every
arm of $S_t$ has been played, $A_t$ has the largest index among the arms of $S_t$.

Source: restricting an upper-confidence policy to available arms is known from R. Kleinberg, A.
Niculescu-Mizil and Y. Sharma, *Regret bounds for sleeping experts and bandits*, Machine Learning
80, 2010 (not read; unverified). Introduced here: the predicate on reward stacks and arm sequences
with unrestricted tie breaking. -/
def IsAvailableUCB1Run (S : ℕ → Finset (Fin K)) (x : Fin K → ℕ → ℝ) (A : ℕ → Fin K) : Prop :=
  ∀ t, A t ∈ S t ∧
    ((∃ j ∈ S t, Nat.count (A · = j) t = 0) → Nat.count (A · = A t) t = 0) ∧
    ((∀ j ∈ S t, 0 < Nat.count (A · = j) t) →
      ∀ j ∈ S t, ucb1Index x t (fun k ↦ Nat.count (A · = k) t) j ≤
        ucb1Index x t (fun k ↦ Nat.count (A · = k) t) (A t))

/-- **Choice of UCB1 among the available arms.** Let $K$ be a number of arms, $x_{j,m}$ real
numbers, the reward of the $m$-th play of arm $j$ (counted from $0$), and $S_t$ a set of arms for
every $t$. After $t$ plays, with $N_i$ plays of the arm $i$ and $\hat\mu_i$ the mean of their
rewards, the index of $i$ is the UCB1 index $\hat\mu_i + \sqrt{2 \log t / N_i}$. For $K \ge 1$ and
play counts $c_i$, the choice after $t$ plays is an arm of $S_t$ with $c_i = 0$ if there is one,
otherwise an arm of $S_t$ of largest index computed with the counts $c_i$, and the arm $0$ when
$S_t$ is empty; among several candidates a fixed one is chosen.

Source: introduced here. -/
noncomputable def chooseArm [NeZero K] (S : ℕ → Finset (Fin K)) (x : Fin K → ℕ → ℝ) (t : ℕ)
    (c : Fin K → ℕ) : Fin K :=
  if h : ∃ j ∈ S t, c j = 0 then h.choose
  else if h' : (S t).Nonempty then ((S t).exists_max_image (ucb1Index x t c) h').choose
  else 0

/-- **The recursive UCB1 arm sequence with fixed choices and fallback arm $0$ for an empty set.**
Let $K$ be a number of arms, $x_{j,m}$ real numbers, the reward of the $m$-th play of arm $j$
(counted from $0$), and $S_t$ a set of arms for every $t$. After $t$ plays, with $N_i$ plays of the
arm $i$ and $\hat\mu_i$ the mean of their rewards, the index of $i$ is the UCB1 index $\hat\mu_i +
\sqrt{2 \log t / N_i}$. For $K \ge 1$, the arm $A_t$ played after $t$ plays is chosen, with the play
counts of $A_0, \dots, A_{t-1}$, as an arm of $S_t$ not yet played if there is one, otherwise an arm
of $S_t$ of largest index, and otherwise the arm $0$, with a fixed choice among several candidates;
the sequence is defined by recursion on $t$.

Source: introduced here. -/
noncomputable def availableUCB1Arm [NeZero K] (S : ℕ → Finset (Fin K)) (x : Fin K → ℕ → ℝ)
    (t : ℕ) : Fin K :=
  chooseArm S x t fun j ↦ ((range t).attach.filter fun u ↦ availableUCB1Arm S x u.1 = j).card
termination_by t
decreasing_by all_goals exact mem_range.mp ‹↥(range t)›.2

-- The run with fixed choices, with the play counts written with `Nat.count`.
private theorem availableUCB1Arm_eq [NeZero K] (S : ℕ → Finset (Fin K)) (x : Fin K → ℕ → ℝ)
    (t : ℕ) : availableUCB1Arm S x t =
      chooseArm S x t fun j ↦ Nat.count (availableUCB1Arm S x · = j) t := by
  have hc : (fun j ↦ ((range t).attach.filter fun u ↦ availableUCB1Arm S x u.1 = j).card) =
      fun j ↦ Nat.count (availableUCB1Arm S x · = j) t := by
    funext j
    rw [Nat.count_eq_card_filter_range, filter_attach (fun u ↦ availableUCB1Arm S x u = j),
      card_map, card_attach]
  rw [availableUCB1Arm, hc]

/-- **For $K \ge 1$ arms, if $S_t$ is nonempty for every $t$, some arm sequence plays in each round
an arm of $S_t$: one not yet played if there is one, and otherwise one maximizing $\hat\mu_i +
\sqrt{2 \log t / N_i}$.** Let $K \ge 1$ be a number of arms and $x_{j,m}$ real numbers, the reward
of the $m$-th play of arm $j$ (counted from $0$), and let $S_t$ be a nonempty set of arms for every
$t$. Then the arm sequence that plays, after $t$ plays, an arm of $S_t$ not yet played if there is
one, and otherwise an arm of $S_t$ maximizing $\hat\mu_i + \sqrt{2 \log t / N_i}$, where $N_i$ is
the number of plays of arm $i$ so far and $\hat\mu_i$ the mean of their rewards, with a fixed choice
among several such arms, plays in every round an arm of $S_t$, one not yet played whenever $S_t$
contains one, and otherwise an arm of $S_t$ of largest value of $\hat\mu_i + \sqrt{2 \log t / N_i}$.

Source: derived here. -/
theorem isAvailableUCB1Run_availableUCB1Arm [NeZero K] {S : ℕ → Finset (Fin K)}
    (hS : ∀ t, (S t).Nonempty) (x : Fin K → ℕ → ℝ) :
    IsAvailableUCB1Run S x (availableUCB1Arm S x) := by
  intro t
  have hA := availableUCB1Arm_eq S x t
  unfold chooseArm at hA
  by_cases h : ∃ j ∈ S t, Nat.count (availableUCB1Arm S x · = j) t = 0
  · rw [dite_eq_left h] at hA
    have hspec := h.choose_spec
    refine ⟨by rw [hA]; exact hspec.1, fun _ ↦ by rw [hA]; exact hspec.2, fun hall ↦ ?_⟩
    exact absurd (hall _ hspec.1) (by rw [hspec.2]; exact lt_irrefl 0)
  · rw [dite_eq_right h, dite_eq_left (hS t)] at hA
    have hspec := ((S t).exists_max_image
      (ucb1Index x t fun j ↦ Nat.count (availableUCB1Arm S x · = j) t) (hS t)).choose_spec
    refine ⟨by rw [hA]; exact hspec.1, fun h' ↦ absurd h' h, fun _ j hj ↦ ?_⟩
    rw [hA]
    exact hspec.2 j hj

-- Two different arms have together been played at most `t` times in the first `t` plays.
private theorem count_add_count_le {A : ℕ → Fin K} {a j : Fin K} (h : a ≠ j) (t : ℕ) :
    Nat.count (A · = a) t + Nat.count (A · = j) t ≤ t := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
    ← card_union_of_disjoint (disjoint_filter.2 fun u _ h1 h2 ↦ h (h1.symm.trans h2))]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans
    (card_range t).le

-- The plays of `j` in rounds with a property `Q` number at most `ℓ` plus those made after at least
-- `ℓ` plays of `j`.
private theorem card_le_add_card (A : ℕ → Fin K) (j : Fin K) (Q : ℕ → Prop) [DecidablePred Q]
    (ℓ n : ℕ) :
    ((range n).filter fun t ↦ A t = j ∧ Q t).card ≤
      ℓ + ((range n).filter fun t ↦ (A t = j ∧ Q t) ∧ ℓ ≤ Nat.count (A · = j) t).card := by
  -- The plays counted are plays of `j`.
  have hle : ∀ n, ((range n).filter fun t ↦ A t = j ∧ Q t).card ≤ Nat.count (A · = j) n :=
    fun n ↦ by
      rw [Nat.count_eq_card_filter_range]
      exact card_le_card fun t ht ↦ by
        simp only [mem_filter] at ht ⊢
        exact ⟨ht.1, ht.2.1⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert, filter_insert]
    by_cases hc : A n = j ∧ Q n
    · by_cases hl : ℓ ≤ Nat.count (A · = j) n
      · rw [ite_eq_left hc, ite_eq_left ⟨hc, hl⟩, card_insert_of_notMem (by simp),
          card_insert_of_notMem (by simp)]
        omega
      · rw [ite_eq_left hc, ite_eq_right (fun h ↦ hl h.2), card_insert_of_notMem (by simp)]
        have := hle n
        omega
    · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc h.1)]
      exact ih

-- The exploration bonus `√(2 log t / s)` of an arm played `s` times, after `t` plays.
private noncomputable def bonusAt (t s : ℕ) : ℝ := √(2 * log t / s)

-- For every `t ≥ 1` and `s ≥ 1`, the mean of the first `s` terms of an independent sequence with
-- values in `[0, 1]` and common mean `μ` lies at least `√(2 log t / s)` below `μ` with probability
-- at most `t⁻⁴`, and at least `√(2 log t / s)` above `μ` with probability at most `t⁻⁴`:
-- Hoeffding's inequality, whose bound `exp (-2 s (2 log t / s))` is `t⁻⁴`.
private theorem measureReal_deviation_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P) (hmeas : ∀ m, Measurable (Y m))
    (hrange : ∀ m, ∀ᵐ ω ∂P, Y m ω ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ}
    (hmean : ∀ m, ∫ ω, Y m ω ∂P = μ) {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    P.real {ω | (∑ m ∈ range s, Y m ω) / s ≤ μ - bonusAt t s} ≤ 1 / (t : ℝ) ^ 4 ∧
      P.real {ω | μ + bonusAt t s ≤ (∑ m ∈ range s, Y m ω) / s} ≤ 1 / (t : ℝ) ^ 4 := by
  have hZ := hind.precomp (g := fun k : Fin s ↦ (k : ℕ)) Fin.val_injective
  have hs' : (s : ℝ) ≠ 0 := by positivity
  -- The centred average of the first `s` terms.
  have havg : ∀ ω, (1 / s : ℝ) * ∑ k : Fin s, Y k ω - (1 / s : ℝ) * ∑ k : Fin s, P[Y k] =
      (∑ m ∈ range s, Y m ω) / s - μ := fun ω ↦ by
    simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_range (fun m ↦ Y m ω)]
    field_simp
  -- Hoeffding's bound at the bonus.
  have hexp : exp (-2 * s * bonusAt t s ^ 2 / (1 - 0) ^ 2) = 1 / (t : ℝ) ^ 4 := by
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    rw [bonusAt, sq_sqrt (by positivity), sub_zero, one_pow, div_one,
      show -2 * (s : ℝ) * (2 * log t / s) = -((4 : ℕ) * log t) by field_simp; push_cast; ring,
      exp_neg, exp_nat_mul, exp_log ht', one_div]
  have hc : 0 ≤ bonusAt t s := sqrt_nonneg _
  have h1 := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le hZ
    (fun k ↦ (hmeas k).aemeasurable) (fun k ↦ hrange k) hc
  have h2 := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hZ
    (fun k ↦ (hmeas k).aemeasurable) (fun k ↦ hrange k) hc
  rw [hexp] at h1 h2
  constructor
  · refine le_of_eq_of_le (congrArg P.real (Set.ext fun ω ↦ ?_)) h1
    simp only [Set.mem_ofPred_eq, havg]
    constructor <;> intro h <;> linarith
  · refine le_of_eq_of_le (congrArg P.real (Set.ext fun ω ↦ ?_)) h2
    simp only [Set.mem_ofPred_eq, havg]
    constructor <;> intro h <;> linarith

-- On a path, the rounds before `n` in which `j` is played while an available arm has a mean at
-- least `g` above that of `j` number at most `ℓ` plus the number of pairs `(t, s)` for which the
-- mean of the first `s` rewards of the best available arm `b t` lies at least `bonusAt t s` below
-- its mean, or that of the first `s` rewards of `j`, with `s ≥ ℓ`, lies at least `bonusAt t s`
-- above `μ j`, provided `2 bonusAt t s ≤ g` for `ℓ ≤ s ≤ t < n`.
private theorem card_gap_le {S : ℕ → Finset (Fin K)} {x : Fin K → ℕ → ℝ} {A : ℕ → Fin K}
    (hA : IsAvailableUCB1Run S x A) (μ : Fin K → ℝ) (j : Fin K) {g : ℝ} (hg : 0 < g)
    (b : ℕ → Fin K) (hb : ∀ t, (S t).Nonempty → b t ∈ S t ∧ ∀ i ∈ S t, μ i ≤ μ (b t))
    {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hgap : ∀ t ∈ range n, ∀ s ∈ Icc ℓ t, 2 * bonusAt t s ≤ g) :
    (((range n).filter fun t ↦ A t = j ∧ ∃ i ∈ S t, g ≤ μ i - μ j).card : ℝ) ≤
      ℓ + ∑ t ∈ range n,
        ((∑ s ∈ Icc 1 (t - 1),
          if (∑ m ∈ range s, x (b t) m) / s ≤ μ (b t) - bonusAt t s then (1 : ℝ) else 0) +
        ∑ s ∈ Icc ℓ (t - 1),
          if μ j + bonusAt t s ≤ (∑ m ∈ range s, x j m) / s then (1 : ℝ) else 0) := by
  have key := card_le_add_card A j (fun t ↦ ∃ i ∈ S t, g ≤ μ i - μ j) ℓ n
  have hcast : (((range n).filter fun t ↦ A t = j ∧ ∃ i ∈ S t, g ≤ μ i - μ j).card : ℝ) ≤
      ℓ + ∑ t ∈ range n, (if (A t = j ∧ ∃ i ∈ S t, g ≤ μ i - μ j) ∧
        ℓ ≤ Nat.count (A · = j) t then (1 : ℝ) else 0) := by
    rw [← Finset.natCast_card_filter]
    exact_mod_cast key
  refine hcast.trans (add_le_add le_rfl (sum_le_sum fun t ht ↦ ?_))
  have hnn : ∀ t : ℕ, (0 : ℝ) ≤ (∑ s ∈ Icc 1 (t - 1),
      if (∑ m ∈ range s, x (b t) m) / s ≤ μ (b t) - bonusAt t s then (1 : ℝ) else 0) +
      ∑ s ∈ Icc ℓ (t - 1), if μ j + bonusAt t s ≤ (∑ m ∈ range s, x j m) / s then (1 : ℝ) else 0 :=
    fun t ↦ add_nonneg (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  split_ifs with hcond
  swap
  · exact hnn t
  obtain ⟨⟨hAt, i, hi, hgi⟩, hl⟩ := hcond
  obtain ⟨hbS, hbmax⟩ := hb t ⟨i, hi⟩
  have hgb : g ≤ μ (b t) - μ j := hgi.trans (by linarith [hbmax i hi])
  have hbj : b t ≠ j := fun h ↦ by rw [h] at hgb; linarith
  -- Every available arm has been played, since `j` has.
  have hpos : ∀ k ∈ S t, 0 < Nat.count (A · = k) t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk, hk0⟩ := hcon
    have h0 := (hA t).2.1 ⟨k, hk, Nat.le_zero.mp hk0⟩
    rw [hAt] at h0
    omega
  have hidx := (hA t).2.2 hpos (b t) hbS
  rw [hAt] at hidx
  set s₀ := Nat.count (A · = b t) t with hs₀
  set s₁ := Nat.count (A · = j) t with hs₁
  have hsum := count_add_count_le (A := A) hbj t
  have h0pos : 1 ≤ s₀ := hpos (b t) hbS
  have hs₀m : s₀ ∈ Icc 1 (t - 1) := mem_Icc.mpr ⟨h0pos, by omega⟩
  have hs₁m : s₁ ∈ Icc ℓ (t - 1) := mem_Icc.mpr ⟨hl, by omega⟩
  have hg2 := hgap t ht s₁ (mem_Icc.mpr ⟨hl, by omega⟩)
  change (∑ m ∈ range s₀, x (b t) m) / s₀ + bonusAt t s₀ ≤
    (∑ m ∈ range s₁, x j m) / s₁ + bonusAt t s₁ at hidx
  have hterm : (1 : ℝ) ≤
      (if (∑ m ∈ range s₀, x (b t) m) / s₀ ≤ μ (b t) - bonusAt t s₀ then (1 : ℝ) else 0) +
      (if μ j + bonusAt t s₁ ≤ (∑ m ∈ range s₁, x j m) / s₁ then (1 : ℝ) else 0) := by
    by_cases h7 : (∑ m ∈ range s₀, x (b t) m) / s₀ ≤ μ (b t) - bonusAt t s₀
    · rw [ite_eq_left h7]
      split_ifs <;> norm_num
    · by_cases h8 : μ j + bonusAt t s₁ ≤ (∑ m ∈ range s₁, x j m) / s₁
      · rw [ite_eq_right h7, ite_eq_left h8]; norm_num
      · exfalso
        linarith [not_le.mp h7, not_le.mp h8]
  have h7le : (if (∑ m ∈ range s₀, x (b t) m) / s₀ ≤ μ (b t) - bonusAt t s₀ then (1 : ℝ) else 0) ≤
      ∑ s ∈ Icc 1 (t - 1),
        if (∑ m ∈ range s, x (b t) m) / s ≤ μ (b t) - bonusAt t s then (1 : ℝ) else 0 :=
    single_le_sum (f := fun s ↦
      if (∑ m ∈ range s, x (b t) m) / s ≤ μ (b t) - bonusAt t s then (1 : ℝ) else 0)
      (fun _ _ ↦ by split_ifs <;> norm_num) hs₀m
  have h8le : (if μ j + bonusAt t s₁ ≤ (∑ m ∈ range s₁, x j m) / s₁ then (1 : ℝ) else 0) ≤
      ∑ s ∈ Icc ℓ (t - 1), if μ j + bonusAt t s ≤ (∑ m ∈ range s, x j m) / s then (1 : ℝ) else 0 :=
    single_le_sum (f := fun s ↦
      if μ j + bonusAt t s ≤ (∑ m ∈ range s, x j m) / s then (1 : ℝ) else 0)
      (fun _ _ ↦ by split_ifs <;> norm_num) hs₁m
  linarith

-- `∑_{t < n} (t - 1) / t⁴ ≤ 1/4`.
private theorem sum_div_pow_four_le (n : ℕ) :
    ∑ t ∈ range n, (((t - 1 : ℕ) : ℝ) / (t : ℝ) ^ 4) ≤ 1 / 4 := by
  -- For `n ≥ 2` the sum is at most `1/4 - 1/(2 (n - 1) n)`.
  have key : ∀ n : ℕ, 2 ≤ n → ∑ t ∈ range n, (((t - 1 : ℕ) : ℝ) / (t : ℝ) ^ 4) ≤
      1 / 4 - 1 / (2 * ((n : ℝ) - 1) * n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.sum_range_succ]
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]
      rw [show ((n + 1 : ℕ) : ℝ) - 1 = n by push_cast; ring, show ((n + 1 : ℕ) : ℝ) = n + 1 by
        push_cast; ring]
      have h1 : (0 : ℝ) < n - 1 := by linarith
      have h0 : (0 : ℝ) < n := by linarith
      have e : 1 / (2 * ((n : ℝ) - 1) * n) - 1 / (2 * (n : ℝ) * (n + 1)) =
          1 / (((n : ℝ) - 1) * n * (n + 1)) := by
        field_simp
        ring
      have hpos : (0 : ℝ) < ((n : ℝ) - 1) * n * (n + 1) := mul_pos (mul_pos h1 h0) (by linarith)
      have hstep : ((n : ℝ) - 1) / (n : ℝ) ^ 4 ≤ 1 / (((n : ℝ) - 1) * n * (n + 1)) := by
        rw [div_le_div_iff₀ (by positivity) hpos]
        have : ((n : ℝ) - 1) * (((n : ℝ) - 1) * n * (n + 1)) = n ^ 4 - n ^ 3 - n ^ 2 + n := by
          ring
        rw [this]
        nlinarith
      linarith
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num [Finset.sum_range_succ]
  · have h1 := key n h
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have : 0 ≤ 1 / (2 * ((n : ℝ) - 1) * n) := by
      have : 0 < 2 * ((n : ℝ) - 1) * n := by nlinarith
      positivity
    linarith

-- The number of plays of `j` while an available arm has a mean at least `g` above it is at most
-- an integrable function of the rewards, of integral at most `8 log n / g² + 3/2`.
private theorem exists_bound_card_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin K → ℕ → Ω → ℝ} (hmeas : ∀ j m, Measurable (X j m))
    (hind : ∀ j, iIndepFun (X j) P) (hrange : ∀ j m, ∀ᵐ ω ∂P, X j m ω ∈ Set.Icc (0 : ℝ) 1)
    {μ : Fin K → ℝ} (hmean : ∀ j m, ∫ ω, X j m ω ∂P = μ j) {S : ℕ → Finset (Fin K)}
    {A : Ω → ℕ → Fin K} (hA : ∀ ω, IsAvailableUCB1Run S (fun j m ↦ X j m ω) (A ω)) (j : Fin K)
    {g : ℝ} (hg : 0 < g) (n : ℕ) :
    ∃ F : Ω → ℝ, Integrable F P ∧ (∀ ω, 0 ≤ F ω) ∧
      (∀ ω, (((range n).filter fun t ↦ A ω t = j ∧ ∃ i ∈ S t, g ≤ μ i - μ j).card : ℝ) ≤ F ω) ∧
      ∫ ω, F ω ∂P ≤ 8 * log n / g ^ 2 + 3 / 2 := by
  -- The best available arm of each round, fixed in advance.
  set b : ℕ → Fin K := fun t ↦
    if h : (S t).Nonempty then ((S t).exists_max_image μ h).choose else j with hbdef
  have hb : ∀ t, (S t).Nonempty → b t ∈ S t ∧ ∀ i ∈ S t, μ i ≤ μ (b t) := fun t h ↦ by
    simp only [hbdef, dite_eq_left h]
    exact ((S t).exists_max_image μ h).choose_spec
  -- The threshold `ℓ`.
  set ℓ : ℕ := max 1 ⌈8 * log n / g ^ 2⌉₊ with hℓdef
  have hlogn : 0 ≤ log n := log_natCast_nonneg n
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hℓge : 8 * log n / g ^ 2 ≤ ℓ :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have h8 : 0 ≤ 8 * log n / g ^ 2 := by positivity
  have hℓle : (ℓ : ℝ) ≤ 8 * log n / g ^ 2 + 1 := by
    rw [hℓdef, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one h8).le
  -- Beyond the threshold, twice the bonus is at most `g`.
  have hgap : ∀ t ∈ range n, ∀ s ∈ Icc ℓ t, 2 * bonusAt t s ≤ g := by
    intro t ht s hs
    rw [mem_range] at ht
    obtain ⟨hs1, hst⟩ := mem_Icc.mp hs
    have hspos : (0 : ℝ) < s := by exact_mod_cast hℓ1.trans hs1
    have htpos : (0 : ℝ) < t := by exact_mod_cast (hℓ1.trans hs1).trans hst
    have hlogt : log t ≤ log n := log_le_log htpos (by exact_mod_cast ht.le)
    have hsg : 8 * log n ≤ s * g ^ 2 := by
      have := hℓge.trans (by exact_mod_cast hs1 : (ℓ : ℝ) ≤ s)
      rwa [div_le_iff₀ (by positivity)] at this
    have h2 : 2 * bonusAt t s = √(8 * log t / s) := by
      rw [bonusAt, show (8 : ℝ) * log t / s = 2 ^ 2 * (2 * log t / s) by ring,
        sqrt_mul (by positivity), sqrt_sq (by norm_num)]
    rw [h2, ← sqrt_sq hg.le]
    refine sqrt_le_sqrt ?_
    rw [div_le_iff₀ hspos]
    nlinarith
  -- The two kinds of deviation of an empirical mean.
  set E₇ : ℕ → ℕ → Set Ω := fun t s ↦
    {ω | (∑ m ∈ range s, X (b t) m ω) / s ≤ μ (b t) - bonusAt t s} with hE₇
  set E₈ : ℕ → ℕ → Set Ω := fun t s ↦
    {ω | μ j + bonusAt t s ≤ (∑ m ∈ range s, X j m ω) / s} with hE₈
  have hmeasSum : ∀ k s, Measurable fun ω ↦ (∑ m ∈ range s, X k m ω) / s := fun k s ↦
    (Finset.measurable_fun_sum _ fun m _ ↦ hmeas k m).div_const _
  have hE₇m : ∀ t s, MeasurableSet (E₇ t s) := fun t s ↦
    measurableSet_le (hmeasSum (b t) s) measurable_const
  have hE₈m : ∀ t s, MeasurableSet (E₈ t s) := fun t s ↦
    measurableSet_le measurable_const (hmeasSum j s)
  have hI₇ : ∀ t s, Integrable ((E₇ t s).indicator (1 : Ω → ℝ)) P := fun t s ↦
    (integrable_const (1 : ℝ)).indicator (hE₇m t s)
  have hI₈ : ∀ t s, Integrable ((E₈ t s).indicator (1 : Ω → ℝ)) P := fun t s ↦
    (integrable_const (1 : ℝ)).indicator (hE₈m t s)
  have hint : ∀ t, Integrable (fun ω ↦ ∑ s ∈ Icc 1 (t - 1), (E₇ t s).indicator (1 : Ω → ℝ) ω +
      ∑ s ∈ Icc ℓ (t - 1), (E₈ t s).indicator (1 : Ω → ℝ) ω) P := fun t ↦
    (integrable_finsetSum _ fun s _ ↦ hI₇ t s).add (integrable_finsetSum _ fun s _ ↦ hI₈ t s)
  set F : Ω → ℝ := fun ω ↦ ℓ + ∑ t ∈ range n, (∑ s ∈ Icc 1 (t - 1), (E₇ t s).indicator 1 ω +
    ∑ s ∈ Icc ℓ (t - 1), (E₈ t s).indicator 1 ω) with hF
  have hFint : Integrable F P :=
    (integrable_const _).add (integrable_finsetSum _ fun t _ ↦ hint t)
  have hpath : ∀ ω, (((range n).filter fun t ↦ A ω t = j ∧ ∃ i ∈ S t, g ≤ μ i - μ j).card : ℝ) ≤
      F ω := by
    intro ω
    refine (card_gap_le (hA ω) μ j hg b hb hℓ1 hgap).trans_eq ?_
    simp only [hF, Set.indicator_apply, Pi.one_apply, hE₇, hE₈, Set.mem_ofPred_eq]
  refine ⟨F, hFint, fun ω ↦ (Nat.cast_nonneg _).trans (hpath ω), hpath, ?_⟩
  -- The integral of the bound.
  have hFeq : ∫ ω, F ω ∂P = ℓ + ∑ t ∈ range n,
      (∑ s ∈ Icc 1 (t - 1), P.real (E₇ t s) + ∑ s ∈ Icc ℓ (t - 1), P.real (E₈ t s)) := by
    rw [hF, integral_add (integrable_const _) (integrable_finsetSum _ fun t _ ↦ hint t),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun t _ ↦ hint t]
    congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    rw [integral_add (integrable_finsetSum _ fun s _ ↦ hI₇ t s)
      (integrable_finsetSum _ fun s _ ↦ hI₈ t s), integral_finsetSum _ fun s _ ↦ hI₇ t s,
      integral_finsetSum _ fun s _ ↦ hI₈ t s]
    congr 1
    · exact sum_congr rfl fun s _ ↦ integral_indicator_one (hE₇m t s)
    · exact sum_congr rfl fun s _ ↦ integral_indicator_one (hE₈m t s)
  -- Each deviation has probability at most `t⁻⁴`.
  have hsum : ∑ t ∈ range n,
      (∑ s ∈ Icc 1 (t - 1), P.real (E₇ t s) + ∑ s ∈ Icc ℓ (t - 1), P.real (E₈ t s)) ≤ 1 / 2 := by
    calc _ ≤ ∑ t ∈ range n, 2 * (((t - 1 : ℕ) : ℝ) / (t : ℝ) ^ 4) := by
          refine sum_le_sum fun t _ ↦ ?_
          have h7 : ∀ s ∈ Icc 1 (t - 1), P.real (E₇ t s) ≤ 1 / (t : ℝ) ^ 4 := fun s hs ↦ by
            obtain ⟨hs1, hst⟩ := mem_Icc.mp hs
            exact (measureReal_deviation_le (hind (b t)) (hmeas (b t)) (hrange (b t))
              (hmean (b t)) (by omega) hs1).1
          have h8 : ∀ s ∈ Icc ℓ (t - 1), P.real (E₈ t s) ≤ 1 / (t : ℝ) ^ 4 := fun s hs ↦ by
            obtain ⟨hs1, hst⟩ := mem_Icc.mp hs
            exact (measureReal_deviation_le (hind j) (hmeas j) (hrange j) (hmean j) (by omega)
              (hℓ1.trans hs1)).2
          have c7 : ((Icc 1 (t - 1)).card : ℝ) = ((t - 1 : ℕ) : ℝ) := by simp
          have c8 : ((Icc ℓ (t - 1)).card : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
            simp only [Nat.card_Icc]; exact_mod_cast (by omega)
          have hnn : (0 : ℝ) ≤ 1 / (t : ℝ) ^ 4 := by positivity
          calc ∑ s ∈ Icc 1 (t - 1), P.real (E₇ t s) + ∑ s ∈ Icc ℓ (t - 1), P.real (E₈ t s)
              ≤ ((Icc 1 (t - 1)).card : ℝ) * (1 / (t : ℝ) ^ 4) +
                  ((Icc ℓ (t - 1)).card : ℝ) * (1 / (t : ℝ) ^ 4) := by
                rw [← nsmul_eq_mul, ← nsmul_eq_mul]
                exact add_le_add (sum_le_card_nsmul _ _ _ h7) (sum_le_card_nsmul _ _ _ h8)
            _ ≤ ((t - 1 : ℕ) : ℝ) * (1 / (t : ℝ) ^ 4) + ((t - 1 : ℕ) : ℝ) * (1 / (t : ℝ) ^ 4) := by
                rw [c7]; gcongr
            _ = 2 * (((t - 1 : ℕ) : ℝ) / (t : ℝ) ^ 4) := by ring
      _ = 2 * ∑ t ∈ range n, (((t - 1 : ℕ) : ℝ) / (t : ℝ) ^ 4) := by rw [mul_sum]
      _ ≤ 2 * (1 / 4) := by gcongr; exact sum_div_pow_four_le n
      _ = 1 / 2 := by norm_num
  rw [hFeq]
  linarith

/-- **For UCB1 on sets of available arms fixed in advance, with independent rewards in $[0, 1]$ of
common mean $\mu_i$ for each arm $i$, the expected number of the first $n$ rounds in which arm $j$
is played while an arm of mean at least $\mu_j + g$ is available is at most $8 \log n / g^2 + 3/2$
for $g > 0$.** Consider $K$ arms whose rewards come from stacks: the $m$-th play of arm $j$ (counted
from $0$) yields $X_{j,m}$, where for every arm $j$ the rewards $X_{j,0}, X_{j,1}, \dots$ are
independent random variables with values in $[0, 1]$ and common mean $\mu_j$. Let $S_t$ be the set
of arms available after $t$ plays, fixed in advance. An arm sequence follows UCB1 on the available
arms when, after $t$ plays, it plays an arm of $S_t$: one not yet played if there is one, and
otherwise one maximizing $\hat\mu_i + \sqrt{2 \log t / N_i}$, where $N_i$ is the number of plays of
arm $i$ so far and $\hat\mu_i$ the mean of their rewards; the choice among several such arms is free
and may depend on the outcome. Then for every arm sequence that follows UCB1 on the available arms,
every arm $j$, every $g > 0$ and every $n$, the expected number of rounds $t < n$ in which $j$ is
played and some arm $i \in S_t$ has $\mu_i - \mu_j \ge g$ is at most $8 \log n / g^2 + 3/2$, with
$\log 0 = 0$. Expectations of quantities that need not be measurable are lower expectations: the
supremum of the expectations of the measurable simple functions below them; for measurable
quantities they are the expectations.

Source: for a suboptimal arm $j$ in the classical UCB1 model with all arms available and $g = \max_i
\mu_i - \mu_j$, the pull-count bound with $1 + \pi^2/3$ in place of $3/2$ is due to P. Auer, N.
Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*, Machine
Learning 47 (2002) 235–256, Figure 1 and the proof of Theorem 1 (not read; unverified). Derived
here: the stated lower-expectation bound with constant $3/2$ for arbitrary $g > 0$ and availability
sets fixed in advance. -/
theorem lintegral_card_gap_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin K → ℕ → Ω → ℝ} (hmeas : ∀ j m, Measurable (X j m))
    (hind : ∀ j, iIndepFun (X j) P) (hrange : ∀ j m, ∀ᵐ ω ∂P, X j m ω ∈ Set.Icc (0 : ℝ) 1)
    {μ : Fin K → ℝ} (hmean : ∀ j m, ∫ ω, X j m ω ∂P = μ j) {S : ℕ → Finset (Fin K)}
    {A : Ω → ℕ → Fin K} (hA : ∀ ω, IsAvailableUCB1Run S (fun j m ↦ X j m ω) (A ω)) (j : Fin K)
    {g : ℝ} (hg : 0 < g) (n : ℕ) :
    ∫⁻ ω, (((range n).filter fun t ↦ A ω t = j ∧ ∃ i ∈ S t, g ≤ μ i - μ j).card : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (8 * log n / g ^ 2 + 3 / 2) := by
  obtain ⟨F, hFint, hF0, hpath, hFle⟩ :=
    exists_bound_card_gap hmeas hind hrange hmean hA j hg n
  calc ∫⁻ ω, (((range n).filter fun t ↦ A ω t = j ∧ ∃ i ∈ S t, g ≤ μ i - μ j).card : ℝ≥0∞) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (F ω) ∂P := lintegral_mono fun ω ↦ by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hpath ω)
    _ = ENNReal.ofReal (∫ ω, F ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hFint (Filter.Eventually.of_forall hF0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hFle

-- The element of `G` just below `g`, or `0` if there is none.
private noncomputable def prevGap (G : Finset ℝ) (g : ℝ) : ℝ :=
  (insert 0 (G.filter (· < g))).max' (insert_nonempty _ _)

-- The element just below lies in `G` or is `0`.
private theorem prevGap_mem (G : Finset ℝ) (g : ℝ) : prevGap G g ∈ insert 0 G := by
  have h := (insert 0 (G.filter (· < g))).max'_mem (insert_nonempty _ _)
  rw [mem_insert, mem_filter] at h
  rcases h with h | h
  · exact mem_insert.mpr (Or.inl h)
  · exact mem_insert_of_mem h.1

-- The element just below is nonnegative.
private theorem prevGap_nonneg (G : Finset ℝ) (g : ℝ) : 0 ≤ prevGap G g :=
  le_max' _ _ (mem_insert_self _ _)

-- Every element of `G` below `g` is at most the element just below.
private theorem le_prevGap {G : Finset ℝ} {g x : ℝ} (hx : x ∈ G) (hxg : x < g) :
    x ≤ prevGap G g :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hx, hxg⟩))

-- For positive elements, the element just below a positive `g` is below `g`.
private theorem prevGap_lt {G : Finset ℝ} {g : ℝ} (hg : 0 < g) : prevGap G g < g := by
  refine (max'_lt_iff _ _).mpr fun y hy ↦ ?_
  rw [mem_insert, mem_filter] at hy
  rcases hy with rfl | hy
  · exact hg
  · exact hy.2

-- Telescoping over the elements of a finite set of positive numbers up to one of them, or `0`.
private theorem sum_sub_prevGap {G : Finset ℝ} (hG : ∀ g ∈ G, 0 < g) (f : ℝ → ℝ) :
    ∀ Δ ∈ insert 0 G, ∑ g ∈ G.filter (· ≤ Δ), (f g - f (prevGap G g)) = f Δ - f 0 := by
  intro Δ hΔ
  induction h : (G.filter (· ≤ Δ)).card using Nat.strong_induction_on generalizing Δ with
  | _ k ih =>
    rcases mem_insert.mp hΔ with rfl | hΔG
    · have hE : G.filter (· ≤ 0) = ∅ :=
        filter_eq_empty_iff.mpr fun g hg ↦ not_le.mpr (hG g hg)
      rw [hE, sum_empty, sub_self]
    · have hΔ0 := hG Δ hΔG
      set p := prevGap G Δ
      have hpΔ : p < Δ := prevGap_lt hΔ0
      have hsplit : G.filter (· ≤ Δ) = insert Δ (G.filter (· ≤ p)) := by
        ext y
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hy, hyΔ⟩
          rcases hyΔ.lt_or_eq with hlt | rfl
          · exact Or.inr ⟨hy, le_prevGap hy hlt⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hy, hyp⟩)
          · exact ⟨hΔG, le_rfl⟩
          · exact ⟨hy, hyp.trans hpΔ.le⟩
      have hnotin : Δ ∉ G.filter (· ≤ p) := fun hm ↦ not_le.mpr hpΔ (mem_filter.mp hm).2
      have hcard : (G.filter (· ≤ p)).card < k := by
        rw [← h, hsplit, card_insert_of_notMem hnotin]
        exact Nat.lt_succ_self _
      rw [hsplit, sum_insert hnotin, ih _ hcard p (prevGap_mem G Δ) rfl]
      ring

-- The positive gaps between the mean of `j` and the larger means.
private noncomputable def gapSet (μ : Fin K → ℝ) (j : Fin K) : Finset ℝ :=
  (univ.filter fun i ↦ μ j < μ i).image fun i ↦ μ i - μ j

-- The gaps of `j` are positive.
private theorem gapSet_pos (μ : Fin K → ℝ) (j : Fin K) : ∀ g ∈ gapSet μ j, 0 < g := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
  exact sub_pos.mpr (mem_filter.mp hi).2

-- The weights `g - prevGap G g` sum to the largest element.
private theorem sum_weight_eq {G : Finset ℝ} (hG : ∀ g ∈ G, 0 < g) (hne : G.Nonempty) :
    ∑ g ∈ G, (g - prevGap G g) = G.max' hne := by
  have h := sum_sub_prevGap hG id (G.max' hne) (mem_insert_of_mem (G.max'_mem hne))
  have hF : G.filter (· ≤ G.max' hne) = G := filter_true_of_mem fun g hg ↦ le_max' G g hg
  rw [hF] at h
  simpa using h

-- The weights divided by the squares of the elements sum to at most `2 / δ` for `0 < δ ≤ min G`.
private theorem sum_weight_div_sq_le {G : Finset ℝ} (hG : ∀ g ∈ G, 0 < g) (hne : G.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hδG : ∀ g ∈ G, δ ≤ g) :
    ∑ g ∈ G, (g - prevGap G g) / g ^ 2 ≤ 2 / δ := by
  -- Each term is at most `1 / p - 1 / g`, plus `2 / g` when nothing lies below `g`.
  have hterm : ∀ g ∈ G, (g - prevGap G g) / g ^ 2 ≤ ((-(1 / g)) - (-(1 / prevGap G g))) +
      (if prevGap G g = 0 then 2 / g else 0) := by
    intro g hg
    have hg0 := hG g hg
    by_cases hp : prevGap G g = 0
    · rw [hp, ite_eq_left rfl, div_zero, neg_zero, sub_zero]
      field_simp
      ring_nf
      rfl
    · rw [ite_eq_right hp, add_zero]
      have hp0 : 0 < prevGap G g := lt_of_le_of_ne (prevGap_nonneg G g) (Ne.symm hp)
      have hpg := prevGap_lt (G := G) hg0
      rw [div_le_iff₀ (by positivity)]
      have e : ((-(1 / g)) - (-(1 / prevGap G g))) * g ^ 2 =
          (g - prevGap G g) * (g / prevGap G g) := by
        field_simp
        ring
      rw [e]
      have : 1 ≤ g / prevGap G g := (one_le_div hp0).mpr hpg.le
      nlinarith [sub_pos.mpr hpg]
  -- At most one element has nothing below it.
  have hone : (G.filter fun g ↦ prevGap G g = 0).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb ↦ ?_
    obtain ⟨haG, hpa⟩ := mem_filter.mp ha
    obtain ⟨hbG, hpb⟩ := mem_filter.mp hb
    by_contra hab
    rcases lt_or_gt_of_ne hab with h | h
    · have := le_prevGap haG h
      rw [hpb] at this
      linarith [hG a haG]
    · have := le_prevGap hbG h
      rw [hpa] at this
      linarith [hG b hbG]
  have htele := sum_sub_prevGap hG (fun x ↦ -(1 / x)) (G.max' hne)
    (mem_insert_of_mem (G.max'_mem hne))
  have hF : G.filter (· ≤ G.max' hne) = G := filter_true_of_mem fun g hg ↦ le_max' G g hg
  rw [hF] at htele
  have hmax0 : 0 < G.max' hne := hG _ (G.max'_mem hne)
  have hextra : ∑ g ∈ G, (if prevGap G g = 0 then 2 / g else 0) ≤ 2 / δ := by
    rw [← sum_filter]
    calc ∑ g ∈ G.filter (fun g ↦ prevGap G g = 0), 2 / g
        ≤ (G.filter fun g ↦ prevGap G g = 0).card • (2 / δ) :=
          sum_le_card_nsmul _ _ _ fun g hg ↦
            div_le_div_of_nonneg_left (by norm_num) hδ (hδG g (mem_filter.mp hg).1)
      _ ≤ 1 • (2 / δ) := nsmul_le_nsmul_left (by positivity) hone
      _ = 2 / δ := one_smul _ _
  calc ∑ g ∈ G, (g - prevGap G g) / g ^ 2
      ≤ ∑ g ∈ G, (((-(1 / g)) - (-(1 / prevGap G g))) +
          (if prevGap G g = 0 then 2 / g else 0)) := sum_le_sum hterm
    _ = (-(1 / G.max' hne) - -(1 / 0)) + ∑ g ∈ G, (if prevGap G g = 0 then 2 / g else 0) := by
        rw [sum_add_distrib, htele]
    _ ≤ 2 / δ := by
        rw [div_zero, neg_zero, sub_zero]
        have : 0 < 1 / G.max' hne := by positivity
        linarith

/-- **For UCB1 on nonempty sets of available arms fixed in advance, with independent rewards in $[0,
1]$ of common mean $\mu_i$ for each arm $i$, the expected regret against the best available arm
after $n$ rounds is at most $\sum_j \bigl(16 \log n / \delta_j + \tfrac32 (\max_i \mu_i -
\mu_j)\bigr)$, over the arms $j$ of mean below the largest, for any $\delta_j > 0$ at most every
positive gap $\mu_i - \mu_j$.** Consider $K$ arms whose rewards come from stacks: the $m$-th play of
arm $j$ (counted from $0$) yields $X_{j,m}$, where for every arm $j$ the rewards $X_{j,0}, X_{j,1},
\dots$ are independent random variables with values in $[0, 1]$ and common mean $\mu_j$. Let $S_t$
be the set of arms available after $t$ plays, fixed in advance. An arm sequence follows UCB1 on the
available arms when, after $t$ plays, it plays an arm of $S_t$: one not yet played if there is one,
and otherwise one maximizing $\hat\mu_i + \sqrt{2 \log t / N_i}$, where $N_i$ is the number of plays
of arm $i$ so far and $\hat\mu_i$ the mean of their rewards; the choice among several such arms is
free and may depend on the outcome. Assume moreover that $S_t$ is nonempty for every $t$, and let
$\delta_j$ be real numbers such that $0 < \delta_j \le \mu_i - \mu_j$ whenever $\mu_j < \mu_i$. Then
for every arm sequence $A_t$ that follows UCB1 on the available arms and every $n$, the expected
regret $\sum_{t < n} (\max_{i \in S_t} \mu_i - \mu_{A_t})$ is at most the sum, over the arms $j$
with $\mu_j < \max_i \mu_i$, of $16 \log n / \delta_j + \tfrac32 (\max_i \mu_i - \mu_j)$, with $\log
0 = 0$. Expectations of quantities that need not be measurable are lower expectations: the supremum
of the expectations of the measurable simple functions below them; for measurable quantities they
are the expectations.

Source: for stochastic bandits with arms that are sometimes unavailable, a regret bound of this kind
for the upper-confidence policy restricted to the available arms is known: R. Kleinberg, A.
Niculescu-Mizil and Y. Sharma, *Regret bounds for sleeping experts and bandits*, Machine Learning
80, 2010 (not read; unverified). Derived here: the bound with these constants, with its proof. -/
theorem lintegral_regret_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin K → ℕ → Ω → ℝ} (hmeas : ∀ j m, Measurable (X j m))
    (hind : ∀ j, iIndepFun (X j) P) (hrange : ∀ j m, ∀ᵐ ω ∂P, X j m ω ∈ Set.Icc (0 : ℝ) 1)
    {μ : Fin K → ℝ} (hmean : ∀ j m, ∫ ω, X j m ω ∂P = μ j) {S : ℕ → Finset (Fin K)}
    (hS : ∀ t, (S t).Nonempty) {A : Ω → ℕ → Fin K}
    (hA : ∀ ω, IsAvailableUCB1Run S (fun j m ↦ X j m ω) (A ω)) {δ : Fin K → ℝ}
    (hδ : ∀ i j, μ j < μ i → 0 < δ j ∧ δ j ≤ μ i - μ j) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range n, ((S t).sup' (hS t) μ - μ (A ω t))) ∂P ≤
      ENNReal.ofReal (∑ j ∈ univ.filter (fun j ↦ ∃ i, μ j < μ i),
        (16 * log n / δ j + 3 / 2 * ((⨆ i, μ i) - μ j))) := by
  set G : Fin K → Finset ℝ := gapSet μ with hGdef
  set w : Fin K → ℝ → ℝ := fun j g ↦ g - prevGap (G j) g with hw
  have hGpos : ∀ j, ∀ g ∈ G j, 0 < g := gapSet_pos μ
  have hw0 : ∀ j, ∀ g ∈ G j, 0 ≤ w j g := fun j g hg ↦
    (sub_pos.mpr (prevGap_lt (hGpos j g hg))).le
  -- The plays of `j` while an available arm has a mean at least `g` above it.
  set N : Fin K → ℝ → Ω → ℕ := fun j g ω ↦
    ((range n).filter fun t ↦ A ω t = j ∧ ∃ i ∈ S t, g ≤ μ i - μ j).card with hN
  -- Their bounds.
  set F : Fin K → ℝ → Ω → ℝ := fun j g ↦
    if hg : 0 < g then (exists_bound_card_gap hmeas hind hrange hmean hA j hg n).choose
    else 0 with hFdef
  have hFspec : ∀ j, ∀ g ∈ G j, Integrable (F j g) P ∧ (∀ ω, 0 ≤ F j g ω) ∧
      (∀ ω, (N j g ω : ℝ) ≤ F j g ω) ∧ ∫ ω, F j g ω ∂P ≤ 8 * log n / g ^ 2 + 3 / 2 := by
    intro j g hg
    have hg0 := hGpos j g hg
    simp only [hFdef, dite_eq_left hg0]
    exact (exists_bound_card_gap hmeas hind hrange hmean hA j hg0 n).choose_spec
  -- On every path, the regret is the sum of the weighted counts.
  have hpath : ∀ ω, ∑ t ∈ range n, ((S t).sup' (hS t) μ - μ (A ω t)) =
      ∑ j, ∑ g ∈ G j, w j g * N j g ω := by
    intro ω
    -- The gap of each round is a sum of weights.
    have hround : ∀ t, (S t).sup' (hS t) μ - μ (A ω t) =
        ∑ g ∈ G (A ω t), if ∃ i ∈ S t, g ≤ μ i - μ (A ω t) then w (A ω t) g else 0 := by
      intro t
      obtain ⟨i₀, hi₀, hsup⟩ := (S t).exists_mem_eq_sup' (hS t) μ
      have hAt : A ω t ∈ S t := ((hA ω) t).1
      have hle : μ (A ω t) ≤ μ i₀ := hsup ▸ (S t).le_sup' μ hAt
      have hmem : (S t).sup' (hS t) μ - μ (A ω t) ∈ insert 0 (G (A ω t)) := by
        rw [hsup]
        rcases hle.lt_or_eq with hlt | heq
        · exact mem_insert_of_mem (mem_image.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩)
        · rw [heq, sub_self]; exact mem_insert_self _ _
      have h := sum_sub_prevGap (hGpos (A ω t)) id _ hmem
      simp only [id, sub_zero] at h
      rw [← h, sum_filter]
      refine sum_congr rfl fun g _ ↦ ?_
      have hiff : g ≤ (S t).sup' (hS t) μ - μ (A ω t) ↔ ∃ i ∈ S t, g ≤ μ i - μ (A ω t) := by
        constructor
        · intro hg; exact ⟨i₀, hi₀, hsup ▸ hg⟩
        · rintro ⟨i, hi, hg⟩; linarith [(S t).le_sup' μ hi]
      simp only [hiff, hw]
    rw [sum_congr rfl fun t _ ↦ hround t, ← sum_fiberwise (range n) (A ω)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_congr rfl fun t ht ↦ by rw [(mem_filter.mp ht).2], sum_comm]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, mul_comm]
  -- The regret is at most a sum of integrable bounds.
  set B : Ω → ℝ := fun ω ↦ ∑ j, ∑ g ∈ G j, w j g * F j g ω with hB
  have hBint : Integrable B P := integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun g hg ↦ (hFspec j g hg).1.const_mul _
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω ↦ sum_nonneg fun j _ ↦ sum_nonneg fun g hg ↦
    mul_nonneg (hw0 j g hg) ((hFspec j g hg).2.1 ω)
  have hRB : ∀ ω, ∑ t ∈ range n, ((S t).sup' (hS t) μ - μ (A ω t)) ≤ B ω := fun ω ↦ by
    rw [hpath ω]
    exact sum_le_sum fun j _ ↦ sum_le_sum fun g hg ↦
      mul_le_mul_of_nonneg_left ((hFspec j g hg).2.2.1 ω) (hw0 j g hg)
  have hBle : ∫ ω, B ω ∂P ≤ ∑ j, ∑ g ∈ G j, w j g * (8 * log n / g ^ 2 + 3 / 2) := by
    rw [hB, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun g hg ↦
      (hFspec j g hg).1.const_mul _]
    refine sum_le_sum fun j _ ↦ ?_
    rw [integral_finsetSum _ fun g hg ↦ (hFspec j g hg).1.const_mul _]
    refine sum_le_sum fun g hg ↦ ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hFspec j g hg).2.2.2 (hw0 j g hg)
  -- The sum over the gaps of each arm.
  have hlogn : 0 ≤ log n := log_natCast_nonneg n
  have harm : ∑ j, ∑ g ∈ G j, w j g * (8 * log n / g ^ 2 + 3 / 2) ≤
      ∑ j ∈ univ.filter (fun j ↦ ∃ i, μ j < μ i),
        (16 * log n / δ j + 3 / 2 * ((⨆ i, μ i) - μ j)) := by
    rw [← sum_filter_of_ne (p := fun j ↦ ∃ i, μ j < μ i) fun j _ hj ↦ ?_]
    · refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨i, hi⟩ := (mem_filter.mp hj).2
      have hne : (G j).Nonempty := ⟨μ i - μ j, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩,
        rfl⟩⟩
      have hδ0 : 0 < δ j := (hδ i j hi).1
      have hδG : ∀ g ∈ G j, δ j ≤ g := fun g hg ↦ by
        obtain ⟨i', hi', rfl⟩ := mem_image.mp hg
        exact (hδ i' j (mem_filter.mp hi').2).2
      have hmax : (G j).max' hne ≤ (⨆ i, μ i) - μ j := by
        refine (max'_le_iff _ _).mpr fun g hg ↦ ?_
        obtain ⟨i', _, rfl⟩ := mem_image.mp hg
        have : μ i' ≤ ⨆ i, μ i := le_ciSup (Set.finite_range μ).bddAbove i'
        linarith
      have h1 := sum_weight_eq (hGpos j) hne
      have h2 := sum_weight_div_sq_le (hGpos j) hne hδ0 hδG
      have e : ∑ g ∈ G j, w j g * (8 * log n / g ^ 2 + 3 / 2) =
          8 * log n * ∑ g ∈ G j, (g - prevGap (G j) g) / g ^ 2 +
            3 / 2 * ∑ g ∈ G j, (g - prevGap (G j) g) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun g _ ↦ ?_
        simp only [hw]
        ring
      rw [e, h1]
      have : 8 * log n * ∑ g ∈ G j, (g - prevGap (G j) g) / g ^ 2 ≤ 8 * log n * (2 / δ j) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have e2 : 8 * log n * (2 / δ j) = 16 * log n / δ j := by ring
      linarith
    · by_contra hno
      apply hj
      have hE : G j = ∅ := by
        rw [hGdef, gapSet, image_eq_empty, filter_eq_empty_iff]
        exact fun i _ hi ↦ hno ⟨i, hi⟩
      rw [hE, sum_empty]
  calc ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range n, ((S t).sup' (hS t) μ - μ (A ω t))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂P := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hRB ω)
    _ = ENNReal.ofReal (∫ ω, B ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hBint (Filter.Eventually.of_forall hB0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hBle.trans harm)

end Cslib.MachineLearning.Bandit.ArmsNotAlwaysAvailable
