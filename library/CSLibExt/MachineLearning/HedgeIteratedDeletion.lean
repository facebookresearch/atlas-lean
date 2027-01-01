/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeGameDynamics
public import MathlibExt.GameTheory.IteratedStrictDeletion
public import MathlibExt.GameTheory.NormalForm
import MathlibExt.GameTheory.EmpiricalDeviationsMixed
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# Hedge dynamics play strategies removed by iterated strict dominance with vanishing probability

Finitely many players $i$ have the actions $0, \dots, n_i - 1$ with $n_i \ge 1$ and costs
$c_i(s) \in [-M, M]$ at every profile $s$, and each player runs Hedge (`gameDynamics`) with a rate
$\eta_i > 0$ from weight $1$ on every action: in round $t$ player $i$ plays each action with
probability its weight divided by the sum of the weights, and then multiplies the weight of each
action by $e^{-\eta_i x}$, where $x$ is the expected cost of the action against the other players'
current mixed strategies. Iterated deletion of strictly dominated strategies (`strictDeletionRound`)
is taken in the game `StrategicGame.ofCost` of the costs, whose payoffs are minus the costs: round
$0$ keeps every action, and round $k + 1$ keeps the actions of round $k$ that are not strictly
dominated by a mixed strategy of the actions still present, against the opponents' actions still
present. Every action that some round removes is played with probability at most $C e^{-rt}$ in
round $t$, with $C$ and $r > 0$ that depend on the game, the rates and the action; when a round
leaves a player a single action, the probability of that action tends to $1$.

* `exists_weight_le_exp`: every removed action has probability at most $C e^{-rt}$.
* `tendsto_weight_one`: a single action left by some round has probability tending to $1$.

**Reading.** In the game with three rows and three columns of the tests, the third column is beaten
by the even mixture of the first two columns but by neither of them alone. Round $1$ removes it and
the third row, round $2$ the second row and round $3$ the second column, and for all positive rates
the probabilities of the first row and of the first column tend to $1$.
-/

@[expose] public section

namespace Cslib.MachineLearning.HedgeIteratedDeletion

open Convexity Finset Filter Topology MathlibExt.GameTheory Cslib.MachineLearning.Hedge
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost productDist isDistribution_productDist)
open MathlibExt.GameTheory.EmpiricalJointLaw (marginal marginal_productDist)
open MathlibExt.GameTheory.EmpiricalDeviations (sum_productDist_mul_update)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {M : ℝ}

/-! ### Weights and probabilities -/

-- The weight of an action is the exponential of minus the rate times its total expected cost.
private theorem weight_eq_exp (hn : ∀ i, 0 < n i) (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M)
    (η : ι → Set.Ioi (0 : ℝ)) (t : ℕ) (i : ι) (a : Fin (n i)) :
    (gameDynamics hn c η t i).1.val a = Real.exp (-(η i).val * ∑ u ∈ range t,
      pureCost (fun j s => (c j s).val) (fun j => (gameDynamics hn c η u j).2.weights) i a) := by
  induction t with
  | zero => simp [gameDynamics_weight_zero]
  | succ t ih =>
    rw [gameDynamics_weight_succ, ih, ← Real.exp_add, sum_range_succ]
    ring_nf

-- A weight of a mixed strategy is at most `1`.
private theorem weights_le_one {α : Type*} [Finite α] (q : StdSimplex ℝ α) (b : α) :
    q.weights b ≤ 1 := by
  have := Fintype.ofFinite α
  rw [← q.total_of_fintype]
  exact single_le_sum (f := fun b => q.weights b) (fun b _ => q.weights_nonneg b) (mem_univ b)

-- Normalized exponential weights are at most the exponential of the gap to any average.
private theorem exp_div_sum_le {α : Type*} [Fintype α] (x : α → ℝ) (q : StdSimplex ℝ α) (a : α) :
    Real.exp (x a) / ∑ b, Real.exp (x b) ≤ Real.exp (x a - ∑ b, q.weights b * x b) := by
  have hW : Real.exp (∑ b, q.weights b * x b) ≤ ∑ b, Real.exp (x b) :=
    calc Real.exp (∑ b, q.weights b * x b) = ∏ b, Real.exp (x b) ^ q.weights b := by
          rw [Real.exp_sum]
          exact prod_congr rfl fun b _ => by rw [← Real.exp_mul, mul_comm]
      _ ≤ ∑ b, q.weights b * Real.exp (x b) :=
          Real.geom_mean_le_arith_mean_weighted univ _ _ (fun b _ => q.weights_nonneg b)
            q.total_of_fintype fun b _ => (Real.exp_pos _).le
      _ ≤ ∑ b, Real.exp (x b) := sum_le_sum fun b _ =>
          mul_le_of_le_one_left (Real.exp_pos _).le (weights_le_one q b)
  rw [Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hW

-- Hedge puts on `a` at most the exponential of minus the rate times the gap between the total
-- expected cost of `a` and its `q`-average.
private theorem prob_le_exp (hn : ∀ i, 0 < n i) (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M)
    (η : ι → Set.Ioi (0 : ℝ)) (t : ℕ) (i : ι) (a : Fin (n i)) (q : StdSimplex ℝ (Fin (n i))) :
    (gameDynamics hn c η t i).2.weights a ≤ Real.exp (-(η i).val *
      ((∑ u ∈ range t, pureCost (fun j s => (c j s).val)
          (fun j => (gameDynamics hn c η u j).2.weights) i a) -
        ∑ b, q.weights b * ∑ u ∈ range t, pureCost (fun j s => (c j s).val)
          (fun j => (gameDynamics hn c η u j).2.weights) i b)) := by
  set L : Fin (n i) → ℝ := fun b => ∑ u ∈ range t, pureCost (fun j s => (c j s).val)
    (fun j => (gameDynamics hn c η u j).2.weights) i b with hL
  rw [gameDynamics_probability]
  simp only [weight_eq_exp]
  have h := exp_div_sum_le (fun b => -(η i).val * L b) q a
  have e2 : ∑ b, q.weights b * (-(η i).val * L b) = -(η i).val * ∑ b, q.weights b * L b := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have e : -(η i).val * L a - ∑ b, q.weights b * (-(η i).val * L b) =
      -(η i).val * (L a - ∑ b, q.weights b * L b) := by
    rw [e2, mul_sub]
  rw [e] at h
  exact h

/-! ### One round of the dynamics against a dominated action -/

-- A positive function on the points of a finite set that satisfy a property is bounded below there
-- by a positive constant.
private theorem exists_pos_forall_le {α : Type*} [Finite α] (P : α → Prop) (f : α → ℝ)
    (h : ∀ x, P x → 0 < f x) : ∃ δ > 0, ∀ x, P x → δ ≤ f x := by
  classical
  have := Fintype.ofFinite α
  by_cases hne : (univ.filter P).Nonempty
  · obtain ⟨x, hx, hmin⟩ := exists_min_image _ f hne
    exact ⟨f x, h x (mem_filter.1 hx).2, fun y hy => hmin y (mem_filter.2 ⟨mem_univ y, hy⟩)⟩
  · exact ⟨1, one_pos, fun y hy => absurd ⟨y, mem_filter.2 ⟨mem_univ y, hy⟩⟩ hne⟩

-- Against mixed strategies `σ`, the expected cost of `a` exceeds the `q`-average of the expected
-- costs by at least `δ` minus `δ + 2M` times the probability that the opponents play outside `R`.
private theorem le_pureCost_sub {S : ι → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    (cost : ι → (∀ j, S j) → ℝ) (hc : ∀ j s, |cost j s| ≤ M) (σ : ∀ j, S j → ℝ)
    (hσ0 : ∀ j b, 0 ≤ σ j b) (hσ1 : ∀ j, ∑ b, σ j b = 1) (R : ∀ j, Set (S j)) (i : ι) (a : S i)
    (q : StdSimplex ℝ (S i)) (hM : 0 ≤ M) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ s : ∀ j, S j, (∀ j ∈ univ.erase i, s j ∈ R j) →
      δ ≤ cost i (Function.update s i a) - ∑ b, q.weights b * cost i (Function.update s i b)) :
    δ - (δ + 2 * M) * ∑ j ∈ univ.erase i, ∑ b, (R j)ᶜ.indicator (σ j) b ≤
      pureCost cost σ i a - ∑ b, q.weights b * pureCost cost σ i b := by
  classical
  have hdist := isDistribution_productDist hσ0 hσ1
  have hgap : pureCost cost σ i a - ∑ b, q.weights b * pureCost cost σ i b =
      ∑ s, productDist σ s * (cost i (Function.update s i a) -
        ∑ b, q.weights b * cost i (Function.update s i b)) := by
    rw [← sum_productDist_mul_update cost σ i (hσ1 i) a]
    simp only [← sum_productDist_mul_update cost σ i (hσ1 i)]
    have h1 : ∑ b, q.weights b * ∑ s, productDist σ s * cost i (Function.update s i b) =
        ∑ s, productDist σ s * ∑ b, q.weights b * cost i (Function.update s i b) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by ring
    rw [h1, ← sum_sub_distrib]
    simp only [mul_sub]
  have hpt : ∀ s : ∀ j, S j, δ - (δ + 2 * M) *
      ∑ j ∈ univ.erase i, (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j) ≤
        cost i (Function.update s i a) - ∑ b, q.weights b * cost i (Function.update s i b) := by
    intro s
    by_cases hs : ∀ j ∈ univ.erase i, s j ∈ R j
    · have h0 : ∑ j ∈ univ.erase i, (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j) = 0 :=
        sum_eq_zero fun j hj => Set.indicator_of_notMem (by simpa using hs j hj) _
      rw [h0, mul_zero, sub_zero]
      exact hδ s hs
    · push Not at hs
      obtain ⟨j, hj, hsj⟩ := hs
      have h1 : 1 ≤ ∑ j ∈ univ.erase i, (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j) :=
        calc (1 : ℝ) = (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j) := by
              rw [Set.indicator_of_mem (show s j ∈ (R j)ᶜ from hsj)]
          _ ≤ _ := single_le_sum (f := fun l => (R l)ᶜ.indicator (fun _ => (1 : ℝ)) (s l))
              (fun l _ => by unfold Set.indicator; split_ifs <;> norm_num) hj
      have h2 : -M ≤ cost i (Function.update s i a) := (abs_le.1 (hc _ _)).1
      have h3 : ∑ b, q.weights b * cost i (Function.update s i b) ≤ M :=
        calc ∑ b, q.weights b * cost i (Function.update s i b) ≤ ∑ b, q.weights b * M :=
              sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (abs_le.1 (hc _ _)).2
                (q.weights_nonneg b)
          _ = M := by rw [← sum_mul, q.total_of_fintype, one_mul]
      have h4 : (δ + 2 * M) * 1 ≤ (δ + 2 * M) *
          ∑ j ∈ univ.erase i, (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
  have hmarg : ∀ j, ∑ s, productDist σ s * (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j) =
      ∑ b, (R j)ᶜ.indicator (σ j) b := by
    intro j
    rw [← sum_fiberwise univ (fun s => s j)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], ← sum_mul]
    have hm := marginal_productDist σ j (fun l _ => hσ1 l) b
    simp only [marginal] at hm
    rw [hm]
    by_cases hb : b ∈ R j
    · simp [Set.indicator_of_notMem, hb]
    · simp [Set.indicator_of_mem, hb]
  have hsum : ∑ s, productDist σ s * (δ - (δ + 2 * M) *
      ∑ j ∈ univ.erase i, (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j)) =
        δ - (δ + 2 * M) * ∑ j ∈ univ.erase i, ∑ b, (R j)ᶜ.indicator (σ j) b := by
    have e : ∀ s, productDist σ s * (δ - (δ + 2 * M) *
        ∑ j ∈ univ.erase i, (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j)) =
          δ * productDist σ s - (δ + 2 * M) *
            ∑ j ∈ univ.erase i, productDist σ s * (R j)ᶜ.indicator (fun _ => (1 : ℝ)) (s j) :=
      fun s => by rw [← mul_sum]; ring
    rw [sum_congr rfl fun s _ => e s, sum_sub_distrib, ← mul_sum, hdist.2, mul_one, ← mul_sum,
      sum_comm, sum_congr rfl fun j _ => hmarg j]
  rw [← hsum, hgap]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (hdist.1 s)

/-! ### Iterated deletion -/

-- Every action deleted by round `k` has probability at most `C e^{-rt}`.
private theorem exists_le_exp_aux (hn : ∀ i, 0 < n i)
    (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M) (η : ι → Set.Ioi (0 : ℝ)) (k : ℕ) :
    ∀ (i : ι) (a : Fin (n i)), a ∉ (StrategicGame.ofCost (fun j s => (c j s : ℝ))
      fun j => ⟨⟨0, hn j⟩⟩).strictDeletionRound k i →
      ∃ C r : ℝ, 0 < r ∧
        ∀ t : ℕ, (gameDynamics hn c η t i).2.weights a ≤ C * Real.exp (-r * t) := by
  classical
  induction k with
  | zero => intro i a ha; exact absurd (by simp) ha
  | succ k ih =>
    intro i a ha
    rw [StrategicGame.mem_strictDeletionRound_succ, not_and_or, not_not] at ha
    rcases ha with ha | ⟨q, -, hdom⟩
    · exact ih i a ha
    set R := (StrategicGame.ofCost (fun j s => (c j s : ℝ))
      fun j => ⟨⟨0, hn j⟩⟩).strictDeletionRound k with hR
    have hM : 0 ≤ M := by
      have := (c i fun j => ⟨0, hn j⟩).2
      linarith [this.1, this.2]
    have hη : 0 < (η i).val := (η i).2
    obtain ⟨δ, hδ0, hδ⟩ := exists_pos_forall_le
      (fun s : ∀ j, Fin (n j) => ∀ j ∈ univ.erase i, s j ∈ R j)
      (fun s => (c i (Function.update s i a) : ℝ) -
        ∑ b, q.weights b * (c i (Function.update s i b) : ℝ)) (fun s hs => by
        have h := hdom s hs
        simp only [StrategicGame.ofCost, neg_neg] at h
        linarith)
    have hB : ∀ (j : ι) (b : Fin (n j)), ∃ B : ℝ, b ∉ R j →
        ∀ t, ∑ u ∈ range t, (gameDynamics hn c η u j).2.weights b ≤ B := by
      intro j b
      by_cases hb : b ∈ R j
      · exact ⟨0, fun h => absurd hb h⟩
      obtain ⟨C, r, hr, hle⟩ := ih j b hb
      have hC : 0 ≤ C := by
        have h0 := hle 0
        simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
        linarith [(gameDynamics hn c η 0 j).2.weights_nonneg b]
      have hx0 : 0 ≤ Real.exp (-r) := (Real.exp_pos _).le
      have hx1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      refine ⟨C / (1 - Real.exp (-r)), fun _ t => ?_⟩
      calc ∑ u ∈ range t, (gameDynamics hn c η u j).2.weights b
          ≤ ∑ u ∈ range t, C * Real.exp (-r) ^ u := sum_le_sum fun u _ => by
            rw [← Real.exp_nat_mul, mul_comm (u : ℝ)]
            exact hle u
        _ = C * ∑ u ∈ Ico 0 t, Real.exp (-r) ^ u := by rw [mul_sum, range_eq_Ico]
        _ ≤ C * (Real.exp (-r) ^ 0 / (1 - Real.exp (-r))) :=
            mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hx0 hx1) hC
        _ = C / (1 - Real.exp (-r)) := by rw [pow_zero]; ring
    choose B hB using hB
    set E := ∑ j ∈ univ.erase i, ∑ b, (R j)ᶜ.indicator (B j) b with hE
    have hEt : ∀ t, ∑ u ∈ range t, ∑ j ∈ univ.erase i,
        ∑ b, (R j)ᶜ.indicator (⇑(gameDynamics hn c η u j).2.weights) b ≤ E := by
      intro t
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      by_cases hb : b ∈ R j
      · simp [Set.indicator_of_notMem, hb]
      · simp only [Set.indicator_of_mem (show b ∈ (R j)ᶜ from hb)]
        exact hB j b hb t
    have hround : ∀ u, δ - (δ + 2 * M) * ∑ j ∈ univ.erase i,
        ∑ b, (R j)ᶜ.indicator (⇑(gameDynamics hn c η u j).2.weights) b ≤
          pureCost (fun j s => (c j s).val) (fun j => (gameDynamics hn c η u j).2.weights) i a -
            ∑ b, q.weights b * pureCost (fun j s => (c j s).val)
              (fun j => (gameDynamics hn c η u j).2.weights) i b := fun u =>
      le_pureCost_sub (fun j s => (c j s).val) (fun j s => abs_le.2 (c j s).2)
        (fun j => (gameDynamics hn c η u j).2.weights)
        (fun j b => (gameDynamics hn c η u j).2.weights_nonneg b)
        (fun j => (gameDynamics hn c η u j).2.total_of_fintype) R i a q hM hδ0 hδ
    have hD : ∀ t : ℕ, δ * t - (δ + 2 * M) * E ≤
        (∑ u ∈ range t, pureCost (fun j s => (c j s).val)
          (fun j => (gameDynamics hn c η u j).2.weights) i a) -
        ∑ b, q.weights b * ∑ u ∈ range t, pureCost (fun j s => (c j s).val)
          (fun j => (gameDynamics hn c η u j).2.weights) i b := by
      intro t
      have h1 : (∑ u ∈ range t, pureCost (fun j s => (c j s).val)
          (fun j => (gameDynamics hn c η u j).2.weights) i a) -
          ∑ b, q.weights b * ∑ u ∈ range t, pureCost (fun j s => (c j s).val)
            (fun j => (gameDynamics hn c η u j).2.weights) i b =
          ∑ u ∈ range t, (pureCost (fun j s => (c j s).val)
            (fun j => (gameDynamics hn c η u j).2.weights) i a -
            ∑ b, q.weights b * pureCost (fun j s => (c j s).val)
              (fun j => (gameDynamics hn c η u j).2.weights) i b) := by
        rw [sum_sub_distrib]
        congr 1
        simp only [mul_sum]
        rw [sum_comm]
      rw [h1]
      have h2 := hEt t
      have h3 : δ * t - (δ + 2 * M) * E ≤ δ * t - (δ + 2 * M) * ∑ u ∈ range t,
          ∑ j ∈ univ.erase i, ∑ b, (R j)ᶜ.indicator (⇑(gameDynamics hn c η u j).2.weights) b := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ + 2 * M by linarith)
        linarith
      refine h3.trans (le_of_eq_of_le ?_ (sum_le_sum fun u _ => hround u))
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      ring
    refine ⟨Real.exp ((η i).val * ((δ + 2 * M) * E)), (η i).val * δ, mul_pos hη hδ0, fun t => ?_⟩
    refine (prob_le_exp hn c η t i a q).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hD t) hη.le
    nlinarith

/-- **For finitely many players, costs in $[-M, M]$, positive rates and equal starting weights,
every action that iterated deletion of strictly dominated strategies removes is played with
probability at most $C e^{-rt}$ in round $t$ of Hedge, with $C$ and $r > 0$ that depend on the game,
the rates and the action.** Let finitely many players $i$ have the actions $0, \dots, n_i - 1$ with
$n_i \ge 1$ and costs $c_i(s) \in [-M, M]$ at every profile $s$, and let each player run Hedge with
the rate $\eta_i > 0$ from weight $1$ on every action: in round $t$ player $i$ plays each action
with probability its weight divided by the sum of the weights, and then multiplies the weight of
each action by $e^{-\eta_i x}$, where $x$ is the expected cost of the action against the other
players' current mixed strategies. Round $0$ of deletion keeps every action, and round $k + 1$ keeps
the actions of round $k$ that are not strictly dominated by a mixed strategy of the actions still
present, against the opponents' actions still present, in the game whose payoffs are minus the
costs. If round $k$ does not contain the action $a$ of player $i$, then for some $C$ and $r > 0$ the
probability of $a$ in round $t$ is at most $C e^{-rt}$ for every $t$. The proof uses the starting
value $1$; any equal positive start gives the same probabilities.

Source: in substance, L. Samuelson and J. Zhang, *Evolutionary stability in asymmetric games*,
Journal of Economic Theory 57 (1992), for the replicator dynamics. Derived here: this discrete form
for Hedge, with its exponential rate. -/
theorem exists_weight_le_exp (hn : ∀ i, 0 < n i) (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M)
    (η : ι → Set.Ioi (0 : ℝ)) {k : ℕ} {i : ι} {a : Fin (n i)}
    (ha : a ∉ (StrategicGame.ofCost (fun j s => (c j s : ℝ))
      fun j => ⟨⟨0, hn j⟩⟩).strictDeletionRound k i) :
    ∃ C r : ℝ, 0 < r ∧ ∀ t : ℕ, (gameDynamics hn c η t i).2.weights a ≤ C * Real.exp (-r * t) :=
  exists_le_exp_aux hn c η k i a ha

/-- **For finitely many players, costs in $[-M, M]$, positive rates and equal starting weights, when
a round of iterated deletion of strictly dominated strategies leaves a player a single action, the
probability with which Hedge plays it tends to $1$.** Let the players, their costs, their rates and
the rounds of deletion be as in the previous theorem: Hedge from weight $1$ on every action, and
deletion of the actions strictly dominated by a mixed strategy of the actions still present, against
the opponents' actions still present, in the game whose payoffs are minus the costs. If round $k$
leaves player $i$ the single action $a$, then the probability of $a$ in round $t$ tends to $1$ as
$t \to \infty$.

Source: derived here. -/
theorem tendsto_weight_one (hn : ∀ i, 0 < n i) (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M)
    (η : ι → Set.Ioi (0 : ℝ)) {k : ℕ} {i : ι} {a : Fin (n i)}
    (ha : (StrategicGame.ofCost (fun j s => (c j s : ℝ)) fun j => ⟨⟨0, hn j⟩⟩).strictDeletionRound
      k i = {a}) :
    Tendsto (fun t => (gameDynamics hn c η t i).2.weights a) atTop (𝓝 1) := by
  have hzero : ∀ b ∈ univ.erase a,
      Tendsto (fun t => (gameDynamics hn c η t i).2.weights b) atTop (𝓝 0) := by
    intro b hb
    have hba : b ∉ (StrategicGame.ofCost (fun j s => (c j s : ℝ))
        fun j => ⟨⟨0, hn j⟩⟩).strictDeletionRound k i := by
      rw [ha, Set.mem_singleton_iff]
      exact ne_of_mem_erase hb
    obtain ⟨C, r, hr, hle⟩ := exists_weight_le_exp hn c η hba
    have hexp : Tendsto (fun t : ℕ => C * Real.exp (-r * t)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hr)).const_mul C
      simp only [mul_zero] at h
      refine h.congr fun t => ?_
      simp only [Function.comp, neg_mul]
    exact squeeze_zero (fun t => (gameDynamics hn c η t i).2.weights_nonneg b) hle hexp
  have hsum : ∀ t, (gameDynamics hn c η t i).2.weights a =
      1 - ∑ b ∈ univ.erase a, (gameDynamics hn c η t i).2.weights b := by
    intro t
    have h := (gameDynamics hn c η t i).2.total_of_fintype
    rw [← add_sum_erase univ _ (mem_univ a)] at h
    linarith
  simp only [hsum]
  simpa using (tendsto_finsetSum (univ.erase a) hzero).const_sub (1 : ℝ)

end Cslib.MachineLearning.HedgeIteratedDeletion
