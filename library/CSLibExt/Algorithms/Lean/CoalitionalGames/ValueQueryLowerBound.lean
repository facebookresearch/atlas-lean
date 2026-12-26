/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueFormula
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact Shapley payoffs need every value query

In the **oracle** representation an algorithm learns the game only by asking for worths
`v(S)`. A deterministic adaptive algorithm is a `QueryTree`: at each node it either stops with an
answer or asks for the worth of one coalition and continues with a subtree chosen by an arbitrary
function of the real answer. This models every deterministic procedure that terminates on every
game, with unrestricted computation between queries; asking for `v(∅)`, which is always
`0`, is allowed and wasted.

## Main results

* `mem_queries_of_computes`: if a tree returns `φᵢ(v)` exactly on every normalized game `v` with
  arbitrary signed real worths, then on **every** game its run asks for every nonempty coalition.
  `mem_queries_zero_of_computes` is the zero-game case.
* `card_le_length_queries_of_computes`: such a run makes at least `2 ^ n - 1` queries.
* `exists_computes_length_queries`: the bound is attained: one tree asks for each nonempty
  coalition once and returns Shapley's subset formula, using exactly `2 ^ n - 1` queries on
  every game.

The reason: in `φᵢ` the worth of a nonempty coalition `S` has
coefficient `w(n, |S|) > 0` if `i ∈ S` and `-w(n, |S| + 1) < 0` otherwise
(`shapleyFormula_indicatorGame`), so changing an unasked worth changes the answer. The statement
is about exact computation; nothing is claimed about approximation or randomization.

## References and provenance

* Kamal Jain and Mohammad Mahdian, "Cost Sharing", Ch. 15 of *Algorithmic Game Theory* (2007),
  §15.6.1, p. 403 and footnote 4: informal remark that evaluating the Shapley formula is
  computationally hard in general.
* **Derived here:** the deterministic adaptive value-query model (`QueryTree`, `run`, `queries`),
  the every-nonempty-coalition requirement (`mem_queries_of_computes`), the `2 ^ n - 1` query
  lower bound (`card_le_length_queries_of_computes`), and its tightness via `tableReader`
  (`exists_computes_length_queries`).

## Model choice (`QueryTree` vs `Cslib.FreeM`)

`Cslib.FreeM` supplies `eval`, `countQueries`, and the pigeonhole lower bound
`FreeM.exists_countQueries_ge_clog` for queries with finite response alphabets. Here query answers
lie in `ℝ` (uncountable), and the perturbation argument (`mem_queries_of_computes`) relies on the
explicit trace of queried coalitions (`queries : List (Finset Player)`) and trace agreement
(`run_eq_and_queries_eq_of_agree`), which `FreeM.countQueries` does not retain. `QueryTree` keeps
the query-trace interface direct without wrapping `List` in an additive monoid.
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset
open MathlibExt.GameTheory.ShapleyValue

/-- **Deterministic adaptive value-query algorithm.** `done a` stops with the answer `a`;
`query S k` asks for the worth of `S` and continues with `k x` on the answer `x`. -/
inductive QueryTree (Player : Type*) (α : Type*) where
  | done : α → QueryTree Player α
  | query : Finset Player → (ℝ → QueryTree Player α) → QueryTree Player α

namespace QueryTree

variable {Player : Type*} {α : Type*}

/-- **The answer of a query tree on a game.** Each query `S` is answered with `v(S)`. -/
def run : QueryTree Player α → CoopGame Player → α
  | done a, _ => a
  | query S k, v => run (k (v.charFun ↑S)) v

/-- **The coalitions a query tree asks for on a game**, in order, with repetitions. -/
def queries : QueryTree Player α → CoopGame Player → List (Finset Player)
  | done _, _ => []
  | query S k, v => S :: queries (k (v.charFun ↑S)) v

/-- **Agreement on asked coalitions forces equal answers and equal query traces.** If two
normalized games `v` and `v'` agree on every coalition `S ∈ t.queries v` asked by `t` on `v`,
then `t.run v = t.run v'` and `t.queries v = t.queries v'`. -/
theorem run_eq_and_queries_eq_of_agree (t : QueryTree Player α) (v v' : CoopGame Player)
    (h : ∀ S ∈ t.queries v, v.charFun ↑S = v'.charFun ↑S) :
    t.run v = t.run v' ∧ t.queries v = t.queries v' := by
  induction t with
  | done a => exact ⟨rfl, rfl⟩
  | query S k ih =>
    have hS : v.charFun ↑S = v'.charFun ↑S := h S (List.mem_cons_self ..)
    have := ih (v.charFun ↑S) fun T hT => h T (List.mem_cons_of_mem _ hT)
    simp only [run, queries, ← hS]
    exact ⟨this.1, by rw [this.2]⟩

/-- **Ask a list of coalitions, then answer from the replies.** The continuation sees the
table `T ↦ v(T)` on the listed coalitions and `0` elsewhere. -/
def askAll [DecidableEq Player] :
    List (Finset Player) → ((Finset Player → ℝ) → α) → QueryTree Player α
  | [], k => done (k fun _ => 0)
  | S :: rest, k => query S fun x => askAll rest fun f =>
      k fun T => if T = S then x else f T

theorem run_askAll [DecidableEq Player] (L : List (Finset Player)) (k : (Finset Player → ℝ) → α)
    (v : CoopGame Player) :
    (askAll L k).run v = k fun T => if T ∈ L then v.charFun ↑T else 0 := by
  induction L generalizing k with
  | nil => simp [askAll, run]
  | cons S rest ih =>
    simp only [askAll, run, ih]
    congr 1
    funext T
    by_cases hT : T = S
    · simp [hT]
    · simp [hT]

theorem queries_askAll [DecidableEq Player] (L : List (Finset Player)) (k : (Finset Player → ℝ) → α)
    (v : CoopGame Player) : (askAll L k).queries v = L := by
  induction L generalizing k with
  | nil => rfl
  | cons S rest ih => simp [askAll, queries, ih]

end QueryTree

open QueryTree

variable {Player : Type*} [DecidableEq Player] [Fintype Player]

/-- **The game worth `1` on one nonempty coalition and `0` elsewhere.** -/
noncomputable def indicatorGame (S : Finset Player) (hS : S.Nonempty) : CoopGame Player where
  charFun X := by
    classical
    exact if X = ↑S then 1 else 0
  empty := by
    have : (∅ : Set Player) ≠ ↑S := by
      intro h
      obtain ⟨j, hj⟩ := hS
      have : j ∈ (↑S : Set Player) := hj
      rw [← h] at this
      exact this
    simp [this]

omit [Fintype Player] in
theorem indicatorGame_charFun_coe (S : Finset Player) (hS : S.Nonempty) (T : Finset Player) :
    (indicatorGame S hS).charFun ↑T = if T = S then 1 else 0 := by
  simp [indicatorGame]

private theorem shapleyWeight_pos {n s : ℕ} : 0 < shapleyWeight n s := by
  unfold shapleyWeight
  positivity

/-- **The coefficient of one worth in a Shapley payoff.** In the game worth `1` on the nonempty
coalition `S` and `0` elsewhere, player `i` gets `w(n, |S|)` if `i ∈ S` and `-w(n, |S| + 1)`
otherwise. -/
theorem shapleyFormula_indicatorGame (S : Finset Player) (hS : S.Nonempty) (i : Player) :
    shapleyFormula (indicatorGame S hS) i =
      if i ∈ S then shapleyWeight (Fintype.card Player) S.card
      else -shapleyWeight (Fintype.card Player) (S.card + 1) := by
  rw [shapleyFormula_apply]
  simp only [indicatorGame_charFun_coe]
  by_cases hi : i ∈ S
  · have h0 : ∀ T ∈ univ.filter (fun T : Finset Player => i ∈ T), T.erase i ≠ S := by
      intro T _ h
      exact notMem_erase i T (h ▸ hi)
    rw [sum_congr rfl fun T hT => by rw [ite_eq_right (h0 T hT)]]
    simp [hi]
  · have h0 : ∀ T ∈ univ.filter (fun T : Finset Player => i ∈ T), T ≠ S := by
      intro T hT h
      exact hi (h ▸ (mem_filter.1 hT).2)
    have h1 : ∀ T ∈ univ.filter (fun T : Finset Player => i ∈ T),
        (T.erase i = S ↔ T = insert i S) := by
      intro T hT
      have hiT := (mem_filter.1 hT).2
      constructor
      · rintro rfl
        exact (insert_erase hiT).symm
      · rintro rfl
        exact erase_insert hi
    rw [sum_congr rfl fun T hT =>
      show _ = -(if T = insert i S then shapleyWeight (Fintype.card Player) T.card else 0) by
        rw [ite_eq_right (h0 T hT)]
        by_cases h : T = insert i S
        · rw [ite_eq_left ((h1 T hT).2 h), ite_eq_left h]
          ring
        · rw [ite_eq_right (mt (h1 T hT).1 h), ite_eq_right h]
          ring]
    rw [sum_neg_distrib, sum_ite_eq']
    simp [hi, card_insert_of_notMem hi]

/-- **Every correct deterministic algorithm asks for every nonempty coalition, on every game.**
If the query tree `t` returns the Shapley payoff `φᵢ(v)` of player `i` exactly on every game
`v`, then for every game `v` and every nonempty coalition `S`, the run of `t` on `v` asks for
`v(S)`. -/
theorem mem_queries_of_computes (i : Player) (t : QueryTree Player ℝ)
    (ht : ∀ v : CoopGame Player, t.run v = shapleyFormula v i) (v : CoopGame Player)
    (S : Finset Player) (hS : S.Nonempty) : S ∈ t.queries v := by
  by_contra hq
  have hagree : ∀ T ∈ t.queries v,
      v.charFun ↑T = (v + indicatorGame S hS).charFun ↑T := by
    intro T hT
    change v.charFun ↑T = v.charFun ↑T + (indicatorGame S hS).charFun ↑T
    rw [indicatorGame_charFun_coe, ite_eq_right fun (h : T = S) => hq (h ▸ hT), add_zero]
  have hrun := (run_eq_and_queries_eq_of_agree t v _ hagree).1
  rw [ht, ht, map_add, Pi.add_apply, left_eq_add, shapleyFormula_indicatorGame] at hrun
  split_ifs at hrun
  · exact (shapleyWeight_pos).ne' hrun
  · exact (shapleyWeight_pos).ne' (neg_eq_zero.1 hrun)

/-- **Every nonempty coalition is asked on the zero game.** If a query tree `t` returns
`shapleyFormula v i` on every normalized game `v : CoopGame Player`, then on the zero game `0`
its run asks for every nonempty coalition `S`. -/
theorem mem_queries_zero_of_computes (i : Player) (t : QueryTree Player ℝ)
    (ht : ∀ v : CoopGame Player, t.run v = shapleyFormula v i)
    (S : Finset Player) (hS : S.Nonempty) : S ∈ t.queries 0 :=
  mem_queries_of_computes i t ht 0 S hS

omit [DecidableEq Player] in
theorem card_nonempty_coalitions :
    (univ.filter fun S : Finset Player => S.Nonempty).card = 2 ^ Fintype.card Player - 1 := by
  classical
  have : univ.filter (fun S : Finset Player => S.Nonempty) = univ.erase ∅ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_erase, ne_empty_iff_nonempty, and_true]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset]

/-- **Lower bound `2 ^ n - 1`.** A query tree that computes `φᵢ` exactly on every game asks for
at least `2 ^ n - 1` distinct coalitions on every game, `n` the number of players. -/
theorem card_le_card_toFinset_queries_of_computes (i : Player) (t : QueryTree Player ℝ)
    (ht : ∀ v : CoopGame Player, t.run v = shapleyFormula v i) (v : CoopGame Player) :
    2 ^ Fintype.card Player - 1 ≤ (t.queries v).toFinset.card := by
  rw [← card_nonempty_coalitions]
  refine card_le_card fun S hS => ?_
  exact List.mem_toFinset.2 (mem_queries_of_computes i t ht v S (mem_filter.1 hS).2)

/-- **Lower bound on the number of queries, counted with repetition.** If a query tree `t`
returns `shapleyFormula v i` exactly on every normalized game `v : CoopGame Player`, then on every
game `v` its run makes at least `2 ^ Fintype.card Player - 1` queries, counted with repetition. -/
theorem card_le_length_queries_of_computes (i : Player) (t : QueryTree Player ℝ)
    (ht : ∀ v : CoopGame Player, t.run v = shapleyFormula v i) (v : CoopGame Player) :
    2 ^ Fintype.card Player - 1 ≤ (t.queries v).length :=
  (card_le_card_toFinset_queries_of_computes i t ht v).trans (List.toFinset_card_le _)

/-- **The table reader.** Ask for every nonempty coalition once, then evaluate Shapley's subset
formula on the replies. -/
noncomputable def tableReader (i : Player) : QueryTree Player ℝ :=
  askAll (univ.filter fun S : Finset Player => S.Nonempty).toList fun f =>
    ∑ S ∈ univ.filter (fun S : Finset Player => i ∈ S),
      shapleyWeight (Fintype.card Player) S.card * (f S - f (S.erase i))

theorem run_tableReader (i : Player) (v : CoopGame Player) :
    (tableReader i).run v = shapleyFormula v i := by
  rw [tableReader, run_askAll, shapleyFormula_apply]
  have hf : ∀ T : Finset Player,
      (if T ∈ (univ.filter fun S : Finset Player => S.Nonempty).toList then v.charFun ↑T
        else 0) = v.charFun ↑T := by
    intro T
    by_cases hT : T.Nonempty
    · simp [hT]
    · rw [not_nonempty_iff_eq_empty] at hT
      subst hT
      simp [v.empty]
  refine sum_congr rfl fun S _ => ?_
  dsimp only
  rw [hf, hf]

theorem length_queries_tableReader (i : Player) (v : CoopGame Player) :
    ((tableReader i).queries v).length = 2 ^ Fintype.card Player - 1 := by
  rw [tableReader, queries_askAll, length_toList, card_nonempty_coalitions]

/-- **Attainment of the `2 ^ n - 1` query bound.** For every player `i : Player`, there exists a
query tree `t : QueryTree Player ℝ` such that `t.run v = shapleyFormula v i` and
`(t.queries v).length = 2 ^ Fintype.card Player - 1` on every normalized game `v`. -/
theorem exists_computes_length_queries (i : Player) :
    ∃ t : QueryTree Player ℝ, (∀ v, t.run v = shapleyFormula v i) ∧
      ∀ v, (t.queries v).length = 2 ^ Fintype.card Player - 1 :=
  ⟨tableReader i, run_tableReader i, length_queries_tableReader i⟩

end Cslib.Algorithms.Lean.CoalitionalGames
