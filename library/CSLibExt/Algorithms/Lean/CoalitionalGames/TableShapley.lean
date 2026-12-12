/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import CSLibExt.Algorithms.Lean.CoalitionalGames.Coalitions
public import MathlibExt.GameTheory.ShapleyValueFormula
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Shapley payoffs from a table of worths

The **table** representation of a game on the players `0, …, n - 1` is the function
`t : Finset (Fin n) → K` giving every coalition's worth, `2 ^ n` numbers including the entry
`t ∅`, which the formula reads at `S = {i}` (for a game it is `v(∅) = 0`, so the `2 ^ n - 1`
nonempty entries carry the information). `shapleyTable t` computes the list of all `n` Shapley
payoffs by Shapley's subset formula, walking the coalitions once per player.

## Cost model

`shapleyTable` runs in `TimeM ℕ`; its counted events, all unit cost, are exactly:

* one multiplication for each factorial `1!, …, n!` built from the previous one (`n` events);
* one multiplication and one division for each Shapley weight
  `w(n, s) = (s - 1)! (n - s)! / n!`, `s = 0, …, n` (`2 (n + 1)` events);
* for each player `i` and each of the `2 ^ n` coalitions `S`: one membership decision `i ∈ S`,
  and, when `i ∈ S`, one subtraction, one multiplication and one addition for the term
  `w(n, |S|) (t S - t (S \ {i}))`.

Reading a table entry or a weight, enumerating the coalitions, `|S|` and `S \ {i}`, and casting
a natural-number numeral into `K` are not counted. Each field operation counts `1` whatever its
operands; for rational inputs this is an arithmetic operation count, not a bit complexity.

## Main results

* `shapleyTable_ret`: over every field `K`, the algorithm returns `List.ofFn (tableShapley t)`.
  When `(n.factorial : K) = 0` (in positive characteristic `p ≤ n`), `tableWeight` evaluates to `0`
  by Lean's `x / 0 = 0` convention; when `(n.factorial : K) ≠ 0` (in particular over any field of
  characteristic zero), `tableWeight` is the genuine Shapley weight.
* `shapleyTable_ret_real`: for a real game `v` read as a table, the algorithm returns
  `List.ofFn (shapleyFormula v)`, the library's Shapley value over `ℝ` (characteristic zero).
* `shapleyTable_ret_map`: any field homomorphism `f : K →+* L` commutes with `shapleyTable`, so
  an exact rational run over `ℚ` gives the real Shapley value of the cast game.
* `shapleyTable_time`: exactly `3 * n + 2 + n * (2 ^ n + 3 * 2 ^ (n - 1))` counted events.
* `shapleyTable_time_le`, `shapleyTable_time_le_sq`: at most `6 * n * 2 ^ n + 2` events, hence at
  most `6 * (2 ^ n) ^ 2 + 2` for a table of length `L = 2 ^ n`.

## References and provenance

* Kamal Jain and Mohammad Mahdian, "Cost Sharing", Ch. 15 of *Algorithmic Game Theory* (2007),
  §15.6.1, p. 403 and footnote 4 (Shapley's subset formula).
* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (1994), Definition 291.2
  (Shapley's formula).
* **Derived here:** the executable `TimeM` table algorithm (`shapleyTable`), its unit-cost
  arithmetic/membership event model, and the exact event count and upper bounds
  (`shapleyTable_time`, `shapleyTable_time_le`, `shapleyTable_time_le_sq`).
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset
open Cslib.Algorithms.Lean
open MathlibExt.GameTheory.ShapleyValue

private theorem foldlM_ret {α β : Type*} (f : β → α → TimeM ℕ β) (l : List α) (b : β) :
    (l.foldlM f b).ret = l.foldl (fun b a => (f b a).ret) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_cons, ih]

private theorem foldlM_time {α β : Type*} (f : β → α → TimeM ℕ β) (c : α → ℕ)
    (hc : ∀ b a, (f b a).time = c a) (l : List α) (b : β) :
    (l.foldlM f b).time = (l.map c).sum := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_cons, ih, hc]

private theorem mapM_ret {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (l.mapM f).ret = l.map fun a => (f a).ret := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

private theorem mapM_time {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (l.mapM f).time = (l.map fun a => (f a).time).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

variable {K : Type*} [Field K] {n : ℕ}

/-- **Shapley weight in a field.** `tableWeight K n s = ((s - 1)! * (n - s)! : K) / (n! : K)` with
natural-number subtraction. When `(n.factorial : K) = 0` (for example in characteristic `p > 0`
with `p ≤ n`), Lean's `x / 0 = 0` convention gives `tableWeight K n s = 0`. Over `ℝ` (or any field
where `(n.factorial : K) ≠ 0`), `n!` is invertible and `tableWeight` is the genuine Shapley weight
(`shapleyWeight` is the real case). -/
def tableWeight (K : Type*) [Field K] (n s : ℕ) : K :=
  ((s - 1).factorial * (n - s).factorial : K) / n.factorial

/-- **Shapley's subset formula on a table.** `∑_{S ∋ i} w(n, |S|) (t S - t (S \ {i}))`. -/
def tableShapley (t : Finset (Fin n) → K) (i : Fin n) : K :=
  ∑ S ∈ univ.filter (fun S => i ∈ S), tableWeight K n S.card * (t S - t (S.erase i))

/-- **Timed factorial table.** `factorialTable m` returns `[0!, 1!, …, m!]` in `K`, with one
counted multiplication per factorial after `0!`. -/
def factorialTable : ℕ → TimeM ℕ (List K)
  | 0 => pure [1]
  | m + 1 => do
    let l ← factorialTable m
    TimeM.tick 1
    pure (l ++ [l.getD m 0 * ((m + 1 : ℕ) : K)])

/-- **Timed Shapley weight table.** Entry `s` (`0 ≤ s ≤ n`) is `w(n, s)`, computed from the
factorial table with one multiplication and one division. -/
def weightTable (K : Type*) [Field K] (n : ℕ) : TimeM ℕ (List K) := do
  let f ← factorialTable n
  (List.range (n + 1)).mapM fun s => do
    TimeM.tick 2
    pure (f.getD (s - 1) 0 * f.getD (n - s) 0 / f.getD n 0)

/-- **One Shapley payoff from a table.** Walk all coalitions; for each, decide `i ∈ S` and, if
so, add `wt[|S|] (t S - t (S \ {i}))` to the running sum. -/
def shapleyCoord (wt : List K) (t : Finset (Fin n) → K) (i : Fin n) : TimeM ℕ K :=
  (coalitions n).foldlM (fun acc S => do
    TimeM.tick 1
    if i ∈ S then do
      TimeM.tick 3
      pure (acc + wt.getD S.card 0 * (t S - t (S.erase i)))
    else pure acc) 0

/-- **All Shapley payoffs from a table.** Build the weight table once, then compute the payoff
of each player `0, …, n - 1` in turn. -/
def shapleyTable (t : Finset (Fin n) → K) : TimeM ℕ (List K) := do
  let wt ← weightTable K n
  (List.finRange n).mapM (shapleyCoord wt t)

theorem factorialTable_ret (m : ℕ) :
    (factorialTable m : TimeM ℕ (List K)).ret =
      (List.range (m + 1)).map fun k => (k.factorial : K) := by
  induction m with
  | zero => simp [factorialTable]
  | succ m ih =>
    simp only [factorialTable, TimeM.ret_bind, TimeM.ret_pure, ih]
    rw [List.range_succ (n := m + 1), List.map_append]
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (Nat.lt_succ_self m), Option.map_some, Option.getD_some, List.map_cons, List.map_nil,
      Nat.factorial_succ, List.cons.injEq, and_true]
    push_cast
    ring

theorem factorialTable_time (m : ℕ) : (factorialTable m : TimeM ℕ (List K)).time = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [factorialTable, ih]

private theorem getD_factorials {m k : ℕ} (hk : k ≤ m) :
    ((List.range (m + 1)).map fun k => (k.factorial : K)).getD k 0 = k.factorial := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range (Nat.lt_succ_of_le hk)]

theorem weightTable_ret_getD {s : ℕ} (hs : s ≤ n) :
    (weightTable K n).ret.getD s 0 = tableWeight K n s := by
  simp only [weightTable, TimeM.ret_bind, mapM_ret, factorialTable_ret, TimeM.ret_pure]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hs),
    Option.map_some, Option.getD_some]
  rw [getD_factorials (by omega), getD_factorials (by omega), getD_factorials le_rfl, tableWeight]

theorem weightTable_time : (weightTable K n).time = n + 2 * (n + 1) := by
  simp [weightTable, mapM_time, factorialTable_time]
  omega

/-- **Return value of one payoff computation.** With the weight table, the fold returns the
subset formula. -/
theorem shapleyCoord_ret (t : Finset (Fin n) → K) (i : Fin n) :
    (shapleyCoord (weightTable K n).ret t i).ret = tableShapley t i := by
  rw [shapleyCoord, foldlM_ret]
  have hstep : ∀ (acc : K) (S : Finset (Fin n)),
      ((do
        TimeM.tick 1
        if i ∈ S then do
          TimeM.tick 3
          pure (acc + (weightTable K n).ret.getD S.card 0 * (t S - t (S.erase i)))
        else pure acc : TimeM ℕ K)).ret =
        acc + if i ∈ S then tableWeight K n S.card * (t S - t (S.erase i)) else 0 := by
    intro acc S
    by_cases hi : i ∈ S
    · have hw := weightTable_ret_getD (K := K) (n := n) (s := S.card)
        (by simpa using card_le_univ S)
      rw [List.getD_eq_getElem?_getD] at hw
      simp [hi, hw]
    · simp [hi]
  simp only [hstep]
  have hfold : ∀ (l : List (Finset (Fin n))) (a : K),
      l.foldl (fun acc S => acc + if i ∈ S then tableWeight K n S.card * (t S - t (S.erase i))
        else 0) a =
        a + (l.map fun S => if i ∈ S then tableWeight K n S.card * (t S - t (S.erase i))
          else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons S l ih => intro a; simp [ih, add_assoc]
  rw [hfold, zero_add, sum_coalitions, tableShapley, sum_filter]

/-- **Counted events of one payoff computation.** `2 ^ n` membership decisions and three field
operations for each of the `2 ^ (n - 1)` coalitions containing `i`. -/
theorem shapleyCoord_time (wt : List K) (t : Finset (Fin n) → K) (i : Fin n) :
    (shapleyCoord wt t i).time = 2 ^ n + 3 * 2 ^ (n - 1) := by
  rw [shapleyCoord, foldlM_time _ (fun S => 1 + if i ∈ S then 3 else 0)]
  · rw [sum_coalitions, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
      Fintype.card_finset, Fintype.card_fin, card_filter_mem]
    simp [mul_comm]
  · intro acc S
    by_cases hi : i ∈ S <;> simp [hi]

/-- **The table algorithm computes the subset formula over every field.** For every field `K` and
every table `t : Finset (Fin n) → K`, `(shapleyTable t).ret = List.ofFn (tableShapley t)`. When
`(n.factorial : K) = 0`, `tableWeight K n s = 0` by `x / 0 = 0`; for the genuine Shapley value on
real games (characteristic zero), see `shapleyTable_ret_real`. -/
theorem shapleyTable_ret (t : Finset (Fin n) → K) :
    (shapleyTable t).ret = List.ofFn (tableShapley t) := by
  simp only [shapleyTable, TimeM.ret_bind, mapM_ret, shapleyCoord_ret, List.ofFn_eq_map]

/-- **Agreement with the library's Shapley value.** For a real game `v` read as the table
`S ↦ v(S)`, `(shapleyTable fun S => v.charFun ↑S).ret = List.ofFn (shapleyFormula v)`. -/
theorem shapleyTable_ret_real (v : CoopGame (Fin n)) :
    (shapleyTable fun S : Finset (Fin n) => v.charFun ↑S).ret = List.ofFn (shapleyFormula v) := by
  rw [shapleyTable_ret]
  congr 1
  funext i
  rw [shapleyFormula_apply, tableShapley, Fintype.card_fin]
  rfl

/-- **Ring homomorphisms commute with the table algorithm.** For any ring homomorphism
`f : K →+* L` between fields and any table `t : Finset (Fin n) → K`,
`(shapleyTable fun S => f (t S)).ret = (shapleyTable t).ret.map f`. -/
theorem shapleyTable_ret_map {L : Type*} [Field L] (f : K →+* L)
    (t : Finset (Fin n) → K) :
    (shapleyTable fun S => f (t S)).ret = (shapleyTable t).ret.map f := by
  rw [shapleyTable_ret, shapleyTable_ret, List.map_ofFn]
  congr 1
  funext i
  simp [tableShapley, tableWeight, map_sum, map_div₀]

/-- **Exact counted events of the table algorithm.** For every field `K` and table
`t : Finset (Fin n) → K`, `(shapleyTable t).time = 3 * n + 2 + n * (2 ^ n + 3 * 2 ^ (n - 1))`. -/
theorem shapleyTable_time (t : Finset (Fin n) → K) :
    (shapleyTable t).time = 3 * n + 2 + n * (2 ^ n + 3 * 2 ^ (n - 1)) := by
  simp only [shapleyTable, TimeM.time_bind, weightTable_time, mapM_time, shapleyCoord_time,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  omega

/-- **Explicit `6 * n * 2 ^ n + 2` bound on counted events.** For every field `K` and table
`t : Finset (Fin n) → K`, `(shapleyTable t).time ≤ 6 * n * 2 ^ n + 2`. -/
theorem shapleyTable_time_le (t : Finset (Fin n) → K) :
    (shapleyTable t).time ≤ 6 * n * 2 ^ n + 2 := by
  rw [shapleyTable_time]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  simp only [Nat.add_sub_cancel_left, pow_add, pow_one]
  nlinarith

/-- **Quadratic bound in the table length `L = 2 ^ n`.** For every field `K` and table
`t : Finset (Fin n) → K`, `(shapleyTable t).time ≤ 6 * (2 ^ n) ^ 2 + 2`. -/
theorem shapleyTable_time_le_sq (t : Finset (Fin n) → K) :
    (shapleyTable t).time ≤ 6 * (2 ^ n) ^ 2 + 2 := by
  have h := shapleyTable_time_le t
  have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  nlinarith

end Cslib.Algorithms.Lean.CoalitionalGames
