/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerBitCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing a player with a binary countdown, and a tighter bit-charge bound

`removeAt w i` walks to position `i` with a countdown whose counter is a natural number; the bit
model of `PositivePowerBitCost` charges each of its `i + 1` steps the bit length `size n` of a
counter, for a countdown charge of up to `n · size n`. This file keeps the counter as an explicit
binary numeral and charges what a decrement actually touches.

## The counter

A counter is a list of bits, least significant first (`binVal`), with no trailing `false`
(`Canonical`), so the counter is zero exactly when the list is empty (`binVal_eq_zero_iff`): the
zero test inspects one cell. `decTimed` subtracts one: it walks over the low `false` bits turning
each into `true` (one borrow step each) and turns the first `true` into `false`, deleting it if it
was the last bit so that the result is canonical again. Each visited bit is one counted event, so
decrementing a positive counter `m` costs the number of trailing zeros of `m` plus one.
`toBinTimed` produces the canonical counter of a natural number, one counted event per bit, for
`size i` events in total (`toBinTimed_time`).

## Main results

* `decTimed_time_add_ones`: the potential identity `time + ones c = ones c' + 2` for one decrement
  `c ↦ c'` of a positive counter, where `ones` counts the `true` bits.
* `removeAtBin_ret`: started from the canonical counter of `k < |w|`, the binary countdown removal
  returns exactly what `removeAt w k` returns, the entry `w[k]` and the list without it.
* `removeAtBin_time_add_ones`: it makes `3 k + 1 - ones c` counted events, namely `k + 1` zero
  tests (the `k + 1` steps of `removeAt`, `removeAt_time`) and `2 k - ones c ≤ 2 k` bit touches
  in its `k` decrements (`removeAtBin_time_le`).
* `positivePowerCappedBin_ret`: the capped decision with the binary countdown returns the same
  answer as `positivePowerCapped`, so for a quota `q > 0` it decides positive Shapley–Shubik power
  (`positivePowerCappedBin_ret_iff`).
* `positivePowerCappedBin_time_add_ones`: its counted events split into `n` capping comparisons,
  `size i` conversion steps, `3 i + 1 - ones(i)` countdown events, the subset-sum events and two
  final events.
* `bitChargeBin_le`, `bitChargeBin_le_explicit`: for a quota `q > 0`, the bit charge is at most
  `∑ⱼ size wⱼ + n · size q + 4 n + (n + 3 + (7 n + 1) q) · size (2 q)`, and hence at most
  `∑ⱼ size wⱼ + 29 n q · size q`. Consequently it is at most `L + 29 n q · size q` for every number
  `L ≥ ∑ⱼ size wⱼ`. The explicit form needs `q > 0`: for `w = [0]`, `q = 0`, `i = 0` the charge is
  `1` (one zero test) and its right-hand side is `0`.

## Bit model

As in `PositivePowerBitCost`, numbers are natural numbers in binary and `Nat.size` is the bit
length, with the convention `Nat.size 0 = 0` (a width, not the length of a written numeral). A
capping comparison is assigned its operands' widths `size wⱼ + size q`, which depend on the weight
compared; every subset-sum event, assignment events included, and the two final events are
assigned the fixed width `size (2 q)`; for the events among them that compare or add,
`capped_operands_lt` (for `q > 0`) shows that their operands are below `2 q`. The countdown is now
assigned the fixed charge one per counted event: producing one bit of the counter from the index,
one zero test, or one bit visited by a decrement. So, for a list of length `n` and a quota `q`,
each countdown event costs one and each subset-sum or final event costs `size (2 q)`, whatever that
event's operands are, while each capping comparison costs `size wⱼ + size q`, which depends on the
weight `wⱼ` compared. Following list cells and the address arithmetic behind them are not charged.
The bound is on charges in this stated model, composed from proved event counts, not a
Turing-machine running time. Its term `29 n q · size q` involves the value `q`, and
`q < 2 ^ size q`, where the largest quota of bit width `b ≥ 1` is `2 ^ b - 1`; on the powers-of-two
family the underlying procedure makes at least `2 ^ k - 1` counted events
(`positivePower_time_ge_powers_of_two`).

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  MIT Press (2009), §17.1–17.3 (aggregate and potential analysis of a binary counter; the
  decrementing counter is its mirror image).
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.ExactSubsetSum
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

namespace BinaryCounter

/-- The value of a list of bits, least significant bit first. -/
def binVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binVal bs

/-- The number of `true` bits. -/
def ones (c : List Bool) : ℕ := c.count true

/-- **Canonical counter**: no trailing `false`, so zero is the empty list. -/
def Canonical : List Bool → Prop
  | [] => True
  | [b] => b = true
  | _ :: b :: bs => Canonical (b :: bs)

theorem canonical_tail {b : Bool} {bs : List Bool} (h : Canonical (b :: bs)) : Canonical bs := by
  match bs, h with
  | [], _ => trivial
  | _ :: _, h => exact h

theorem binVal_pos_of_canonical {c : List Bool} (hc : Canonical c) (hne : c ≠ []) :
    0 < binVal c := by
  induction c with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    match bs, hc, ih with
    | [], hc, _ =>
      simp only [Canonical] at hc
      simp [binVal, hc]
    | b' :: bs', hc, ih =>
      have := ih hc (List.cons_ne_nil _ _)
      have h2 : binVal (b :: b' :: bs') = (if b then 1 else 0) + 2 * binVal (b' :: bs') := rfl
      omega

/-- **The zero test inspects one cell**: a canonical counter is zero exactly when it is empty. -/
theorem binVal_eq_zero_iff {c : List Bool} (hc : Canonical c) : binVal c = 0 ↔ c = [] := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hne
  exact absurd h (binVal_pos_of_canonical hc hne).ne'

theorem ones_le_binVal (c : List Bool) : ones c ≤ binVal c := by
  induction c with
  | nil => simp [ones, binVal]
  | cons b bs ih =>
    simp only [ones, List.count_cons, binVal] at *
    cases b <;> simp <;> omega

/-- **Timed decrement.** Each visited bit is one counted event: a low `false` becomes `true`
(a borrow), and the first `true` becomes `false`, or is deleted when it is the last bit. -/
def decTimed : List Bool → TimeM ℕ (List Bool)
  | [] => pure []
  | [true] => do
    TimeM.tick 1
    pure []
  | true :: b :: bs => do
    TimeM.tick 1
    pure (false :: b :: bs)
  | false :: bs => do
    TimeM.tick 1
    let r ← decTimed bs
    pure (true :: r)

/-- A decrement of a positive canonical counter subtracts one and stays canonical. -/
theorem decTimed_ret {c : List Bool} (hc : Canonical c) (hne : c ≠ []) :
    Canonical (decTimed c).ret ∧ binVal (decTimed c).ret + 1 = binVal c := by
  induction c with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases b with
    | true =>
      match bs, hc with
      | [], _ => simp [decTimed, Canonical, binVal]
      | b' :: bs', hc =>
        refine ⟨hc, ?_⟩
        simp [decTimed, binVal]
        omega
    | false =>
      match bs, hc, ih with
      | [], hc, _ => simp [Canonical] at hc
      | b' :: bs', hc, ih =>
        obtain ⟨h1, h2⟩ := ih hc (List.cons_ne_nil _ _)
        simp only [decTimed, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨?_, ?_⟩
        · cases hr : (decTimed (b' :: bs')).ret with
          | nil => simp [Canonical]
          | cons x xs => simpa [Canonical, hr] using h1
        · simp only [binVal] at h2 ⊢
          simp only [Bool.false_eq_true, ite_false, ite_true]
          omega

/-- **Potential identity for one decrement.** For a counter `c` that contains a `true` bit, the
counted events of `decTimed c` plus the number of `true` bits of `c` equal the number of `true`
bits of the result plus `2`. -/
theorem decTimed_time_add_ones {c : List Bool} (h : true ∈ c) :
    (decTimed c).time + ones c = ones (decTimed c).ret + 2 := by
  induction c with
  | nil => simp at h
  | cons b bs ih =>
    cases b with
    | true =>
      match bs with
      | [] => simp [decTimed, ones]
      | b' :: bs' =>
        simp only [decTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
          TimeM.ret_pure, ones, List.count_cons]
        simp
        omega
    | false =>
      have hbs : true ∈ bs := by simpa using h
      have := ih hbs
      simp only [decTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
        TimeM.ret_pure, ones, List.count_cons] at this ⊢
      simp at this ⊢
      omega

theorem true_mem_of_canonical {c : List Bool} (hc : Canonical c) (hne : c ≠ []) : true ∈ c := by
  induction c with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    match bs, hc, ih with
    | [], hc, _ =>
      simp only [Canonical] at hc
      simp [hc]
    | b' :: bs', hc, ih => exact List.mem_cons_of_mem _ (ih hc (List.cons_ne_nil _ _))

/-- **Timed binary counter of an index**, one counted event per bit produced. The fuel `f` only
makes the recursion structural; `toBinTimed` uses `f = n`, which suffices. -/
def toBinTimedAux : ℕ → ℕ → TimeM ℕ (List Bool)
  | 0, _ => pure []
  | f + 1, n =>
    if n = 0 then pure []
    else do
      TimeM.tick 1
      let r ← toBinTimedAux f (n / 2)
      pure (decide (n % 2 = 1) :: r)

/-- **The canonical counter of `n`**, read off its binary digits. -/
def toBinTimed (n : ℕ) : TimeM ℕ (List Bool) := toBinTimedAux n n

theorem toBinTimedAux_zero (f : ℕ) : toBinTimedAux f 0 = pure [] := by
  cases f <;> rfl

theorem toBinTimedAux_succ (f n : ℕ) (h0 : n ≠ 0) :
    (toBinTimedAux (f + 1) n).ret = decide (n % 2 = 1) :: (toBinTimedAux f (n / 2)).ret ∧
      (toBinTimedAux (f + 1) n).time = (toBinTimedAux f (n / 2)).time + 1 := by
  refine ⟨?_, ?_⟩ <;> simp [toBinTimedAux, h0]
  omega

theorem toBinTimedAux_spec (f n : ℕ) (hn : n ≤ f) :
    Canonical (toBinTimedAux f n).ret ∧ binVal (toBinTimedAux f n).ret = n ∧
      n < 2 ^ (toBinTimedAux f n).time ∧
      (0 < n → 2 ^ ((toBinTimedAux f n).time - 1) ≤ n) := by
  induction f generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [toBinTimedAux, Canonical, binVal]
  | succ f ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [toBinTimedAux, Canonical, binVal]
    · obtain ⟨hc, hv, hlt, hge⟩ := ih (n / 2) (by omega)
      obtain ⟨hr, ht⟩ := toBinTimedAux_succ f n h0
      rw [hr, ht]
      generalize hR : (toBinTimedAux f (n / 2)).ret = R at hc hv
      generalize hT : (toBinTimedAux f (n / 2)).time = t at hlt hge
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases R with
        | nil =>
          simp only [Canonical, binVal] at hv ⊢
          simp only [decide_eq_true_eq]
          omega
        | cons x xs => exact hc
      · simp only [binVal, hv, decide_eq_true_eq]
        split_ifs <;> omega
      · rw [pow_succ]
        omega
      · intro _
        rw [Nat.add_sub_cancel]
        by_cases hq : n / 2 = 0
        · have : t = 0 := by
            rw [← hT, hq, toBinTimedAux_zero]
            rfl
          subst this
          simp
          omega
        · have h1 := hge (by omega)
          have ht0 : t ≠ 0 := by
            rintro rfl
            simp at hlt
            omega
          obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
          simp only [Nat.succ_sub_one, pow_succ] at h1 ⊢
          omega

theorem toBinTimed_canonical (n : ℕ) : Canonical (toBinTimed n).ret :=
  (toBinTimedAux_spec n n le_rfl).1

theorem binVal_toBinTimed (n : ℕ) : binVal (toBinTimed n).ret = n :=
  (toBinTimedAux_spec n n le_rfl).2.1

/-- **Conversion cost**: producing the counter of `n` takes `size n` counted events. -/
theorem toBinTimed_time (n : ℕ) : (toBinTimed n).time = Nat.size n := by
  obtain ⟨-, -, hlt, hge⟩ := toBinTimedAux_spec n n le_rfl
  change (toBinTimedAux n n).time = Nat.size n
  apply le_antisymm
  · by_cases hn : n = 0
    · subst hn
      simp [toBinTimedAux]
    · have h := hge (Nat.pos_of_ne_zero hn)
      have : (toBinTimedAux n n).time - 1 < Nat.size n := Nat.lt_size.mpr h
      omega
  · exact Nat.size_le.mpr hlt

end BinaryCounter

open BinaryCounter

/-- **Timed removal of one position with a binary countdown.** At each visited position, one
counted zero test of the counter; if it is not zero, decrement it (`decTimed`) and move on. The
theorems below describe a canonical counter of value `k < |w|`; for a larger value the walk ends
at the end of the list and removes nothing. -/
def removeAtBin : List ℕ → List Bool → TimeM ℕ (ℕ × List ℕ)
  | [], _ => pure (0, [])
  | x :: xs, [] => do
    TimeM.tick 1
    pure (x, xs)
  | x :: xs, b :: bs => do
    TimeM.tick 1
    let c ← decTimed (b :: bs)
    let r ← removeAtBin xs c
    pure (r.1, x :: r.2)

/-- **Same entry and list as `removeAt`.** Started from a canonical counter of value `k < |w|`,
the binary countdown removes exactly what `removeAt w k` removes. -/
theorem removeAtBin_ret (w : List ℕ) (c : List Bool) (hc : Canonical c)
    (hk : binVal c < w.length) : (removeAtBin w c).ret = (removeAt w (binVal c)).ret := by
  induction w generalizing c with
  | nil => simp at hk
  | cons x xs ih =>
    match c, hc with
    | [], _ => rfl
    | b :: bs, hc =>
      obtain ⟨h1, h2⟩ := decTimed_ret hc (List.cons_ne_nil _ _)
      have hv : binVal (b :: bs) = binVal (decTimed (b :: bs)).ret + 1 := h2.symm
      simp only [removeAtBin, TimeM.ret_bind, TimeM.ret_pure]
      rw [ih _ h1 (by simp at hk; omega), hv]
      simp [removeAt]

/-- **Exact countdown events.** From a canonical counter `c` of value `k < |w|`, the removal makes
`3 k + 1 - ones c` counted events: `k + 1` zero tests and `2 k - ones c` decrement bit touches. -/
theorem removeAtBin_time_add_ones (w : List ℕ) (c : List Bool) (hc : Canonical c)
    (hk : binVal c < w.length) :
    (removeAtBin w c).time + ones c = 3 * binVal c + 1 := by
  induction w generalizing c with
  | nil => simp at hk
  | cons x xs ih =>
    match c, hc with
    | [], _ => simp [removeAtBin, ones, binVal]
    | b :: bs, hc =>
      obtain ⟨h1, h2⟩ := decTimed_ret hc (List.cons_ne_nil _ _)
      have hpot := decTimed_time_add_ones (true_mem_of_canonical hc (List.cons_ne_nil _ _))
      have hrec := ih _ h1 (by simp at hk; omega)
      simp only [removeAtBin, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      omega

/-- The zero tests of the binary countdown are the `k + 1` steps of `removeAt`, and its decrements
touch at most `2 k` bits. -/
theorem removeAtBin_time_le (w : List ℕ) (c : List Bool) (hc : Canonical c)
    (hk : binVal c < w.length) :
    (removeAtBin w c).time ≤ (removeAt w (binVal c)).time + 2 * binVal c := by
  have := removeAtBin_time_add_ones w c hc hk
  rw [removeAt_time w _ hk]
  omega

/-- **Positive power at a position, with a binary countdown.** For `k < |w|`: convert the index
to a counter, remove the entry, run the exact subset-sum procedure with target `q - 1`, then one
counted addition and one counted comparison. Its answer is that of `positivePowerAt`, which
decides positive power for `q > 0`. -/
def positivePowerAtBin (w : List ℕ) (q k : ℕ) : TimeM ℕ Bool := do
  let c ← toBinTimed k
  let r ← removeAtBin w c
  let best ← exactSubsetSum r.2 (q - 1)
  TimeM.tick 1
  let total := best + r.1
  TimeM.tick 1
  pure (decide (q ≤ total))

/-- **Capped positive power with a binary countdown.** Cap every weight at the quota `q`, with one
counted comparison per weight (`capWeightsTimed`), then run `positivePowerAtBin` on the capped list
at the position of `i`. -/
def positivePowerCappedBin (w : List ℕ) (q : ℕ) (i : Fin w.length) : TimeM ℕ Bool := do
  let capped ← capWeightsTimed q w
  positivePowerAtBin capped q i.val

theorem removeAtBin_toBin_ret (w : List ℕ) (k : ℕ) (hk : k < w.length) :
    (removeAtBin w (toBinTimed k).ret).ret = (w[k], w.eraseIdx k) := by
  have h := removeAtBin_ret w _ (toBinTimed_canonical k) (by rw [binVal_toBinTimed]; exact hk)
  rw [h, binVal_toBinTimed, removeAt_ret w k hk]

/-- **Same answer as `positivePowerCapped`.** For every quota `q`, `positivePowerCappedBin w q i`
returns what `positivePowerCapped w q i` returns. -/
theorem positivePowerCappedBin_ret (w : List ℕ) (q : ℕ) (i : Fin w.length) :
    (positivePowerCappedBin w q i).ret = (positivePowerCapped w q i).ret := by
  have hi : i.val < (capWeights w q).length := by rw [length_capWeights]; exact i.isLt
  simp only [positivePowerCappedBin, positivePowerCapped, positivePowerAtBin, positivePowerAt,
    TimeM.ret_bind, TimeM.ret_pure, capWeightsTimed_ret,
    removeAtBin_toBin_ret _ _ hi, removeAt_ret _ _ hi]

/-- **Correctness**: the capped binary-countdown procedure decides positive Shapley–Shubik
power. For a positive quota `q`, `positivePowerCappedBin w q i` returns `true` exactly when player
`i` has positive Shapley–Shubik power in the weighted voting game `[q; w]`. -/
theorem positivePowerCappedBin_ret_iff (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    (positivePowerCappedBin w q i).ret = true ↔
      0 < shapleyFormula (weightedGame w.get q hq) i := by
  rw [positivePowerCappedBin_ret, positivePowerCapped_ret_iff w q hq]

/-- **Exact counted events of the capped binary-countdown procedure**: `n` capping comparisons,
`size i` conversion steps, `3 i + 1 - ones(i)` countdown events, the subset-sum events on the
other capped weights and two final events. -/
theorem positivePowerCappedBin_time_add_ones (w : List ℕ) (q : ℕ) (i : Fin w.length) :
    (positivePowerCappedBin w q i).time + ones (toBinTimed i.val).ret =
      w.length + Nat.size i.val + (3 * i.val + 1) +
        (exactSubsetSum (otherWeights (capWeights w q) (capEquiv w q i)) (q - 1)).time + 2 := by
  have hi : i.val < (capWeights w q).length := by rw [length_capWeights]; exact i.isLt
  have hcd := removeAtBin_time_add_ones (capWeights w q) _ (toBinTimed_canonical i.val)
    (by rw [binVal_toBinTimed]; exact hi)
  rw [binVal_toBinTimed] at hcd
  have hoth : (capWeights w q).eraseIdx i.val =
      otherWeights (capWeights w q) (capEquiv w q i) := by
    rw [otherWeights_eq_eraseIdx]
    rfl
  simp only [positivePowerCappedBin, positivePowerAtBin, TimeM.time_bind, TimeM.time_tick,
    TimeM.time_pure, capWeightsTimed_time, capWeightsTimed_ret, toBinTimed_time,
    removeAtBin_toBin_ret _ _ hi, hoth]
  omega

/-- **Bit charge with the binary countdown**, in the bit model of this file: capping comparisons
are assigned their operands' bit lengths, every conversion, zero-test and decrement event of the
countdown is assigned one, and every later counted event, assignment events included, the fixed
width `size (2 q)`. -/
def bitChargeBin (w : List ℕ) (q : ℕ) (i : Fin w.length) : ℕ :=
  (w.map fun x => Nat.size x + Nat.size q).sum +
    ((toBinTimed i.val).time + (removeAtBin (capWeights w q) (toBinTimed i.val).ret).time) +
    ((exactSubsetSum (otherWeights (capWeights w q) (capEquiv w q i)) (q - 1)).time + 2) *
      Nat.size (2 * q)

/-- **The countdown part of `bitChargeBin` is at most `4 i + 1`.** The conversion and removal
events of the binary countdown for position `i` number at most `4 i + 1`. -/
theorem countdown_charge_le (w : List ℕ) (q : ℕ) (i : Fin w.length) :
    (toBinTimed i.val).time + (removeAtBin (capWeights w q) (toBinTimed i.val).ret).time ≤
      4 * i.val + 1 := by
  have hi : i.val < (capWeights w q).length := by rw [length_capWeights]; exact i.isLt
  have hcd := removeAtBin_time_add_ones (capWeights w q) _ (toBinTimed_canonical i.val)
    (by rw [binVal_toBinTimed]; exact hi)
  rw [binVal_toBinTimed] at hcd
  have hs : Nat.size i.val ≤ i.val := Nat.size_le.mpr (Nat.lt_two_pow_self)
  rw [toBinTimed_time]
  omega

/-- **Tighter compositional bit-charge bound.** For `n` players and quota `q > 0`, the charge is
at most `∑ⱼ size wⱼ + n · size q + 4 n + (n + 3 + (7 n + 1) q) · size (2 q)`: the countdown term
`n · size n` of `bitCharge_le` becomes `4 n`. -/
theorem bitChargeBin_le (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    bitChargeBin w q i ≤ (w.map Nat.size).sum + w.length * Nat.size q + 4 * w.length +
      (w.length + 3 + (7 * w.length + 1) * q) * Nat.size (2 * q) := by
  have hpre : (w.map fun x => Nat.size x + Nat.size q).sum =
      (w.map Nat.size).sum + w.length * Nat.size q := by
    rw [List.sum_map_add]
    simp [List.map_const', List.sum_replicate]
  have hi : i.val + 1 ≤ w.length := i.isLt
  have hcd := countdown_charge_le w q i
  have he := exactSubsetSum_time_le_numeric
    (otherWeights (capWeights w q) (capEquiv w q i)) (q - 1)
  have hl := (length_otherWeights_le (capWeights w q) (capEquiv w q i)).trans
    (length_capWeights w q).le
  have hm : min (q - 1 + 1)
      ((otherWeights (capWeights w q) (capEquiv w q i)).sum + 1) ≤ q := by omega
  have hc : (7 * (otherWeights (capWeights w q) (capEquiv w q i)).length + 1) *
      min (q - 1 + 1) ((otherWeights (capWeights w q) (capEquiv w q i)).sum + 1) ≤
      (7 * w.length + 1) * q := Nat.mul_le_mul (by omega) hm
  have hdp : (exactSubsetSum (otherWeights (capWeights w q) (capEquiv w q i)) (q - 1)).time + 2 ≤
      w.length + 3 + (7 * w.length + 1) * q := by omega
  unfold bitChargeBin
  rw [hpre]
  have h2 := Nat.mul_le_mul_right (Nat.size (2 * q)) hdp
  omega

private theorem explicit_aux (n q s s2 : ℕ) (hn : 1 ≤ n) (hq : 0 < q) (hs : 1 ≤ s)
    (hs2 : s2 ≤ 2 * s) : n * s + 4 * n + (n + 3 + (7 * n + 1) * q) * s2 ≤ 29 * n * q * s := by
  have hnq : 1 ≤ n * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hA : n + 3 + (7 * n + 1) * q ≤ 12 * (n * q) := by nlinarith
  have hB : (n + 3 + (7 * n + 1) * q) * s2 ≤ 24 * (n * q * s) := by
    calc (n + 3 + (7 * n + 1) * q) * s2 ≤ 12 * (n * q) * (2 * s) := Nat.mul_le_mul hA hs2
      _ = 24 * (n * q * s) := by ring
  have hC : n * s ≤ n * q * s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hq)
  have hD : n ≤ n * q * s := by nlinarith
  have hE : 29 * n * q * s = 29 * (n * q * s) := by ring
  omega

/-- **Explicit form.** For a quota `q > 0`, the bit charge is at most
`∑ⱼ size wⱼ + 29 · n · q · size q`. -/
theorem bitChargeBin_le_explicit (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    bitChargeBin w q i ≤ (w.map Nat.size).sum + 29 * w.length * q * Nat.size q := by
  have h := bitChargeBin_le w q hq i
  have hn : 1 ≤ w.length := by have := i.isLt; omega
  have hsq : 1 ≤ Nat.size q := Nat.size_pos.mpr hq
  have hs2 : Nat.size (2 * q) ≤ 2 * Nat.size q := by
    have h1 : Nat.size (2 * q) ≤ Nat.size q + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self q
      omega
    omega
  have := explicit_aux w.length q (Nat.size q) (Nat.size (2 * q)) hn hq hsq hs2
  omega

end Cslib.Algorithms.Lean.CoalitionalGames
