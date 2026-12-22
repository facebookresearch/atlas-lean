/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerSubsetSum
public import Mathlib.Data.Nat.Size
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Positive power with operands below `2 q`, and a bit-charge bound

`positivePower` counts unit-cost events; its operands can be as large as the input weights.
`positivePowerCapped` first caps every weight at the quota, `wⱼ ↦ min(wⱼ, q)`, with one counted
comparison per weight, and then runs `positivePowerAt` on the list that the capping pass returns.

## Main results

* `positivePowerCapped_ret`: for a quota `q > 0`, capping does not change the answer, so
  `positivePowerCapped` also decides positive Shapley–Shubik power
  (`positivePowerCapped_ret_iff`).
* `positivePowerCapped_time`: for every quota, its counted events split exactly into `n` capping
  comparisons, `i + 1` countdown steps removing `i`, the subset-sum events and one final addition
  and comparison.
* `capped_operands_lt`: for a quota `q > 0`, after capping every number the subset-sum phase
  forms is below `2 q`: every capped weight is at most `q`, every entry of every saved list of
  sums and its shift `z + xₖ` are below `2 q`, every entry of the final list is below `q`, and
  the final sum `r + wᵢ'` is below `2 q`. (That every saved sum is at most the target `q - 1` is
  `exactSubsetSumSums_mem`.) For `q = 0` the saved sum `0` is not below `2 q`
  (`not_capped_operands_lt_of_quota_zero`).
* `bitCharge_le`: for a quota `q > 0`, the bit-charge bound below.

## Bit model

Numbers are natural numbers in binary; `Nat.size m` is the bit length of `m`, with the convention
`Nat.size 0 = 0` (a width, not the length of a written numeral). Every counted event is assigned a
charge according to its group:

* a capping comparison of `wⱼ` with `q` is assigned its operands' widths `size wⱼ + size q`, so
  this charge depends on the weight compared;
* a countdown step of the removal of position `i` is assigned the fixed width `size n`; the counters
  it tests have values at most `i < n` (for a valid position `i`);
* every counted event of the subset-sum phase, and the final addition and comparison, is assigned
  the fixed width `size (2 q)`. This includes the subset-sum phase's initial and phase assignment
  events, which neither compare nor add numbers. For the events that do compare or add,
  `capped_operands_lt` (for `q > 0`) shows that their operands are below `2 q`, which is what
  justifies this width.

So, for a list of length `n` and a quota `q`, each countdown step costs `size n` and each
subset-sum or final event costs `size (2 q)`, whatever that event's operands are, while each
capping comparison costs `size wⱼ + size q`, which depends on the weight `wⱼ` compared. Following
a list cell, reading an entry, allocating a cell and the address arithmetic behind them are not
charged, nor is anything outside the counted events. For a quota `q > 0` the total `bitCharge`
is at most

`∑ⱼ size wⱼ + n · size q + n · size n + (n + 3 + (7 n + 1) q) · size (2 q)`  (`bitCharge_le`).

This is a bound on charges in a stated model, composed from the proved event counts and the
proved operand bound, not a Turing-machine running time. It is still pseudo-polynomial: the
factor `q` is the value of the quota, and `q < 2 ^ size q`, where the largest quota of bit width
`b ≥ 1` is `2 ^ b - 1`, so the factor can be exponential in the bit length of `q`; on the
powers-of-two family the underlying procedure makes at least `2 ^ k - 1` counted events
(`positivePower_time_ge_powers_of_two`). The countdown counters need their own `size n` charge:
for `q = 1` and `n = 5` the counter `4` is not below `2 q`.
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.ExactSubsetSum
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

/-- **Weights capped at the quota.** -/
def capWeights (w : List ℕ) (q : ℕ) : List ℕ := w.map (min · q)

/-- **Timed capping.** One counted comparison with `q` per weight. -/
def capWeightsTimed (q : ℕ) : List ℕ → TimeM ℕ (List ℕ)
  | [] => pure []
  | x :: xs => do
    TimeM.tick 1
    let rest ← capWeightsTimed q xs
    pure (min x q :: rest)

theorem capWeightsTimed_ret (q : ℕ) (w : List ℕ) : (capWeightsTimed q w).ret = capWeights w q := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [capWeightsTimed, ih, capWeights]

theorem capWeightsTimed_time (q : ℕ) (w : List ℕ) : (capWeightsTimed q w).time = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp [capWeightsTimed, ih]
    omega

theorem length_capWeights (w : List ℕ) (q : ℕ) : (capWeights w q).length = w.length := by
  simp [capWeights]

/-- The players of the capped list are the players of the input. -/
def capEquiv (w : List ℕ) (q : ℕ) : Fin w.length ≃ Fin (capWeights w q).length :=
  finCongr (length_capWeights w q).symm

theorem get_capWeights (w : List ℕ) (q : ℕ) (j : Fin w.length) :
    (capWeights w q).get (capEquiv w q j) = min (w.get j) q := by
  simp [capWeights, capEquiv]
  rfl

/-- **Positive power after capping the weights at the quota.** The subset-sum decision runs on
the list the timed capping pass returns. -/
def positivePowerCapped (w : List ℕ) (q : ℕ) (i : Fin w.length) : TimeM ℕ Bool := do
  let capped ← capWeightsTimed q w
  positivePowerAt capped q i.val

private theorem swing_capped_iff (w : List ℕ) (q : ℕ) (i : Fin w.length)
    (S : Finset (Fin w.length)) :
    (∑ j ∈ S, w.get j < q ∧ q ≤ ∑ j ∈ S, w.get j + w.get i) ↔
      (∑ j ∈ S, min (w.get j) q < q ∧ q ≤ ∑ j ∈ S, min (w.get j) q + min (w.get i) q) := by
  by_cases hbig : ∃ j ∈ S, q ≤ w.get j
  · obtain ⟨j, hj, hq⟩ := hbig
    have h1 : w.get j ≤ ∑ k ∈ S, w.get k := single_le_sum (fun _ _ => Nat.zero_le _) hj
    have h2 : min (w.get j) q ≤ ∑ k ∈ S, min (w.get k) q :=
      single_le_sum (f := fun k => min (w.get k) q) (fun _ _ => Nat.zero_le _) hj
    have : min (w.get j) q = q := min_eq_right hq
    omega
  · simp only [not_exists, not_and, not_le] at hbig
    have hs : ∑ j ∈ S, min (w.get j) q = ∑ j ∈ S, w.get j :=
      sum_congr rfl fun j hj => min_eq_left (hbig j hj).le
    rw [hs]
    omega

/-- **Capping does not change the answer.** For a positive quota `q`, capping the weights at the
quota does not change the answer: `positivePowerCapped w q i` returns what `positivePower w q i`
returns. -/
theorem positivePowerCapped_ret (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    (positivePowerCapped w q i).ret = (positivePower w q i).ret := by
  have hg : ∀ j', (capWeights w q).get j' = min (w.get ((capEquiv w q).symm j')) q := fun j' => by
    rw [← get_capWeights, Equiv.apply_symm_apply]
  have key : (positivePower (capWeights w q) q (capEquiv w q i)).ret = true ↔
      (positivePower w q i).ret = true := by
    rw [positivePower_ret_iff_exists _ _ hq, positivePower_ret_iff_exists _ _ hq]
    constructor
    · rintro ⟨S', hiS', hS'⟩
      refine ⟨S'.map (capEquiv w q).symm.toEmbedding, ?_, ?_⟩
      · simpa [Equiv.symm_apply_eq] using hiS'
      · rw [swing_capped_iff, sum_map]
        simp only [hg, Equiv.symm_apply_apply] at hS'
        simpa only [Equiv.toEmbedding_apply] using hS'
    · rintro ⟨S, hiS, hS⟩
      refine ⟨S.map (capEquiv w q).toEmbedding, by simpa using hiS, ?_⟩
      rw [swing_capped_iff] at hS
      rw [sum_map]
      simpa only [Equiv.toEmbedding_apply, get_capWeights] using hS
  have hcap : (positivePowerCapped w q i).ret =
      (positivePower (capWeights w q) q (capEquiv w q i)).ret := by
    simp only [positivePowerCapped, TimeM.ret_bind, capWeightsTimed_ret, positivePower]
    rfl
  rw [hcap]
  cases h1 : (positivePower (capWeights w q) q (capEquiv w q i)).ret <;>
    cases h2 : (positivePower w q i).ret <;> simp_all

/-- **The capped procedure decides positive power.** For a positive quota `q`,
`positivePowerCapped w q i` returns `true` exactly when player `i` has positive Shapley–Shubik
power in the weighted voting game `[q; w]`. -/
theorem positivePowerCapped_ret_iff (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    (positivePowerCapped w q i).ret = true ↔ 0 < shapleyFormula (weightedGame w.get q hq) i := by
  rw [positivePowerCapped_ret w q hq, positivePower_ret_iff]

/-- **Exact counted events of the capped procedure**: `n` capping comparisons, `i + 1` countdown
steps, the subset-sum events on the other capped weights, and one addition and one comparison. -/
theorem positivePowerCapped_time (w : List ℕ) (q : ℕ) (i : Fin w.length) :
    (positivePowerCapped w q i).time = w.length + (i.val + 1) +
      (exactSubsetSum (otherWeights (capWeights w q) (capEquiv w q i)) (q - 1)).time + 2 := by
  have h := positivePower_time (capWeights w q) q (capEquiv w q i)
  simp only [positivePower] at h
  have hv : (capEquiv w q i).val = i.val := rfl
  rw [hv] at h
  simp only [positivePowerCapped, TimeM.time_bind, capWeightsTimed_time, capWeightsTimed_ret, h]
  omega

theorem le_of_mem_capWeights {w : List ℕ} {q x : ℕ} (hx : x ∈ capWeights w q) : x ≤ q := by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact min_le_right _ _

/-- **Every operand of the subset-sum phase is below `2 q`, for `q > 0`.** For a positive quota
`q`, write `xs` for the capped weights of the players other than `i` and `Lₖ` for the list of sums
the phase saves after `k` of them. Then every capped weight is at most `q`; for every
`k < |xs|`, every entry `z` of `Lₖ` and its shift `z + xs[k]` are below `2 q`; every entry of the
final list is below `q`; and the final sum `r + wᵢ'` of the computed maximum and `i`'s capped
weight is below `2 q`. -/
theorem capped_operands_lt (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    let xs := otherWeights (capWeights w q) (capEquiv w q i)
    (∀ x ∈ capWeights w q, x ≤ q) ∧
      (∀ k (hk : k < xs.length), ∀ z ∈ (exactSubsetSumSums (xs.take k) (q - 1)).ret,
        z < 2 * q ∧ z + xs[k] < 2 * q) ∧
      (∀ z ∈ (exactSubsetSumSums xs (q - 1)).ret, z < q) ∧
      (exactSubsetSum xs (q - 1)).ret + (capWeights w q).get (capEquiv w q i) < 2 * q := by
  intro xs
  have hxs : ∀ x ∈ xs, x ≤ q := fun x hx =>
    le_of_mem_capWeights ((otherWeights_sublist _ _).subset hx)
  refine ⟨fun x hx => le_of_mem_capWeights hx, ?_, ?_, ?_⟩
  · intro k hk z hz
    have hz' := ((exactSubsetSumSums_mem _ _ z).1 hz).1
    have hx := hxs _ (List.getElem_mem hk)
    omega
  · intro z hz
    have := ((exactSubsetSumSums_mem _ _ z).1 hz).1
    omega
  · have h1 := (exactSubsetSum_optimal xs (q - 1)).2.1
    have h2 := le_of_mem_capWeights (List.get_mem (capWeights w q) (capEquiv w q i))
    omega

/-- **The strict operand bound needs `q > 0`.** For the quota `0`, the saved sum `0` of the
subset-sum phase is not below `2 q`. -/
theorem not_capped_operands_lt_of_quota_zero (xs : List ℕ) :
    ∃ z ∈ (exactSubsetSumSums xs (0 - 1)).ret, ¬ z < 2 * 0 :=
  ⟨0, exactSubsetSumSums_zero_mem xs _, by decide⟩

/-- **Bit charge of the capped procedure** in the bit model of this file: each capping comparison
is assigned its operands' bit lengths, each countdown step `size n`, and every later counted
event, assignment events included, the fixed width `size (2 q)`. The three groups are exactly the
counted events of `positivePowerCapped_time`. -/
def bitCharge (w : List ℕ) (q : ℕ) (i : Fin w.length) : ℕ :=
  (w.map fun x => Nat.size x + Nat.size q).sum + (i.val + 1) * Nat.size w.length +
    ((exactSubsetSum (otherWeights (capWeights w q) (capEquiv w q i)) (q - 1)).time + 2) *
      Nat.size (2 * q)

/-- **Compositional bit-charge bound.** For `n` players and quota `q > 0`, the charge is at most
`∑ⱼ size wⱼ + n · size q + n · size n + (n + 3 + (7 n + 1) q) · size (2 q)`. -/
theorem bitCharge_le (w : List ℕ) (q : ℕ) (hq : 0 < q) (i : Fin w.length) :
    bitCharge w q i ≤ (w.map Nat.size).sum + w.length * Nat.size q +
      w.length * Nat.size w.length +
      (w.length + 3 + (7 * w.length + 1) * q) * Nat.size (2 * q) := by
  have hpre : (w.map fun x => Nat.size x + Nat.size q).sum =
      (w.map Nat.size).sum + w.length * Nat.size q := by
    rw [List.sum_map_add]
    simp [List.map_const', List.sum_replicate]
  have hi : i.val + 1 ≤ w.length := i.isLt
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
  unfold bitCharge
  rw [hpre]
  have h1 := Nat.mul_le_mul_right (Nat.size w.length) hi
  have h2 := Nat.mul_le_mul_right (Nat.size (2 * q)) hdp
  omega

end Cslib.Algorithms.Lean.CoalitionalGames
