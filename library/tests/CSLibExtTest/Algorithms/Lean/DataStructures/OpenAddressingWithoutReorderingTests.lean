/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressingWithoutReordering
import Mathlib.Tactic.NormNum

/-! # Tests for open-addressing insertion without reordering -/

namespace Cslib.Algorithms.Lean.OpenAddressing.WithoutReordering.Tests

open Cslib MeasureTheory

/-! ### Parameters -/

/-- Four slots and `δ = 1/4`: three keys, and one slot left free. -/
noncomputable abbrev params : Parameters where
  n := 4
  δ := 1 / 4
  freeSlots := 1
  δ_pos := by norm_num
  δ_lt_one := by norm_num
  δ_mul_n := by norm_num
  freeSlots_pos := Nat.one_pos

example : params.numKeys = 3 := rfl

example : 1 / (params.n : ℝ) ≤ params.δ := params.one_div_le_δ

/-! ### A greedy and a non-greedy algorithm -/

/-- Inspect the probes `p j, p (j + 1), …`, at most `fuel` of them, and return the index of the
first empty one, or the index after the last one inspected when none is empty. -/
def firstEmpty {K : Type} {n : ℕ} (p : ℕ → Fin n) : ℕ → ℕ → FreeM (SlotQuery K n) ℕ
  | j, 0 => pure j
  | j, fuel + 1 => do
      match ← FreeM.lift (SlotQuery.inspect (p j)) with
      | none => pure j
      | some _ => firstEmpty p (j + 1) fuel

/-- Greedy insertion: the first empty slot among the first `n` probes, with no memory. -/
def greedy (K : Type) (n : ℕ) : InsertionAlgorithm K n where
  Memory := Unit
  initial := ()
  program _ _ p := (fun j => (j, ())) <$> firstEmpty p 0 n

/-- Inspect the probes `p j, p (j + 1), …`, all `fuel` of them, and return the index of the last
empty one, or `best` when none is empty. -/
def lastEmpty {K : Type} {n : ℕ} (p : ℕ → Fin n) : ℕ → ℕ → ℕ → FreeM (SlotQuery K n) ℕ
  | _, 0, best => pure best
  | j, fuel + 1, best => do
      match ← FreeM.lift (SlotQuery.inspect (p j)) with
      | none => lastEmpty p (j + 1) fuel j
      | some _ => lastEmpty p (j + 1) fuel best

/-- A non-greedy insertion: the last empty slot among the first `n` probes, with no memory. -/
def lastFree (K : Type) (n : ℕ) : InsertionAlgorithm K n where
  Memory := Unit
  initial := ()
  program _ _ p := (fun j => (j, ())) <$> lastEmpty p 0 n 0

/-- Probe sequences into four slots: `3, 0, 1, 2, 3, …` for the key `30`, `2, 1, 2, 1, …` for the
key `40`, and `0, 1, 2, 3, 0, …` for every other key. -/
def probes (k j : ℕ) : Fin 4 :=
  if k = 30 then ⟨(3 + j) % 4, Nat.mod_lt _ (by decide)⟩
  else if k = 40 then (if j % 2 = 0 then 2 else 1)
  else ⟨j % 4, Nat.mod_lt _ (by decide)⟩

/-- The keys `10`, `20`, `30`, inserted in this order. -/
def keys : Fin 3 → ℕ := ![10, 20, 30]

/-- The keys `40`, `10`, `20`, inserted in this order. -/
def otherKeys : Fin 3 → ℕ := ![40, 10, 20]

/-! Greedy insertion of `10`, `20`, `30`: `20` finds the slot `0` taken and uses its second probe,
the slot `1`; `30` uses its first probe, the slot `3`. -/

example : (greedy ℕ 4).slotOf probes keys = ![0, 1, 3] := by decide

example : (greedy ℕ 4).insertionTime probes keys = ![1, 2, 1] := by decide

example : (greedy ℕ 4).probeComplexity probes keys 1 = 2 := by
  show Nat.find _ + 1 = _ + 1
  rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
  decide

example : (greedy ℕ 4).PlacesInFreeSlots probes keys := by
  unfold InsertionAlgorithm.PlacesInFreeSlots
  decide

example : ((greedy ℕ 4).tableAfter probes keys 3).slots.toList =
    [some (10, ()), some (20, ()), none, some (30, ())] := by
  decide

/-- One slot is left free, as `card_empty_tableAfter_numKeys` says. -/
example :
    Nat.card {s : Fin params.n //
      ((greedy ℕ 4).tableAfter probes keys params.numKeys).slots.get s = none} =
      params.freeSlots :=
  InsertionAlgorithm.card_empty_tableAfter_numKeys params (greedy ℕ 4) probes keys
    (by unfold InsertionAlgorithm.PlacesInFreeSlots; decide)

/-! Non-greedy insertion of `40`, `10`, `20`: `40` inspects its four probes, all empty, and takes
the last one, its fourth probe, the slot `1`; since its second probe already names the slot `1`,
its probe complexity is `2`, while its insertion time is `4`. -/

example : (lastFree ℕ 4).slotOf probes otherKeys = ![1, 3, 2] := by decide

example : (lastFree ℕ 4).insertionTime probes otherKeys = ![4, 4, 4] := by decide

example : (lastFree ℕ 4).probeComplexity probes otherKeys 0 = 2 := by
  show Nat.find _ + 1 = _ + 1
  rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
  decide

example : (lastFree ℕ 4).probeComplexity probes otherKeys 2 = 3 := by
  show Nat.find _ + 1 = _ + 1
  rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
  decide

example : (lastFree ℕ 4).PlacesInFreeSlots probes otherKeys := by
  unfold InsertionAlgorithm.PlacesInFreeSlots
  decide

/-- The key `40` stays in its slot, reached by its first two probes, as
`tableAfter_get_probeComplexity` says. -/
example : ((lastFree ℕ 4).tableAfter probes otherKeys 3).slots.get
    (probes 40 ((lastFree ℕ 4).probeComplexity probes otherKeys 0 - 1)) = some (40, ()) :=
  InsertionAlgorithm.tableAfter_get_probeComplexity _ _ _
    (by unfold InsertionAlgorithm.PlacesInFreeSlots; decide) 0 (by decide)

/-! ### Placement into empty slots holds only almost surely -/

/-- No insertion algorithm places every key into an empty slot for every probe function once
there are two keys: when every probe of every key is the slot `s`, the first two keys both go into
`s`. -/
theorem not_placesInFreeSlots_const {K : Type} {n m : ℕ} (𝒜 : InsertionAlgorithm K n)
    (s : Fin n) (x : Fin m → K) (hm : 2 ≤ m) : ¬ 𝒜.PlacesInFreeSlots (fun _ _ => s) x := by
  rw [InsertionAlgorithm.placesInFreeSlots_iff_injective]
  intro injective
  have equal := @injective ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
  simp at equal

/-- An insertion algorithm with a memory: it places the key `x i` into its probe slot `h (x i) i`,
counting the insertions in its memory, and inspects no slot. -/
def counter (K : Type) (n : ℕ) : InsertionAlgorithm K n where
  Memory := ℕ
  initial := 0
  program μ _ _ := pure (μ, μ + 1)

theorem counter_memoryAfter {K : Type} {n m : ℕ} (h : K → ℕ → Fin n) (x : Fin m → K) {k : ℕ}
    (hk : k ≤ m) : ((counter K n).memoryAfter h x k : ℕ) = k := by
  induction k with
  | zero => rfl
  | succ k inductionHypothesis =>
      rw [InsertionAlgorithm.memoryAfter_succ_of_lt _ h x (by omega)]
      exact congrArg Nat.succ (inductionHypothesis (by omega))

example {K : Type} {n m : ℕ} (h : K → ℕ → Fin n) (x : Fin m → K) (i : Fin m) :
    (counter K n).insertionTime h x i = 0 :=
  rfl

/-- The probe sequence `0, 1, 2, 3, 0, 1, …` of four slots. -/
def cyclic : ℕ → Fin 4 :=
  fun j => ⟨j % 4, Nat.mod_lt _ (by decide)⟩

/-- When every probe sequence is `cyclic`, `counter` places the three keys into the slots `0`, `1`
and `2`, so `(dirac cyclic, counter)` is an open-addressed hash table without reordering: with
three keys, the requirement of `HashTable` can hold almost surely, although
`not_placesInFreeSlots_const` shows it can fail for some probe functions. -/
noncomputable def cyclicTable : HashTable params ℕ where
  P := Measure.dirac cyclic
  algorithm := counter ℕ 4
  placesInFreeSlots x _ := by
    have each : ∀ i : Fin params.numKeys,
        ∀ᵐ h ∂(probeLaw ℕ (Measure.dirac cyclic)), h (x i) = cyclic := by
      intro i
      have law := Measure.infinitePi_map_eval (fun _ : ℕ => Measure.dirac cyclic) (x i)
      have atom : ∀ᵐ q ∂(Measure.dirac cyclic), q = cyclic :=
        (ae_dirac_iff (measurableSet_singleton cyclic)).mpr rfl
      rw [← law] at atom
      exact (ae_map_iff (measurable_pi_apply (x i)).aemeasurable
        (measurableSet_singleton cyclic)).mp atom
    filter_upwards [ae_all_iff.mpr each] with h same
    rw [InsertionAlgorithm.placesInFreeSlots_iff_injective]
    have slot : ∀ i, (counter ℕ 4).slotOf h x i = cyclic i := by
      intro i
      change h (x i) ((counter ℕ 4).memoryAfter h x i) = cyclic i
      rw [same i, counter_memoryAfter h x i.isLt.le]
    intro i j equal
    rw [slot, slot] at equal
    have values : (i : ℕ) % 4 = (j : ℕ) % 4 := congrArg Fin.val equal
    have hi := i.isLt
    have hj := j.isLt
    change (i : ℕ) < 3 at hi
    change (j : ℕ) < 3 at hj
    ext
    omega

example (T : HashTable params ℕ) : IsProbabilityMeasure T.P := inferInstance

example : cyclicTable.P = Measure.dirac cyclic := rfl

/-! ### Failure need not be a collision -/

/-- Attempt probe `i` on step `i`, signalling failure on the second attempt only. -/
noncomputable def stopSecond : FallibleHashTable params ℕ where
  P := Measure.dirac cyclic
  algorithm := counter ℕ 4
  failed μ := Nat.beq μ 2

private theorem first_success : stopSecond.SucceedsThrough (fun _ => cyclic) keys 1 := by
  unfold FallibleHashTable.SucceedsThrough
  decide

-- The second slot would be free, but the signal aborts the run, including longer prefixes.
example : (counter ℕ 4).PlacesInFreeSlots (fun _ => cyclic) keys := by
  unfold InsertionAlgorithm.PlacesInFreeSlots
  decide

example : stopSecond.tableAfter? (fun _ => cyclic) keys 3 = none := by
  apply stopSecond.tableAfter?_eq_none_of_failure (k := 2) _ (by decide)
  unfold FallibleHashTable.SucceedsThrough
  decide

-- Without a signal, two proposals of slot zero still cause failure at the second key.
example : ¬ cyclicTable.toFallible.SucceedsThrough (fun _ _ => 0) keys 2 := by
  unfold FallibleHashTable.SucceedsThrough
  decide

-- A successful lookup in a prefix does not require the next insertion to succeed.
example : (stopSecond.tableAfter? (fun _ => cyclic) keys 1).bind (fun t => t.slots.get
    (cyclic (stopSecond.algorithm.probeComplexity (fun _ => cyclic) keys 0 - 1))) =
      some (10, ()) :=
  stopSecond.tableAfter?_get_probeComplexity first_success (0 : Fin 3) (by decide)

example : cyclicTable.toFallible.FailureAtMost 0 := cyclicTable.toFallible_failureAtMost_zero

end Cslib.Algorithms.Lean.OpenAddressing.WithoutReordering.Tests
