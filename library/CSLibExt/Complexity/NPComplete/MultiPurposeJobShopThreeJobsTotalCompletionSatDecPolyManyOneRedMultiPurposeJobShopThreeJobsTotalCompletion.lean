/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# SAT reduces to three-job multipurpose job shop scheduling with total completion time

The reduction uses binary PARTITION. Two jobs run on separate fixed machines. Each item of
the partition occupies a gap between consecutive operations on one of those machines. A third
job carries the item operations and uses both machines in order at the end. The total completion
bound forces both fixed-machine jobs to receive the same load.

For the underlying hardness result, see Yu. N. Sotskov and N. V. Shakhlevich,
“NP-hardness of shop-scheduling problems with three jobs,” Discrete Applied Mathematics 59
(1995), 237–266).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible
  IsMPMJobShopSchedule MPMWellFormed)
open Partition (PartitionFeasible)
open Cslib.Complexity.Karp

private abbrev Task := ℕ × List ℕ

private def machine (b : Bool) : ℕ := if b then 2 else 1

private def offset (b : Bool) : ℕ := b.toNat

private def clearance (xs : List ℕ) : ℕ := 2 * xs.sum + 1

private def spacer (xs : List ℕ) : ℕ := 4 * (xs.length + 2) * clearance xs

private def period (xs : List ℕ) : ℕ := spacer xs + clearance xs

private def baseline (xs : List ℕ) : ℕ := (xs.length + 1) * period xs

private def budget (xs : List ℕ) : ℕ := 3 * baseline xs + 3 * xs.sum + 3

private def clock (xs : List ℕ) : List Task :=
  (xs.flatMap fun w => [(spacer xs, [3]), (2 * w, [1, 2])]) ++
    [(spacer xs, [3]), (1, [1]), (1, [2])]

private def track (xs : List ℕ) (b : Bool) : List Task :=
  List.replicate xs.length (period xs, [machine b]) ++ [(period xs + offset b, [machine b])]

private abbrev shop (xs : List ℕ) : MPMJobShopInstance :=
  (3, [clock xs, track xs false, track xs true], budget xs)

private theorem clock_length (xs : List ℕ) : (clock xs).length = 2 * xs.length + 3 := by
  have h (l : List ℕ) (d : ℕ) :
      (l.flatMap fun w => [(d, [3]), (2 * w, [1, 2])]).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        ih, Nat.mul_succ]
      omega
  simp [clock, h]

private theorem track_length (xs : List ℕ) (b : Bool) :
    (track xs b).length = xs.length + 1 := by
  simp [track]

private theorem clock_even (xs : List ℕ) {i : ℕ} (hi : i ≤ xs.length) :
    (clock xs)[2 * i]'(by rw [clock_length]; omega) = (spacer xs, [3]) := by
  have h (l : List ℕ) (d i : ℕ) (hi : i ≤ l.length) :
      ((l.flatMap fun w => [(d, [3]), (2 * w, [1, 2])]) ++
        [(d, [3]), (1, [1]), (1, [2])])[2 * i]? = some (d, [3]) := by
    induction l generalizing i with
    | nil =>
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      rfl
    | cons w l ih =>
      cases i with
      | zero => rfl
      | succ i =>
        have hidx : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
        rw [hidx]
        exact ih i (by simpa using hi)
  have he := h xs (spacer xs) i hi
  change (clock xs)[_]? = _ at he
  rw [List.getElem?_eq_getElem (by rw [clock_length]; omega)] at he
  exact Option.some.inj he

private theorem clock_item (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (clock xs)[2 * i + 1]'(by rw [clock_length]; omega) = (2 * xs[i], [1, 2]) := by
  have h (l : List ℕ) (d i : ℕ) (hi : i < l.length) :
      ((l.flatMap fun w => [(d, [3]), (2 * w, [1, 2])]) ++
        [(d, [3]), (1, [1]), (1, [2])])[2 * i + 1]? = some (2 * l[i], [1, 2]) := by
    induction l generalizing i with
    | nil => simp at hi
    | cons w l ih =>
      cases i with
      | zero => rfl
      | succ i =>
        have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 := by omega
        rw [hidx]
        exact ih i (by simpa using hi)
  have he := h xs (spacer xs) i hi
  change (clock xs)[_]? = _ at he
  rw [List.getElem?_eq_getElem (by rw [clock_length]; omega)] at he
  exact Option.some.inj he

private theorem clock_terminal (xs : List ℕ) (b : Bool) :
    (clock xs)[2 * xs.length + 1 + offset b]'(by
      rw [clock_length]; cases b <;> simp [offset]) = (1, [machine b]) := by
  have h (l : List ℕ) (d : ℕ) :
      ((l.flatMap fun w => [(d, [3]), (2 * w, [1, 2])]) ++
        [(d, [3]), (1, [1]), (1, [2])])[2 * l.length + 1 + offset b]? =
          some (1, [machine b]) := by
    induction l with
    | nil => cases b <;> rfl
    | cons w l ih =>
      have hidx : 2 * (w :: l).length + 1 + offset b =
          (2 * l.length + 1 + offset b) + 1 + 1 := by simp; omega
      rw [hidx]
      exact ih
  have he := h xs (spacer xs)
  change (clock xs)[_]? = _ at he
  rw [List.getElem?_eq_getElem (by rw [clock_length]; cases b <;> simp [offset])] at he
  exact Option.some.inj he

private theorem track_task (xs : List ℕ) (b : Bool) {i : ℕ} (hi : i ≤ xs.length) :
    (track xs b)[i]'(by rw [track_length]; omega) =
      (period xs + if i = xs.length then offset b else 0, [machine b]) := by
  by_cases h : i < xs.length
  · unfold track
    rw [List.getElem_append_left (by simpa using h)]
    simp [h.ne]
  · have he : i = xs.length := by omega
    subst i
    simp [track, List.getElem_append_right]

private theorem formed (xs : List ℕ) : WellFormed (shop xs) := by
  have clock_mem {t : Task} (ht : t ∈ clock xs) :
      t.2 ≠ [] ∧ ∀ m ∈ t.2, 1 ≤ m ∧ m ≤ 3 := by
    simp only [clock, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    obtain ⟨w, _, rfl | rfl⟩ | (rfl | rfl | rfl) := ht <;>
      simp only <;> decide
  have track_mem (b : Bool) {t : Task} (ht : t ∈ track xs b) :
      t.2 ≠ [] ∧ ∀ m ∈ t.2, 1 ≤ m ∧ m ≤ 3 := by
    rw [track, List.mem_append] at ht
    rcases ht with h | h
    · obtain rfl := List.eq_of_mem_replicate h
      cases b <;> simp only <;> decide
    · obtain rfl : t = (period xs + offset b, [machine b]) := by simpa using h
      cases b <;> simp only <;> decide
  have cn : clock xs ≠ [] := by
    intro h
    simpa [h] using clock_length xs
  have tn (b : Bool) : track xs b ≠ [] := by
    intro h
    simpa [h] using track_length xs b
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, rfl⟩
  · simp [cn, tn]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) _ ht
    · exact (clock_mem ht).1
    · exact (track_mem false ht).1
    · exact (track_mem true ht).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) _ ht
    · exact (clock_mem ht).2
    · exact (track_mem false ht).2
    · exact (track_mem true ht).2

/-! ### Loads and timing inequalities -/

private def load (xs : List ℕ) (a : ℕ → Bool) (b : Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if a j = b then 2 * xs[j]! else 0

private theorem load_step (xs : List ℕ) (a : ℕ → Bool) (b : Bool) (i : ℕ) :
    load xs a b (i + 1) = load xs a b i + (if a i = b then 2 * xs[i]! else 0) := by
  simp [load, Finset.sum_range_succ]

private theorem load_mono (xs : List ℕ) (a : ℕ → Bool) (b : Bool) :
    Monotone (load xs a b) :=
  monotone_nat_of_le_succ fun i => by rw [load_step]; omega

private theorem load_cons (x : ℕ) (xs : List ℕ) (a : ℕ → Bool) (b : Bool) (i : ℕ) :
    load (x :: xs) a b (i + 1) =
      (if a 0 = b then 2 * x else 0) + load xs (fun j => a (j + 1)) b i := by
  unfold load
  rw [Finset.sum_range_succ']
  simp [Nat.add_comm]

private theorem loads_total (xs : List ℕ) (a : ℕ → Bool) :
    load xs a false xs.length + load xs a true xs.length = 2 * xs.sum := by
  induction xs generalizing a with
  | nil => simp [load]
  | cons x xs ih =>
    simp only [List.length_cons, load_cons, List.sum_cons]
    specialize ih (fun j => a (j + 1))
    cases h : a 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> omega

private theorem choice_sublist (xs : List ℕ) (a : ℕ → Bool) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ load xs a true xs.length = 2 * ys.sum := by
  induction xs generalizing a with
  | nil => exact ⟨[], .slnil, by simp [load]⟩
  | cons x xs ih =>
    obtain ⟨ys, hy, he⟩ := ih (fun j => a (j + 1))
    cases h : a 0
    · exact ⟨ys, hy.cons _, by simp [load_cons, h, he]⟩
    · exact ⟨x :: ys, hy.cons_cons _, by simp [load_cons, h, he, Nat.mul_add]⟩

private theorem sublist_choice {ys xs : List ℕ} (h : ys.Sublist xs) :
    ∃ a, load xs a true xs.length = 2 * ys.sum := by
  induction h with
  | slnil => exact ⟨fun _ => true, by simp [load]⟩
  | cons x _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨fun i => Nat.casesOn i false a, by simp [load_cons, ha]⟩
  | cons_cons x _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨fun i => Nat.casesOn i true a, by simp [load_cons, ha, Nat.mul_add]⟩

private theorem accumulate {n d : ℕ} {t : ℕ → ℕ}
    (step : ∀ i < n, t i + d ≤ t (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    t i + (j - i) * d ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have he : j + 1 - i = (j - i) + 1 := by omega
    rw [he, Nat.add_mul]
    have := step j (by omega)
    have := ih (by omega)
    omega

private def Apart (x p y q : ℕ) : Prop := x + p ≤ y ∨ y + q ≤ x

private theorem Apart.symm {x p y q : ℕ} : Apart x p y q → Apart y q x p := Or.symm

private def trackEnd (xs : List ℕ) (v : Bool → ℕ → ℕ) (b : Bool) : ℕ :=
  v b xs.length + period xs + offset b

private structure Timings (xs : List ℕ) where
  choice : ℕ → Bool
  item : ℕ → ℕ
  trackStart : Bool → ℕ → ℕ
  lastStart : ℕ
  first : spacer xs ≤ item 0
  next : ∀ i < xs.length, item i + 2 * xs[i]! + spacer xs ≤ item (i + 1)
  last : item xs.length + 1 ≤ lastStart
  trackNext : ∀ b i, i < xs.length → trackStart b i + period xs ≤ trackStart b (i + 1)
  itemApart : ∀ i j, i < xs.length → j ≤ xs.length → 0 < xs[i]! →
    Apart (item i) (2 * xs[i]!) (trackStart (choice i) j)
      (period xs + if j = xs.length then offset (choice i) else 0)
  endApart : ∀ b j, j ≤ xs.length →
    Apart (if b then lastStart else item xs.length) 1 (trackStart b j)
      (period xs + if j = xs.length then offset b else 0)
  cost : lastStart + 1 + trackEnd xs trackStart false + trackEnd xs trackStart true ≤ budget xs

private theorem Timings.partition {xs : List ℕ} (r : Timings xs) : PartitionFeasible xs := by
  let n := xs.length
  let S := xs.sum
  let d := spacer xs
  let L := period xs
  let B := baseline xs
  let D := (n + 1) * clearance xs
  let u := r.item
  let v := r.trackStart
  let z := r.lastStart
  let E := trackEnd xs v
  have hBL : B = (n + 1) * L := rfl
  have hBD : B = (n + 1) * d + D := by simp [B, baseline, period, d, D, n, Nat.mul_add]
  have hlarge : 2 * D + 3 * S + 1 < L := by
    have he : L = 4 * D + 5 * clearance xs := by
      dsimp [L, period, spacer, D, n]
      ring
    rw [he]
    simp [clearance, S]
    omega
  have hstep : ∀ i < n, u i + d ≤ u (i + 1) := fun i hi => by
    have h := r.next i hi
    dsimp only [u, d]
    omega
  have ulo (i : ℕ) (hi : i ≤ n) : (i + 1) * d ≤ u i := by
    have := accumulate hstep (Nat.zero_le i) hi
    have h : d ≤ u 0 := r.first
    simp only [Nat.sub_zero] at this
    rw [Nat.add_mul]
    omega
  have vlo (b : Bool) (i : ℕ) (hi : i ≤ n) : i * L ≤ v b i := by
    have := accumulate (r.trackNext b) (Nat.zero_le i) hi
    simpa only [Nat.sub_zero] using (Nat.le_add_left _ _).trans this
  have hE (b : Bool) : E b = v b n + L + offset b := rfl
  have elo (b : Bool) : B + offset b ≤ E b := by
    have := vlo b n le_rfl
    rw [hE, hBL, Nat.add_mul]
    omega
  have hu := ulo n le_rfl
  have hz : u n + 1 ≤ z := r.last
  have hc : z + 1 + E false + E true ≤ 3 * B + 3 * S + 3 := r.cost
  have e0 := elo false
  have e1 := elo true
  change B + 0 ≤ E false at e0
  change B + 1 ≤ E true at e1
  have eu (b : Bool) : E b ≤ B + offset b + D + 3 * S := by
    cases b
    · change E false ≤ B + 0 + D + 3 * S
      omega
    · change E true ≤ B + 1 + D + 3 * S
      omega
  have vhi (b : Bool) (i : ℕ) (hi : i ≤ n) : v b i ≤ i * L + D + 3 * S := by
    have h : v b i + (n - i) * L ≤ v b n := accumulate (r.trackNext b) hi (le_refl n)
    have hn : (n + 1) * L = i * L + (n - i) * L + L := by
      have hn : n + 1 = i + (n - i) + 1 := by omega
      conv_lhs => rw [hn, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have := eu b
    rw [hE] at this
    omega
  have uhi (i : ℕ) (hi : i ≤ n) : u i ≤ (i + 1) * L + D + 3 * S := by
    have h := accumulate hstep hi (le_refl n)
    have hn : B = (i + 1) * d + (n - i) * d + D := by
      rw [hBD, ← Nat.add_mul]
      congr 2
      omega
    have hm := Nat.mul_le_mul_left (i + 1) (Nat.le_add_right d (clearance xs))
    change (i + 1) * d ≤ (i + 1) * L at hm
    omega
  -- The budget limits waiting to less than one period, which fixes the gap for each item.
  have afterLeft (i : ℕ) (hi : i ≤ n) (b : Bool) : v b i < u i := by
    have h := ulo i hi
    have h' := vhi b i hi
    have hm := Nat.mul_le_mul_right (clearance xs) (Nat.succ_le_succ hi)
    change (i + 1) * clearance xs ≤ D at hm
    have he : (i + 1) * d + (i + 1) * clearance xs = i * L + L := by
      rw [← Nat.mul_add]
      change (i + 1) * L = _
      rw [Nat.add_mul]
      simp
    omega
  have beforeRight (i : ℕ) (hi : i < n) (b : Bool) : u i < v b (i + 1) + L := by
    have := uhi i hi.le
    have := vlo b (i + 1) (by omega)
    omega
  have gaps (b : Bool) (i : ℕ) (hi : i < n) :
      v b i + L + (if r.choice i = b then 2 * xs[i]! else 0) ≤ v b (i + 1) := by
    by_cases hb : r.choice i = b
    · rw [ite_eq_left hb]
      by_cases hw : 0 < xs[i]!
      · have hl := r.itemApart i i hi hi.le hw
        have hr := r.itemApart i (i + 1) hi (by omega) hw
        rw [hb, ite_eq_right hi.ne, Nat.add_zero] at hl
        rw [hb] at hr
        have ha := afterLeft i hi.le b
        have hb := beforeRight i hi b
        unfold Apart at hl hr
        dsimp only [u, v, L] at *
        omega
      · have h : v b i + L ≤ v b (i + 1) := r.trackNext b i hi
        omega
    · simpa [hb] using r.trackNext b i hi
  have accounted (b : Bool) (i : ℕ) (hi : i ≤ n) :
      i * L + load xs r.choice b i ≤ v b i := by
    induction i with
    | zero => simp [load]
    | succ i ih =>
      have h := ih (by omega)
      have hg := gaps b i (by omega)
      rw [load_step, Nat.succ_mul]
      omega
  have loaded (b : Bool) : B + offset b + load xs r.choice b n ≤ E b := by
    rw [hE, hBL, Nat.add_mul]
    have := accounted b n le_rfl
    omega
  have ends (b : Bool) : E b ≤ if b then z else u n := by
    have h := r.endApart b n le_rfl
    change Apart (if b then z else u n) 1 (v b n)
      (L + if n = xs.length then offset b else 0) at h
    rw [ite_eq_left (rfl : n = xs.length)] at h
    have ha := afterLeft n le_rfl b
    have hlt : v b n < if b then z else u n := by
      cases b
      · exact ha
      · change v true n < z
        exact ha.trans_le (by omega)
    rw [hE]
    unfold Apart at h
    simpa only [Nat.add_assoc] using h.resolve_left (by omega)
  have h0 := loaded false
  have h1 := loaded true
  have hf := ends false
  have ht := ends true
  simp only [offset, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h0 h1
  simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
  have htot : load xs r.choice false n + load xs r.choice true n = 2 * S :=
    loads_total xs r.choice
  -- The last clock operation waits for both fixed jobs, with the extra unit on the
  -- second track accounting for the first terminal operation.
  have he : load xs r.choice true n = S := by omega
  obtain ⟨ys, hy, hsum⟩ := choice_sublist xs r.choice
  change load xs r.choice true n = 2 * ys.sum at hsum
  exact ⟨ys, hy, by omega⟩

private theorem within_gap {n L : ℕ} {v : ℕ → ℕ}
    (step : ∀ i < n, v i + L ≤ v (i + 1)) {i j x w e : ℕ}
    (hi : i < n) (hj : j ≤ n) (hleft : v i + L ≤ x) (hright : x + w ≤ v (i + 1)) :
    Apart x w (v j) (L + if j = n then e else 0) := by
  rcases le_or_gt j i with h | h
  · right
    rw [ite_eq_right (by omega), Nat.add_zero]
    have := accumulate step h hi.le
    omega
  · left
    have := accumulate step (show i + 1 ≤ j by omega) hj
    omega

private theorem Timings.of_partition {xs : List ℕ} (h : PartitionFeasible xs) :
    Nonempty (Timings xs) := by
  obtain ⟨ys, hy, he⟩ := h
  obtain ⟨a, ha⟩ := sublist_choice hy
  let n := xs.length
  let L := period xs
  let B := baseline xs
  let P := load xs a
  have hp (b : Bool) : P b n = xs.sum := by
    have := loads_total xs a
    cases b <;> dsimp [P, n] <;> omega
  have hbound (b : Bool) (i : ℕ) (hi : i ≤ n) : P b i ≤ 2 * xs.sum := by
    calc
      P b i ≤ P b n := load_mono xs a b hi
      _ ≤ 2 * xs.sum := by rw [hp]; omega
  let v := fun b i => i * L + P b i
  let u := fun i => (i + 1) * L + if i = n then xs.sum else P (a i) i
  let z := B + xs.sum + 1
  have hg : 2 * xs.sum + spacer xs ≤ L := by simp [L, period, clearance]; omega
  have hgap (b : Bool) (i : ℕ) :
      v b (i + 1) = v b i + L + if a i = b then 2 * xs[i]! else 0 := by
    simp only [v, P, load_step, Nat.add_mul, Nat.one_mul]
    omega
  have hu (i : ℕ) (hi : i < n) : u i = (i + 1) * L + P (a i) i := by simp [u, hi.ne]
  have hu' : u n = B + xs.sum := by simp [u, B, baseline, n, L]
  have hend (b : Bool) : trackEnd xs v b = B + xs.sum + offset b := by
    change n * L + P b n + L + offset b = _
    rw [hp]
    dsimp [B, baseline]
    change _ = (n + 1) * L + xs.sum + offset b
    rw [Nat.add_mul]
    omega
  have htrack (b : Bool) (i : ℕ) (_ : i < n) : v b i + L ≤ v b (i + 1) := by
    rw [hgap]
    omega
  refine ⟨⟨a, u, v, z, ?_, ?_, ?_, htrack, ?_, ?_, ?_⟩⟩
  · dsimp only [u]
    omega
  · intro i hi
    have hs := hbound (a i) (i + 1) (by omega)
    have hPi : P (a i) (i + 1) = P (a i) i + 2 * xs[i]! := by simp [P, load_step]
    rw [hu i hi]
    simp only [u, Nat.add_mul, Nat.one_mul]
    omega
  · change u n + 1 ≤ z
    rw [hu']
  · intro i j hi hj _
    apply within_gap (htrack (a i)) hi hj
    · rw [hu i hi]
      dsimp only [v]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [hu i hi, hgap, ite_eq_left rfl]
      dsimp only [v]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · intro b j hj
    right
    have h : v b j + (n - j) * L ≤ v b n := accumulate (htrack b) hj (le_refl n)
    have hv : v b j + (L + if j = n then offset b else 0) ≤ trackEnd xs v b := by
      change _ ≤ v b n + L + offset b
      split <;> omega
    rw [hend] at hv
    cases b
    · change v false j + (L + if j = n then offset false else 0) ≤ u n
      rw [hu']
      exact hv
    · change v true j + (L + if j = n then offset true else 0) ≤ z
      exact hv
  · rw [hend, hend]
    simp only [budget, z, offset, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    change B + xs.sum + 1 + 1 + (B + xs.sum) + (B + xs.sum + 1) ≤ 3 * B + 3 * xs.sum + 3
    omega

/-! ### Connecting the timings to the job-shop encoding -/

private abbrev job (xs : List ℕ) (j : Fin 3) : List Task := (shop xs).2.1.get j

private abbrev size (xs : List ℕ) (j : Fin 3) : ℕ := (job xs j).length

private abbrev task (xs : List ℕ) (j : Fin 3) (k : ℕ) : Task :=
  ((job xs j)[k]?).getD (0, [])

private def trackJob (b : Bool) : Fin 3 := if b then 2 else 1

private theorem track_job (xs : List ℕ) (b : Bool) : job xs (trackJob b) = track xs b := by
  cases b <;> rfl

private theorem size_track (xs : List ℕ) (b : Bool) : size xs (trackJob b) = xs.length + 1 :=
  (congrArg List.length (track_job xs b)).trans (track_length xs b)

private theorem task_track (xs : List ℕ) (b : Bool) {i : ℕ} (hi : i ≤ xs.length) :
    task xs (trackJob b) i =
      (period xs + if i = xs.length then offset b else 0, [machine b]) := by
  change ((job xs (trackJob b))[i]?).getD _ = _
  rw [track_job, List.getElem?_eq_getElem (by rw [track_length]; omega)]
  exact track_task xs b hi

private theorem task_even (xs : List ℕ) {i : ℕ} (hi : i ≤ xs.length) :
    task xs 0 (2 * i) = (spacer xs, [3]) := by
  change ((clock xs)[2 * i]?).getD _ = _
  rw [List.getElem?_eq_getElem (by rw [clock_length]; omega)]
  exact clock_even xs hi

private theorem task_item (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    task xs 0 (2 * i + 1) = (2 * xs[i]!, [1, 2]) := by
  change ((clock xs)[2 * i + 1]?).getD _ = _
  rw [List.getElem?_eq_getElem (by rw [clock_length]; omega), getElem!_pos xs i hi]
  exact clock_item xs hi

private theorem task_terminal (xs : List ℕ) (b : Bool) :
    task xs 0 (2 * xs.length + 1 + offset b) = (1, [machine b]) := by
  change ((clock xs)[2 * xs.length + 1 + offset b]?).getD _ = _
  rw [List.getElem?_eq_getElem (by rw [clock_length]; cases b <;> simp [offset])]
  exact clock_terminal xs b

private structure Indexed (xs : List ℕ) where
  m : Fin 3 → ℕ → ℕ
  t : Fin 3 → ℕ → ℕ
  eligible : ∀ j k, k < size xs j → m j k ∈ (task xs j k).2
  chain : ∀ j k, k + 1 < size xs j → t j k + (task xs j k).1 ≤ t j (k + 1)
  apart : ∀ j k j' k', k < size xs j → k' < size xs j' → (j ≠ j' ∨ k ≠ k') →
    m j k = m j' k' → 0 < (task xs j k).1 → 0 < (task xs j' k').1 →
    Apart (t j k) (task xs j k).1 (t j' k') (task xs j' k').1
  total : (∑ j : Fin 3, (t j (size xs j - 1) + (task xs j (size xs j - 1)).1)) ≤ budget xs

private theorem size_pos (xs : List ℕ) (j : Fin 3) : 0 < size xs j := by
  fin_cases j
  · change 0 < (clock xs).length
    rw [clock_length]; omega
  · change 0 < size xs (trackJob false)
    rw [size_track]
    omega
  · change 0 < size xs (trackJob true)
    rw [size_track]
    omega

private theorem indexed_iff (xs : List ℕ) :
    MultiPurposeJobShopThreeJobsTotalCompletionFeasible (shop xs) ↔ Nonempty (Indexed xs) := by
  have atTask (j : Fin 3) (k : ℕ) (hk : k < size xs j) :
      task xs j k = (job xs j).get ⟨k, hk⟩ := by
    change ((job xs j)[k]?).getD _ = _
    rw [List.getElem?_eq_getElem hk]
    rfl
  constructor
  · rintro ⟨a, s, ⟨ha, hd, hc⟩, C, hC, hsum⟩
    let extend (f : Operation (shop xs) → ℕ) (j : Fin 3) (k : ℕ) :=
      if h : k < size xs j then f ⟨j, ⟨k, h⟩⟩ else 0
    have he (f : Operation (shop xs) → ℕ) (j : Fin 3) (k : ℕ) (h : k < size xs j) :
        extend f j k = f ⟨j, ⟨k, h⟩⟩ := dite_eq_left h
    refine ⟨⟨extend a, extend s, ?_, ?_, ?_, ?_⟩⟩
    · intro j k hk
      rw [he _ _ _ hk, atTask _ _ hk]
      exact ha ⟨j, ⟨k, hk⟩⟩
    · intro j k hk
      have hk' : k < size xs j := by omega
      rw [he _ _ _ hk', he _ _ _ hk, atTask _ _ hk']
      exact hc j ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl
    · intro j k j' k' hk hk' hne
      rw [he _ _ _ hk, he _ _ _ hk', he _ _ _ hk, he _ _ _ hk',
        atTask _ _ hk, atTask _ _ hk']
      apply hd
      intro h
      rcases hne with hne | hne
      · exact hne (congrArg Sigma.fst h)
      · exact hne (congrArg (fun z : Operation (shop xs) => z.2.val) h)
    · change (∑ j : Fin 3, C j) ≤ budget xs at hsum
      refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans hsum
      have h := size_pos xs j
      have hk : size xs j - 1 < size xs j := by omega
      rw [he _ _ _ hk, atTask _ _ hk]
      exact (hC j ⟨_, hk⟩ (by change size xs j - 1 + 1 = size xs j; omega)).symm
  · rintro ⟨r⟩
    refine ⟨fun x => r.m x.1 x.2, fun x => r.t x.1 x.2, ⟨?_, ?_, ?_⟩,
      fun j => r.t j (size xs j - 1) + (task xs j (size xs j - 1)).1, ?_, r.total⟩
    · rintro ⟨j, k⟩
      simpa only [atTask _ _ k.isLt, eligible] using r.eligible j k k.isLt
    · rintro ⟨j, k⟩ ⟨j', k'⟩ hn
      have hd : j ≠ j' ∨ k.val ≠ k'.val := by
        by_contra! h
        obtain ⟨rfl, h⟩ := h
        exact hn (by rw [Fin.ext h])
      simpa only [atTask _ _ k.isLt, atTask _ _ k'.isLt, opLength, Apart] using
        r.apart j k j' k' k.isLt k'.isLt hd
    · intro j k k' h
      have h' : k.val + 1 < size xs j := h ▸ k'.isLt
      simpa only [atTask _ _ k.isLt, ← h, opLength] using r.chain j k h'
    · intro j k hk
      have h : size xs j - 1 = k.val := by change k.val + 1 = size xs j at hk; omega
      change r.t j (size xs j - 1) + (task xs j (size xs j - 1)).1 =
        r.t j k + opLength (shop xs) ⟨j, k⟩
      rw [h, atTask _ _ k.isLt]
      rfl

private theorem clock_indices (xs : List ℕ) {k : ℕ} (hk : k < size xs 0) :
    (∃ i ≤ xs.length, k = 2 * i) ∨
      (∃ i < xs.length, k = 2 * i + 1) ∨
      (∃ b : Bool, k = 2 * xs.length + 1 + offset b) := by
  change k < (clock xs).length at hk
  rw [clock_length] at hk
  by_cases h : k % 2 = 0
  · by_cases he : k = 2 * xs.length + 2
    · exact Or.inr (Or.inr ⟨true, by simpa [offset] using he⟩)
    · exact Or.inl ⟨k / 2, by omega, by omega⟩
  · right
    by_cases h' : k / 2 < xs.length
    · exact Or.inl ⟨k / 2, h', by omega⟩
    · exact Or.inr ⟨false, by change k = 2 * xs.length + 1 + 0; omega⟩

private theorem clock_size (xs : List ℕ) : size xs 0 = 2 * xs.length + 3 :=
  clock_length xs

private theorem trackJob_ne (b : Bool) : (0 : Fin 3) ≠ trackJob b := by
  cases b <;> decide

private theorem clock_slot (xs : List ℕ) (b : Bool) :
    2 * xs.length + 1 + offset b < size xs 0 := by
  rw [clock_size]
  cases b <;> simp [offset]

private def Indexed.toTimings {xs : List ℕ} (r : Indexed xs) : Timings xs := by
  let a := fun i => decide (r.m 0 (2 * i + 1) = 2)
  let u := fun i => r.t 0 (2 * i + 1)
  let v := fun b i => r.t (trackJob b) i
  let z := r.t 0 (2 * xs.length + 2)
  have hm (i : ℕ) (hi : i < xs.length) : r.m 0 (2 * i + 1) = machine (a i) := by
    have h := r.eligible 0 (2 * i + 1) (by rw [clock_size]; omega)
    rw [task_item xs hi] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> simp [a, machine, h]
  have mt (b : Bool) (i : ℕ) (hi : i ≤ xs.length) : r.m (trackJob b) i = machine b := by
    have h := r.eligible (trackJob b) i (by rw [size_track]; omega)
    simpa [task_track xs b hi] using h
  refine ⟨a, u, v, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := r.chain 0 0 (by rw [clock_size]; omega)
    rw [show task xs 0 0 = (spacer xs, [3]) from task_even xs (Nat.zero_le _)] at h
    dsimp [u] at *
    omega
  · intro i hi
    have h := r.chain 0 (2 * i + 1) (by rw [clock_size]; omega)
    have h' := r.chain 0 (2 * (i + 1)) (by rw [clock_size]; omega)
    rw [task_item xs hi, show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at h
    rw [task_even xs (by omega : i + 1 ≤ xs.length)] at h'
    dsimp [u] at *
    omega
  · have h := r.chain 0 (2 * xs.length + 1) (by rw [clock_size]; omega)
    rw [show task xs 0 (2 * xs.length + 1) = (1, [1]) from task_terminal xs false] at h
    exact h
  · intro b i hi
    have h := r.chain (trackJob b) i (by rw [size_track]; omega)
    simpa [task_track xs b hi.le, hi.ne, v] using h
  · intro i j hi hj hp
    have h := r.apart 0 (2 * i + 1) (trackJob (a i)) j (by rw [clock_size]; omega)
      (by rw [size_track]; omega) (Or.inl (trackJob_ne _)) ((hm i hi).trans (mt _ j hj).symm)
    rw [task_item xs hi, task_track xs (a i) hj] at h
    exact h (by omega) (by
      have hc : 0 < clearance xs := by simp [clearance]
      simp only [period]
      omega)
  · intro b j hj
    have ht := r.eligible 0 (2 * xs.length + 1 + offset b) (clock_slot xs b)
    rw [task_terminal] at ht
    have h := r.apart 0 (2 * xs.length + 1 + offset b) (trackJob b) j
      (clock_slot xs b) (by rw [size_track]; omega) (Or.inl (trackJob_ne b))
      ((List.mem_singleton.mp ht).trans (mt b j hj).symm)
    rw [task_terminal, task_track xs b hj] at h
    have hL : 0 < period xs := by simp [period, clearance]
    specialize h (Nat.zero_lt_succ _) (by omega)
    cases b <;> simpa [u, v, z, offset] using h
  · have h := r.total
    rw [Fin.sum_univ_three] at h
    have h0 : size xs 0 - 1 = 2 * xs.length + 2 := by rw [clock_size]; omega
    have h1 : size xs (trackJob false) - 1 = xs.length := by rw [size_track]; omega
    have h2 : size xs (trackJob true) - 1 = xs.length := by rw [size_track]; omega
    change r.t 0 (size xs 0 - 1) + (task xs 0 (size xs 0 - 1)).1 +
        (r.t (trackJob false) (size xs (trackJob false) - 1) +
          (task xs (trackJob false) (size xs (trackJob false) - 1)).1) +
        (r.t (trackJob true) (size xs (trackJob true) - 1) +
          (task xs (trackJob true) (size xs (trackJob true) - 1)).1) ≤ _ at h
    rw [h0, h1, h2, task_track xs false le_rfl, task_track xs true le_rfl,
      show task xs 0 (2 * xs.length + 2) = (1, [2]) from task_terminal xs true] at h
    simpa [z, trackEnd, v, offset, Nat.add_assoc] using h

private def clockMachine {xs : List ℕ} (r : Timings xs) (k : ℕ) : ℕ :=
  if k = 2 * xs.length + 2 then 2
  else if k % 2 = 0 then 3
  else if k / 2 = xs.length then 1
  else machine (r.choice (k / 2))

private def clockStart {xs : List ℕ} (r : Timings xs) (k : ℕ) : ℕ :=
  if k = 2 * xs.length + 2 then r.lastStart
  else if k % 2 = 0 then r.item (k / 2) - spacer xs
  else r.item (k / 2)

private theorem clock_vars {xs : List ℕ} (r : Timings xs) (i : ℕ) (hi : i ≤ xs.length) :
    clockMachine r (2 * i) = 3 ∧ clockStart r (2 * i) = r.item i - spacer xs := by
  have h : 2 * i ≠ 2 * xs.length + 2 := by omega
  have hmod : 2 * i % 2 = 0 := by omega
  have hdiv : 2 * i / 2 = i := by omega
  simp [clockMachine, clockStart, h, hmod, hdiv]

private theorem item_vars {xs : List ℕ} (r : Timings xs) (i : ℕ) (hi : i < xs.length) :
    clockMachine r (2 * i + 1) = machine (r.choice i) ∧
      clockStart r (2 * i + 1) = r.item i := by
  have h : 2 * i + 1 ≠ 2 * xs.length + 2 := by omega
  have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp only [clockMachine, clockStart, ite_eq_right h, ite_eq_right hmod, hdiv,
    ite_eq_right hi.ne, and_self]

private theorem terminal_vars {xs : List ℕ} (r : Timings xs) (b : Bool) :
    clockMachine r (2 * xs.length + 1 + offset b) = machine b ∧
      clockStart r (2 * xs.length + 1 + offset b) =
        if b then r.lastStart else r.item xs.length := by
  have h : 2 * xs.length + 1 ≠ 2 * xs.length + 2 := by omega
  have hmod : (2 * xs.length + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * xs.length + 1) / 2 = xs.length := by omega
  cases b <;> simp [clockMachine, clockStart, offset, machine, hdiv]

private theorem chain_separated {p t : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, i + 1 < n → t i + p i ≤ t (i + 1))
    {i j : ℕ} (hij : i < j) (hj : j < n) : t i + p i ≤ t j := by
  have h' : ∀ k < n - 1, t k + 0 ≤ t (k + 1) := by
    intro k hk
    have := h k (by omega)
    omega
  have := accumulate h' (show i + 1 ≤ j by omega) (show j ≤ n - 1 by omega)
  have := h i (by omega)
  omega

private def Timings.toIndexed {xs : List ℕ} (r : Timings xs) : Indexed xs := by
  let m := fun (j : Fin 3) k => if j = 0 then clockMachine r k else machine (decide (j = 2))
  let t := fun (j : Fin 3) k => if j = 0 then clockStart r k else r.trackStart (decide (j = 2)) k
  have tr (b : Bool) (k : ℕ) :
      m (trackJob b) k = machine b ∧ t (trackJob b) k = r.trackStart b k := by
    cases b <;> exact ⟨rfl, rfl⟩
  have cm (k : ℕ) : m 0 k = clockMachine r k := ite_eq_left rfl
  have ct (k : ℕ) : t 0 k = clockStart r k := ite_eq_left rfl
  have jobs (j : Fin 3) : j = 0 ∨ ∃ b, j = trackJob b := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨false, rfl⟩
    · exact Or.inr ⟨true, rfl⟩
  have hb (j : ℕ) (hj : j ≤ xs.length) : spacer xs ≤ r.item j := by
    have hstep : ∀ i < xs.length, r.item i + 0 ≤ r.item (i + 1) := fun i hi => by
      have := r.next i hi
      omega
    have h := accumulate hstep (Nat.zero_le j) hj
    have := r.first
    omega
  have ch (j : Fin 3) (k : ℕ) (hk : k + 1 < size xs j) :
      t j k + (task xs j k).1 ≤ t j (k + 1) := by
    rcases jobs j with rfl | ⟨b, rfl⟩
    · rw [ct, ct]
      rcases clock_indices xs (by omega : k < size xs 0) with
        ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨b, rfl⟩
      · rw [task_even xs hi, (clock_vars r i hi).2]
        have hd := hb i hi
        by_cases h : i = xs.length
        · subst i
          rw [show clockStart r (2 * xs.length + 1) = r.item xs.length from
            (terminal_vars r false).2]
          omega
        · rw [(item_vars r i (lt_of_le_of_ne hi h)).2]
          omega
      · have hi' : i + 1 ≤ xs.length := by omega
        rw [task_item xs hi, (item_vars r i hi).2,
          show 2 * i + 1 + 1 = 2 * (i + 1) by omega, (clock_vars r _ hi').2]
        have h := r.next i hi
        omega
      · cases b
        · change clockStart r (2 * xs.length + 1) +
              (task xs 0 (2 * xs.length + 1)).1 ≤ clockStart r (2 * xs.length + 2)
          rw [show clockStart r (2 * xs.length + 1) = r.item xs.length from
            (terminal_vars r false).2,
            show clockStart r (2 * xs.length + 2) = r.lastStart from (terminal_vars r true).2,
            show task xs 0 (2 * xs.length + 1) = (1, [1]) from task_terminal xs false]
          exact r.last
        · rw [clock_size] at hk
          change 2 * xs.length + 1 + 1 + 1 < 2 * xs.length + 3 at hk
          omega
    · rw [size_track] at hk
      have hi : k < xs.length := by omega
      rw [(tr b k).2, (tr b (k + 1)).2, task_track xs b hi.le, ite_eq_right hi.ne, Nat.add_zero]
      exact r.trackNext b k hi
  have cross (k i : ℕ) (b : Bool) (hk : k < size xs 0) (hi : i < size xs (trackJob b))
      (he : m 0 k = m (trackJob b) i) (hp : 0 < (task xs 0 k).1) :
      Apart (t 0 k) (task xs 0 k).1 (t (trackJob b) i) (task xs (trackJob b) i).1 := by
    rw [size_track] at hi
    have hle : i ≤ xs.length := by omega
    rw [ct, (tr b i).2, task_track xs b hle]
    rw [cm, (tr b i).1] at he
    rcases clock_indices xs hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b', rfl⟩
    · rw [(clock_vars r j hj).1] at he
      cases b <;> contradiction
    · rw [(item_vars r j hj).1] at he
      have hb' : r.choice j = b := by
        cases h : r.choice j <;> cases b <;> simp_all [machine]
      rw [task_item xs hj] at hp ⊢
      rw [(item_vars r j hj).2]
      simpa only [hb'] using r.itemApart j i hj hle (by omega)
    · rw [(terminal_vars r b').1] at he
      have hb' : b' = b := by cases b' <;> cases b <;> simp_all [machine]
      subst b'
      rw [task_terminal, (terminal_vars r b).2]
      exact r.endApart b i hle
  refine ⟨m, t, ?_, ch, ?_, ?_⟩
  · intro j k hk
    rcases jobs j with rfl | ⟨b, rfl⟩
    · rw [cm]
      rcases clock_indices xs hk with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨b, rfl⟩
      · rw [task_even xs hi, (clock_vars r i hi).1]
        simp
      · rw [task_item xs hi, (item_vars r i hi).1]
        cases r.choice i <;> simp [machine]
      · rw [task_terminal, (terminal_vars r b).1]
        simp
    · rw [size_track] at hk
      rw [task_track xs b (by omega), (tr b k).1]
      simp
  · intro j k j' k' hk hk' hne he hp hp'
    by_cases hj : j = j'
    · subst j'
      have hkk := hne.resolve_left (fun h => h rfl)
      rcases lt_or_gt_of_ne hkk with h | h
      · exact Or.inl (chain_separated (ch j) h hk')
      · exact Or.inr (chain_separated (ch j) h hk)
    · rcases jobs j with rfl | ⟨b, rfl⟩
      · rcases jobs j' with rfl | ⟨b, rfl⟩
        · contradiction
        · exact cross k k' b hk hk' he hp
      · rcases jobs j' with rfl | ⟨b', rfl⟩
        · exact (cross k' k b hk' hk he.symm hp').symm
        · rw [(tr b k).1, (tr b' k').1] at he
          cases b <;> cases b' <;> simp_all [trackJob, machine]
  · rw [Fin.sum_univ_three]
    have h0 : size xs 0 - 1 = 2 * xs.length + 2 := by rw [clock_size]; omega
    have h1 : size xs (trackJob false) - 1 = xs.length := by rw [size_track]; omega
    have h2 : size xs (trackJob true) - 1 = xs.length := by rw [size_track]; omega
    change t 0 (size xs 0 - 1) + (task xs 0 (size xs 0 - 1)).1 +
        (t (trackJob false) (size xs (trackJob false) - 1) +
          (task xs (trackJob false) (size xs (trackJob false) - 1)).1) +
        (t (trackJob true) (size xs (trackJob true) - 1) +
          (task xs (trackJob true) (size xs (trackJob true) - 1)).1) ≤ _
    rw [h0, h1, h2, ct, (tr false _).2, (tr true _).2, task_track xs false le_rfl,
      task_track xs true le_rfl,
      show clockStart r (2 * xs.length + 2) = r.lastStart from (terminal_vars r true).2,
      show task xs 0 (2 * xs.length + 2) = (1, [2]) from task_terminal xs true]
    simpa [trackEnd, Nat.add_assoc] using r.cost

private theorem shop_feasible (xs : List ℕ) :
    MultiPurposeJobShopThreeJobsTotalCompletionFeasible (shop xs) ↔ PartitionFeasible xs := by
  rw [indexed_iff]
  exact ⟨fun ⟨r⟩ => r.toTimings.partition, fun h =>
    let ⟨r⟩ := Timings.of_partition h
    ⟨r.toIndexed⟩⟩

/-! ### Computing the encoded instance in polynomial time -/

open BitstringEncoding ComplexityTheory Computability BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)

private def Encoded {α : Type} [BitstringEncoding α] (f : List ℕ → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ xs, g (bitEncode xs) = bitEncode (f xs)

private theorem encoded_constant {α : Type} [BitstringEncoding α] (x : α) :
    Encoded (fun _ => x) :=
  ⟨fun _ => bitEncode x, polyConst _, fun _ => rfl⟩

private theorem encoded_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : List ℕ → α} {g : List ℕ → β} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun xs => (f xs, g xs)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun w => delimit (u w) ++ v w, polyPack hu hv, fun xs => by dsimp only; rw [eu, ev]; rfl⟩

private theorem encoded_cons {α : Type} [BitstringEncoding α]
    {f : List ℕ → α} {g : List ℕ → List α} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun xs => f xs :: g xs) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun w => delimit (u w) ++ v w, polyPack hu hv, fun xs => by
    dsimp only
    rw [eu, ev, bitEncode_cons]⟩

private theorem encoded_append {α : Type} [BitstringEncoding α]
    {f g : List ℕ → List α} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun xs => f xs ++ g xs) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun w => u w ++ v w, polyAppend hu hv, fun xs => by
    dsimp only
    rw [eu, ev]
    simp [bitEncode_eq_flatMap, List.flatMap_append]⟩

private theorem encoded_add {f g : List ℕ → ℕ} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun xs => f xs + g xs) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyEncodeAdd hu hv, fun xs => by
    rw [eu, ev]; simp [bitEncode_nat, decode_encodeNat]⟩

private theorem encoded_mul {f g : List ℕ → ℕ} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun xs => f xs * g xs) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyEncodeMul hu hv, fun xs => by
    rw [eu, ev]; simp [bitEncode_nat, decode_encodeNat]⟩

private theorem encoded_sum : Encoded (fun xs => xs.sum) := by
  refine ⟨firstFrame ∘ Partition.reduceToSubsetSum,
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame, ?_⟩
  intro xs
  simp [Partition.reduceToSubsetSum, encodeSS, firstFrame_delimit]

private theorem encoded_length : Encoded (fun xs => xs.length) := by
  let one := delimit (bitEncode (1 : ℕ))
  obtain ⟨g, hg, he⟩ := encoded_sum
  refine ⟨g ∘ marks one, (polyBlocks [] (fun _ => []) (fun _ => one)).comp hg, ?_⟩
  intro xs
  have h : marks one (bitEncode xs) = bitEncode (List.replicate xs.length (1 : ℕ)) := by
    induction xs with
    | nil =>
      simpa only [bitEncode_eq_flatMap, List.flatMap_nil, List.map_nil, List.flatten_nil,
        List.length_nil, List.replicate_zero] using marks_frames ([] : List Bits) one
    | cons x xs ih =>
      rw [bitEncode_cons, List.length_cons, List.replicate_succ, bitEncode_cons]
      change blocks [] (fun _ => []) (fun _ => one) _ = _
      rw [blocks_frame]
      have hn : (bitEncode x).flatMap (fun _ => ([] : Bits)) = [] := by simp
      rw [hn, List.nil_append]
      change one ++ marks one (bitEncode xs) = _
      rw [ih]
  simp only [Function.comp_apply, h, he, List.sum_replicate, nsmul_eq_mul, mul_one]
  rfl

private theorem encoded_clearance : Encoded clearance :=
  encoded_add (encoded_mul (encoded_constant 2) encoded_sum) (encoded_constant 1)

private theorem encoded_spacer : Encoded spacer :=
  encoded_mul (encoded_mul (encoded_constant 4) (encoded_add encoded_length (encoded_constant 2)))
    encoded_clearance

private theorem encoded_period : Encoded period := encoded_add encoded_spacer encoded_clearance

private theorem encoded_budget : Encoded budget :=
  encoded_add (encoded_add (encoded_mul (encoded_constant 3)
    (encoded_mul (encoded_add encoded_length (encoded_constant 1)) encoded_period))
    (encoded_mul (encoded_constant 3) encoded_sum)) (encoded_constant 3)

-- Each iteration removes a weight frame and emits a chunk. The credit depends on the
-- remaining input and the template, and the length guard makes the step total.
private noncomputable def credit (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X * p.comp (Polynomial.C 2 * Polynomial.X + 1)

private noncomputable def emitState (p : Polynomial ℕ) (template todo out : Bits) : Bits :=
  delimit template ++ delimit todo ++ delimit out ++
    List.replicate ((credit p).eval (template.length + todo.length)) false

private theorem poly_state (p : Polynomial ℕ) {t r o : Bits → Bits}
    (ht : IsPolyTime t) (hr : IsPolyTime r) (ho : IsPolyTime o) :
    IsPolyTime (fun w => emitState p (t w) (r w) (o w)) := by
  have hc := (polyAppend ht hr).comp (polySize (credit p))
  change IsPolyTime (fun w => List.replicate ((credit p).eval ((t w ++ r w).length)) false) at hc
  simp only [List.length_append] at hc
  simpa only [emitState, List.append_assoc, Function.comp_apply] using
    polyAppend (ht.comp polyDelimit) (polyAppend (hr.comp polyDelimit)
      (polyAppend (ho.comp polyDelimit) hc))

private noncomputable def emitStep (p : Polynomial ℕ) (g : Bits → Bits) (w : Bits) : Bits :=
  let template := firstFrame w
  let todo := firstFrame (afterFrame w)
  let out := firstFrame (afterFrame (afterFrame w))
  let next := emitState p template (afterFrame todo)
    (out ++ g (delimit template ++ firstFrame todo))
  if todo.isEmpty || decide (w.length < next.length) then w else next

private theorem poly_emitStep (p : Polynomial ℕ) {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime (emitStep p g) := by
  have hr := polyAfterFrame.comp polyFirstFrame
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hnext := poly_state p polyFirstFrame (hr.comp polyAfterFrame)
    (polyAppend ho ((polyPack polyFirstFrame (hr.comp polyFirstFrame)).comp hg))
  have hid : IsPolyTime (id : Bits → Bits) :=
    isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  have hlen := (polyPair hid hnext).comp polyLengthLe
  have hbad := polyNotB hlen
  have he := hr.comp polyIsEmpty
  have ht := he.combine Bool.or hbad
  convert polyIte ht hid hnext using 2 with w
  simp [emitStep, Function.comp_def]

private theorem emitStep_le (p : Polynomial ℕ) (g : Bits → Bits) (w : Bits) :
    (emitStep p g w).length ≤ w.length := by
  unfold emitStep
  dsimp only
  split
  · exact le_rfl
  · rename_i h
    simp at h
    omega

private theorem emit_cons (p : Polynomial ℕ) (g : Bits → Bits)
    (hg : ∀ w, (g w).length ≤ p.eval w.length) (t b r o : Bits) :
    emitStep p g (emitState p t (delimit b ++ r) o) =
      emitState p t r (o ++ g (delimit t ++ b)) := by
  let W := t.length + (delimit b ++ r).length
  let R := t.length + r.length
  have hR : R + 1 ≤ W := by simp [W, R, length_delimit]
  have hB : (delimit t ++ b).length ≤ 2 * W + 1 := by
    simp [W, length_delimit]
    omega
  have hmono := TM2Composition.eval_mono p (show 2 * R + 1 ≤ 2 * W + 1 by omega)
  have hpay := (hg (delimit t ++ b)).trans (TM2Composition.eval_mono p hB)
  have hmul' := Nat.mul_le_mul_right (p.eval (2 * W + 1)) hR
  have hmul'' := Nat.mul_le_mul_left R hmono
  have hcredit : (credit p).eval R + 2 * (g (delimit t ++ b)).length ≤ (credit p).eval W := by
    simp only [credit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    rw [mul_assoc, mul_assoc]
    rw [Nat.add_mul, Nat.one_mul] at hmul'
    omega
  have hsize : (emitState p t r (o ++ g (delimit t ++ b))).length ≤
      (emitState p t (delimit b ++ r) o).length := by
    simp only [emitState, List.length_append, List.length_replicate, length_delimit]
    simp only [W, R, List.length_append, length_delimit] at hcredit
    omega
  have hne : (delimit b ++ r).isEmpty = false := by cases b <;> rfl
  simp only [emitStep, emitState, List.append_assoc, firstFrame_delimit, afterFrame_delimit, hne,
    Bool.false_or, decide_eq_true_eq]
  apply ite_eq_right
  simpa only [emitState, List.append_assoc] using (Nat.not_lt_of_ge hsize)

private theorem emit_nil (p : Polynomial ℕ) (g : Bits → Bits) (t o : Bits) :
    emitStep p g (emitState p t [] o) = emitState p t [] o := by
  simp [emitStep, emitState, List.append_assoc, firstFrame_delimit, afterFrame_delimit]

private theorem poly_emit {g : Bits → Bits} (hg : IsPolyTime g) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ t (xs : List ℕ),
      f (delimit t ++ bitEncode xs) = xs.flatMap (fun w => g (delimit t ++ bitEncode w)) := by
  obtain ⟨p, hp⟩ := hg.length_bound
  have hr := (poly_emitStep p hg).iterate 0 (fun w => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := emitStep_le p g w
    omega)
  have init := poly_state p polyFirstFrame polyAfterFrame (polyConst [])
  have hf := (init.comp hr).comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  refine ⟨_, hf, fun t xs => ?_⟩
  have eq (xs : List ℕ) (o : Bits) (k : ℕ) (hk : (bitEncode xs).length ≤ k) :
      (emitStep p g)^[k] (emitState p t (bitEncode xs) o) =
        emitState p t [] (o ++ xs.flatMap (fun w => g (delimit t ++ bitEncode w))) := by
    induction xs generalizing o k with
    | nil =>
      simpa only [bitEncode_eq_flatMap, List.flatMap_nil, List.append_nil] using
        Function.iterate_fixed (emit_nil p g t o) k
    | cons x xs ih =>
      rw [bitEncode_cons, List.length_append, length_delimit] at hk
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply, bitEncode_cons, emit_cons p g hp, ih _ k (by omega)]
        simp [List.append_assoc]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  rw [eq xs [] _ (by
    simp only [length_bitEncode_bits, emitState, List.length_append, length_delimit]
    omega)]
  simp [emitState, List.append_assoc, firstFrame_delimit, afterFrame_delimit]

private theorem encoded_clock : Encoded clock := by
  let expand : Bits → Bits := fun w =>
    firstFrame w ++ delimit
      (delimit (encodeNat (2 * decodeNat (afterFrame w))) ++ bitEncode ([1, 2] : List ℕ))
  have hmul := polyEncodeMul (polyConst (encodeNat 2)) polyAfterFrame
  have hx : IsPolyTime expand := polyAppend polyFirstFrame
    ((polyPack (by simpa [decode_encodeNat] using hmul)
      (polyConst (bitEncode ([1, 2] : List ℕ)))).comp polyDelimit)
  obtain ⟨f, hf, he⟩ := poly_emit hx
  obtain ⟨d, hd, ed⟩ := encoded_spacer
  let t := fun w => delimit (delimit (d w) ++ bitEncode ([3] : List ℕ))
  have ht : IsPolyTime t := (polyPack hd (polyConst _)).comp polyDelimit
  have pref : ∃ q : Bits → Bits, IsPolyTime q ∧ ∀ xs : List ℕ,
      q (bitEncode xs) = bitEncode (xs.flatMap fun w => [(spacer xs, [3]), (2 * w, [1, 2])]) := by
    refine ⟨_, (polyPack ht (isPolyTime_dup.comp
      Cslib.Complexity.isPolyTime_fst)).comp hf, fun xs => ?_⟩
    change f (delimit (t (bitEncode xs)) ++ bitEncode xs) = _
    rw [he, bitEncode_eq_flatMap (xs.flatMap _), List.flatMap_assoc]
    unfold t
    rw [ed]
    apply List.flatMap_congr
    intro w _
    simp only [expand, firstFrame_delimit, afterFrame_delimit, bitEncode_nat, decode_encodeNat,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  exact encoded_append pref
    (encoded_cons (encoded_pair encoded_spacer (encoded_constant [3]))
      (encoded_constant [(1, [1]), (1, [2])]))

private theorem encoded_track (b : Bool) : Encoded (fun xs => track xs b) := by
  obtain ⟨f, hf, he⟩ := poly_emit polyFirstFrame
  obtain ⟨d, hd, ed⟩ := encoded_pair encoded_period (encoded_constant [machine b])
  have ht := hd.comp polyDelimit
  have h : Encoded (fun xs => List.replicate xs.length (period xs, [machine b])) := by
    refine ⟨_, (polyPack ht (isPolyTime_dup.comp
      Cslib.Complexity.isPolyTime_fst)).comp hf, fun xs => ?_⟩
    change f (delimit (delimit (d (bitEncode xs))) ++ bitEncode xs) = _
    rw [he]
    simp only [firstFrame_delimit, ed]
    change (xs.flatMap fun _ => delimit (bitEncode (period xs, [machine b]))) =
      bitEncode (List.replicate xs.length (period xs, [machine b]))
    generalize (period xs, [machine b]) = a
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, List.length_cons, List.replicate_succ,
        bitEncode_cons, ih]
  exact encoded_append h (encoded_cons
    (encoded_pair (encoded_add encoded_period (encoded_constant (offset b)))
      (encoded_constant [machine b])) (encoded_constant []))

private theorem encoded_shop : Encoded shop :=
  encoded_pair (encoded_constant 3)
    (encoded_pair
      (encoded_cons encoded_clock
        (encoded_cons (encoded_track false)
          (encoded_cons (encoded_track true) (encoded_constant [])))) encoded_budget)

/-- **SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|n=3|ΣC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Sotskov and Shakhlevich (1995); Brucker and Knust,
scheduling classification, class `mpm_shop`. -/
public theorem satDec_polyManyOneRed_multiPurposeJobShopThreeJobsTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiPurposeJobShopThreeJobsTotalCompletionDec := by
  apply (subsetSumDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
  obtain ⟨g, hg, he⟩ := encoded_shop
  refine ⟨g ∘ Partition.reduceFromSubsetSum,
    Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp hg, fun w => ?_⟩
  rw [Partition.reduceFromSubsetSum_correct, Function.comp_apply]
  have h : ∃ xs : List ℕ, Partition.reduceFromSubsetSum w = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  obtain ⟨xs, hx⟩ := h
  rw [hx, he, Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp [multiPurposeJobShopThreeJobsTotalCompletionDec, formed, shop_feasible]

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion
