/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness of scheduling to minimize weighted completion time

Use two processors and turn each positive PARTITION entry `a` into a job of length and
weight `2a`. On one processor, twice the cost is at least the square of the load plus the
sum of squared lengths, with equality for a schedule running back to back from zero. For
positive total `S`, the threshold `S² + 2 ∑ a²` forces both loads to be `S`. For total zero
the job list is empty and we use the positive threshold `1`.

The reduction goes through SUBSET-SUM so that the PARTITION input is always canonical.
We compute the threshold in binary using a bounded fold for squaring and the sum field
of the PARTITION-to-SUBSET-SUM map for addition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime

open Finset Partition

section Cost

variable {n : ℕ} (l σ : Fin n → ℕ)

-- A lower bound on cost together with the load bound needed to append another job.
private def Fits (A : Finset (Fin n)) : Prop :=
  (∑ t ∈ A, l t) ^ 2 + ∑ t ∈ A, l t ^ 2 ≤ 2 * ∑ t ∈ A, (σ t + l t) * l t ∧
  ∀ u, (∀ t ∈ A, σ t + l t ≤ u) → ∑ t ∈ A, l t ≤ u

private theorem Fits.extend {A : Finset (Fin n)} {t : Fin n} (ht : t ∉ A)
    (ha : Fits l σ A) (h : ∀ s ∈ A, σ s + l s ≤ σ t) : Fits l σ (insert t A) := by
  have hload := ha.2 _ h
  constructor
  · simp only [sum_insert ht]
    nlinarith [ha.1, Nat.mul_le_mul_right (l t) hload]
  · intro u hu
    rw [sum_insert ht]
    have := hu t (mem_insert_self _ _)
    omega

-- When adding a latest-starting job, at most one of the two parts still has a running job.
private theorem split_cost (hl : ∀ t, 0 < l t) (S : Finset (Fin n))
    (hr : ∀ u, (S.filter fun t => σ t ≤ u ∧ u < σ t + l t).card ≤ 2) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ Fits l σ A ∧ Fits l σ B := by
  induction S using Finset.induction_on_max_value σ with
  | empty => exact ⟨∅, ∅, by simp [Fits]⟩
  | insert t S ht hmax ih =>
    obtain ⟨A, B, hd, rfl, ha, hb⟩ := ih fun u =>
      (card_le_card (filter_subset_filter _ (subset_insert t S))).trans (hr u)
    have hfree : (∀ s ∈ A, σ s + l s ≤ σ t) ∨ (∀ s ∈ B, σ s + l s ≤ σ t) := by
      by_contra! h
      obtain ⟨⟨a, hA, h₁⟩, b, hB, h₂⟩ := h
      have hcard := hr (σ t)
      rw [filter_insert, ite_eq_left (by exact ⟨le_rfl, by have := hl t; omega⟩),
        card_insert_of_notMem (fun h => ht (mem_filter.mp h).1)] at hcard
      have hne := Finset.disjoint_left.mp hd hA
      have ha' : a ∈ A ∪ B := mem_union_left _ hA
      have hb' : b ∈ A ∪ B := mem_union_right _ hB
      have he := card_le_one.mp (Nat.le_of_succ_le_succ hcard) a
        (mem_filter.mpr ⟨ha', hmax a ha', h₁⟩) b (mem_filter.mpr ⟨hb', hmax b hb', h₂⟩)
      exact hne (he.symm ▸ hB)
    simp only [mem_union, not_or] at ht
    rcases hfree with h | h
    · exact ⟨insert t A, B, disjoint_insert_left.mpr ⟨ht.2, hd⟩, insert_union ..,
        Fits.extend l σ ht.1 ha h, hb⟩
    · exact ⟨A, insert t B, disjoint_insert_right.mpr ⟨ht.1, hd⟩, union_insert ..,
        ha, Fits.extend l σ ht.2 hb h⟩

-- Attain the lower bound on a single processor by appending each job at the current load.
private theorem serial_cost (A : Finset (Fin n)) :
    ∃ τ : Fin n → ℕ, (∀ t ∈ A, τ t + l t ≤ ∑ s ∈ A, l s) ∧
      (∀ u, (A.filter fun t => τ t ≤ u ∧ u < τ t + l t).card ≤ 1) ∧
      2 * (∑ t ∈ A, (τ t + l t) * l t) = (∑ t ∈ A, l t) ^ 2 + ∑ t ∈ A, l t ^ 2 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert t A ht ih =>
    obtain ⟨τ, he, hr, hc⟩ := ih
    let L := ∑ s ∈ A, l s
    let τ' := Function.update τ t L
    have hold (s) (hs : s ∈ A) : τ' s = τ s :=
      Function.update_of_ne (ne_of_mem_of_not_mem hs ht) _ _
    have hnew : τ' t = L := Function.update_self ..
    refine ⟨τ', ?_, ?_, ?_⟩
    · intro s hs
      rw [sum_insert ht]
      rcases mem_insert.mp hs with rfl | hs
      · rw [hnew, add_comm]
      · rw [hold s hs]
        exact (he s hs).trans (Nat.le_add_left _ _)
    · intro u
      have hf : (A.filter fun s => τ' s ≤ u ∧ u < τ' s + l s) =
          A.filter fun s => τ s ≤ u ∧ u < τ s + l s :=
        filter_congr fun s hs => by rw [hold s hs]
      rw [filter_insert, hf, hnew]
      split
      · rename_i h
        have hem : (A.filter fun s => τ s ≤ u ∧ u < τ s + l s) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro s hs hrun
          exact (not_lt_of_ge ((he s hs).trans h.1)) hrun.2
        simp [hem]
      · exact hr u
    · have heq : (∑ s ∈ A, (τ' s + l s) * l s) = ∑ s ∈ A, (τ s + l s) * l s :=
        sum_congr rfl fun s hs => by rw [hold s hs]
      rw [sum_insert ht, sum_insert ht, sum_insert ht, hnew, heq]
      unfold L
      nlinarith

-- Run two serial schedules in parallel. The cost depends only on their loads.
private theorem parallel_cost (A B : Finset (Fin n)) (hd : Disjoint A B) (hu : A ∪ B = univ) :
    ∃ τ : Fin n → ℕ, (∀ u, (univ.filter fun t => τ t ≤ u ∧ u < τ t + l t).card ≤ 2) ∧
      2 * (∑ t, (τ t + l t) * l t) =
        (∑ t ∈ A, l t) ^ 2 + (∑ t ∈ B, l t) ^ 2 + ∑ t, l t ^ 2 := by
  obtain ⟨a, -, ha, ca⟩ := serial_cost l A
  obtain ⟨b, -, hb, cb⟩ := serial_cost l B
  let τ := fun t => if t ∈ A then a t else b t
  have ea (t) (ht : t ∈ A) : τ t = a t := ite_eq_left ht
  have eb (t) (ht : t ∈ B) : τ t = b t := ite_eq_right (disjoint_right.mp hd ht)
  refine ⟨τ, fun u => ?_, ?_⟩
  · have cut (S : Finset (Fin n)) (f : Fin n → ℕ) (h : ∀ t ∈ S, τ t = f t) :
        (S.filter fun t => τ t ≤ u ∧ u < τ t + l t) =
          S.filter fun t => f t ≤ u ∧ u < f t + l t :=
      filter_congr fun t ht => by rw [h t ht]
    rw [← hu, filter_union, cut A a ea, cut B b eb]
    exact card_union_le _ _ |>.trans (Nat.add_le_add (ha u) (hb u))
  · have cost (S : Finset (Fin n)) (f : Fin n → ℕ) (h : ∀ t ∈ S, τ t = f t) :
        (∑ t ∈ S, (τ t + l t) * l t) = ∑ t ∈ S, (f t + l t) * l t :=
      sum_congr rfl fun t ht => by rw [h t ht]
    rw [← hu, sum_union hd, sum_union hd, cost A a ea, cost B b eb]
    omega

end Cost

private def jobs (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.flatMap fun a => if a = 0 then [] else [(2 * a, 2 * a)]

private def target (xs : List ℕ) : SchedulingToMinimizeWeightedCompletionTimeInstance :=
  (2, jobs xs, if xs.sum = 0 then 1 else xs.sum ^ 2 + 2 * (xs.map (· ^ 2)).sum)

private theorem target_spec (xs : List ℕ) : WellFormed (target xs) ∧
    (∀ t, weight (target xs) t = taskLength (target xs) t) ∧
    (∑ t, taskLength (target xs) t) = 2 * xs.sum ∧
    (∑ t, taskLength (target xs) t ^ 2) = 4 * (xs.map (· ^ 2)).sum := by
  have hj : ∀ p ∈ jobs xs, 0 < p.1 ∧ p.2 = p.1 := by
    intro p hp
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hp
    split at ha
    · contradiction
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨by dsimp; omega, rfl⟩
  refine ⟨⟨by change 0 < 2; decide, fun p hp => ⟨(hj p hp).1, (hj p hp).2.symm ▸ (hj p hp).1⟩, ?_⟩,
    fun t => (hj _ (List.get_mem _ t)).2, ?_⟩
  · simp only [target]
    split
    · decide
    · positivity
  · change (∑ t : Fin (jobs xs).length, ((jobs xs).get t).1) = _ ∧
      (∑ t : Fin (jobs xs).length, ((jobs xs).get t).1 ^ 2) = _
    rw [← Fin.sum_ofFn, ← Fin.sum_ofFn]
    simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map (jobs xs) Prod.fst,
      List.ofFn_getElem_eq_map (jobs xs) (fun p => p.1 ^ 2)]
    clear hj
    induction xs with
    | nil => simp [jobs]
    | cons a xs ih =>
      by_cases h : a = 0
      · simpa [jobs, h] using ih
      · simp [jobs, h] at ih ⊢
        constructor <;> nlinarith [ih.1, ih.2]

-- A Boolean mask chooses occurrences, so equal entries need not be assigned together.
private theorem mask_sum (xs : List ℕ) (k : ℕ) :
    (∃ c : Fin (jobs xs).length → Bool,
      (∑ t, if c t then ((jobs xs).get t).1 else 0) = k) ↔
    ∃ ys : List ℕ, ys.Sublist xs ∧ 2 * ys.sum = k := by
  induction xs generalizing k with
  | nil =>
    change (∃ c : Fin 0 → Bool, (∑ t, if c t then ((jobs []).get t).1 else 0) = k) ↔ _
    simp
  | cons a xs ih =>
    have sub : (∃ ys : List ℕ, ys.Sublist (a :: xs) ∧ 2 * ys.sum = k) ↔
        (∃ ys : List ℕ, ys.Sublist xs ∧ 2 * ys.sum = k) ∨
        ∃ ys : List ℕ, ys.Sublist xs ∧ 2 * a + 2 * ys.sum = k := by
      constructor
      · rintro ⟨ys, hs, he⟩
        rcases List.sublist_cons_iff.mp hs with hs | ⟨zs, rfl, hz⟩
        · exact .inl ⟨ys, hs, he⟩
        · exact .inr ⟨zs, hz, by simpa [mul_add] using he⟩
      · rintro (⟨ys, hs, he⟩ | ⟨ys, hs, he⟩)
        · exact ⟨ys, hs.cons _, he⟩
        · exact ⟨a :: ys, hs.cons_cons _, by simpa [mul_add] using he⟩
    rw [sub]
    by_cases ha : a = 0
    · rw [show jobs (a :: xs) = jobs xs by simp [jobs, ha]]
      simpa [ha] using ih k
    have eq : jobs (a :: xs) = (2 * a, 2 * a) :: jobs xs := by simp [jobs, ha]
    rw [eq, ← ih k]
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    constructor
    · rintro ⟨c, hc⟩
      cases h : c 0 with
      | false => exact .inl ⟨fun t => c t.succ, by simpa [h] using hc⟩
      | true =>
        obtain ⟨ys, hy, he⟩ := (ih _).mp ⟨fun t => c t.succ, rfl⟩
        exact .inr ⟨ys, hy, by rw [he]; simpa [h] using hc⟩
    · rintro (⟨c, hc⟩ | ⟨ys, hy, he⟩)
      · exact ⟨Fin.cons false c, by simpa using hc⟩
      · obtain ⟨c, hc⟩ := (ih (2 * ys.sum)).mpr ⟨ys, hy, rfl⟩
        refine ⟨Fin.cons true c, ?_⟩
        simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
        exact (congrArg (2 * a + ·) hc).trans he

private theorem target_correct (xs : List ℕ) :
    PartitionFeasible xs ↔ SchedulingToMinimizeWeightedCompletionTimeFeasible (target xs) := by
  classical
  obtain ⟨hw, he, ht, hq⟩ := target_spec xs
  let l := taskLength (target xs)
  have hm : PartitionFeasible xs ↔ ∃ A : Finset (Task (target xs)), ∑ t ∈ A, l t = xs.sum := by
    rw [PartitionFeasible]
    simp_rw [mul_comm _ 2]
    rw [← mask_sum]
    change _ ↔ ∃ A : Finset (Fin (jobs xs).length), ∑ t ∈ A, ((jobs xs).get t).1 = xs.sum
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨univ.filter (fun t => c t = true), ?_⟩
      rw [sum_filter]
      exact hc
    · rintro ⟨A, ha⟩
      refine ⟨fun t => decide (t ∈ A), ?_⟩
      simp only [decide_eq_true_eq, ← sum_filter, filter_mem_eq_inter, univ_inter, ha]
  rw [hm]
  unfold SchedulingToMinimizeWeightedCompletionTimeFeasible weightedCompletionTime
  simp_rw [he]
  constructor
  · rintro ⟨A, ha⟩
    have hd : Disjoint A Aᶜ := disjoint_compl_right
    have hu : A ∪ Aᶜ = univ := union_compl _
    have hb : ∑ t ∈ Aᶜ, l t = xs.sum := by
      change (∑ t, l t) = _ at ht
      rw [← hu, sum_union hd, ha] at ht
      omega
    obtain ⟨τ, hr, hc⟩ := parallel_cost l A Aᶜ hd hu
    refine ⟨τ, hr, ?_⟩
    rw [ha, hb] at hc
    change (∑ t, l t ^ 2) = _ at hq
    rw [hq] at hc
    change (∑ t, (τ t + l t) * l t) ≤ if xs.sum = 0 then 1 else _
    split
    · rename_i hz
      have hzero : ∀ t, l t = 0 := by
        rw [hz, mul_zero, sum_eq_zero_iff] at ht
        exact fun t => ht t (mem_univ _)
      simp [hzero]
    · omega
  · rintro ⟨τ, hr, hc⟩
    have hp (t) : 0 < l t := (hw.2.1 _ (List.get_mem _ t)).1
    obtain ⟨A, B, hd, hu, hA, hB⟩ := split_cost l τ hp univ hr
    refine ⟨A, ?_⟩
    change (∑ t, l t) = _ at ht
    change (∑ t, l t ^ 2) = _ at hq
    change (∑ t, (τ t + l t) * l t) ≤ if xs.sum = 0 then 1 else _ at hc
    rw [← hu, sum_union hd] at ht hq hc
    split at hc
    · rename_i hz
      rw [hz, mul_zero, Nat.add_eq_zero_iff] at ht
      exact ht.1.trans hz.symm
    · have hbound : (∑ t ∈ A, l t) ^ 2 + (∑ t ∈ B, l t) ^ 2 ≤ 2 * xs.sum ^ 2 := by
        have := hA.1
        have := hB.1
        omega
      nlinarith [congrArg (· ^ 2) ht]

/-! ### Folding over raw bits and framed lists -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open MetaMathlibExt.BinaryNatEncoding (length_encodeNat)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Computability (encodeNat decodeNat)

private abbrev Word := List Bool

-- Double framing reserves four bits per remaining bit, enough to emit two copies of each
-- number in a framed pair. The accumulator follows the outstanding input.
private def state (r a : Word) : Word := delimit (delimit r ++ []) ++ a

private def pending (s : Word) : Word := firstFrame (firstFrame s)

-- A single iteration bound works for all the folds below. The length test only protects the
-- machine on arbitrary raw states; on the indicated encodings the growth estimate implies it.
private theorem fold_machine {α β : Type} (enc : List α → Word) (acc : β → Word)
    (op : β → α → β) (init : β) (drop update : Word → Word)
    (hd : IsPolyTime drop) (hu : IsPolyTime update)
    (hn : enc [] = []) (hlen : ∀ x xs, (enc xs).length < (enc (x :: xs)).length)
    (hd' : ∀ x xs, drop (enc (x :: xs)) = enc xs)
    (hu' : ∀ x xs b, update (state (enc (x :: xs)) (acc b)) = acc (op b x))
    (hg : ∀ x xs b, 4 * (enc xs).length + (acc (op b x)).length ≤
      4 * (enc (x :: xs)).length + (acc b).length + 12) :
    ∃ f : Word → Word, IsPolyTime f ∧ ∀ xs, f (enc xs) = acc (xs.foldl op init) := by
  let next (s : Word) := state (drop (pending s)) (update s)
  let step (s : Word) := if (pending s).isEmpty then s else
    if decide ((next s).length ≤ (s ++ List.replicate 12 false).length) then next s else s
  have hi : IsPolyTime (fun x : Word => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hp : IsPolyTime pending := polyFirstFrame.comp polyFirstFrame
  have wrap {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun s => state (f s) (g s)) := polyPack (polyPack hf (polyConst [])) hg
  have hnext : IsPolyTime next := wrap (hp.comp hd) hu
  have hs : IsPolyTime step := polyIte (hp.comp polyIsEmpty) hi
    (polyIte ((polyPair (polyAppend hi (polyConst _)) hnext).comp polyLengthLe) hnext hi)
  have it := hs.iterate 36 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · omega
    · split
      · rename_i h
        simp only [decide_eq_true_eq, List.length_append, List.length_replicate] at h
        omega
      · omega)
  refine ⟨_, ((wrap hi (polyConst (acc init))).comp it).comp polyAfterFrame, fun xs => ?_⟩
  have run (ys : List α) (b : β) (k : ℕ) (hk : (enc ys).length ≤ k) :
      afterFrame (step^[k] (state (enc ys) (acc b))) = acc (ys.foldl op b) := by
    induction ys generalizing b k with
    | nil =>
      have hfix : step (state (enc []) (acc b)) = state (enc []) (acc b) := by
        simp only [step, pending, state, firstFrame_delimit, hn, List.isEmpty_nil, ↓reduceIte]
      rw [Function.iterate_fixed hfix, state, afterFrame_delimit, List.foldl_nil]
    | cons x ys ih =>
      have hlt := hlen x ys
      have hne : (enc (x :: ys)).isEmpty = false := by
        cases h : enc (x :: ys) with
        | nil => simp [h] at hlt
        | cons => rfl
      have he : next (state (enc (x :: ys)) (acc b)) = state (enc ys) (acc (op b x)) := by
        unfold next
        rw [hu']
        simp only [pending, state, firstFrame_delimit, hd']
      have hstep : step (state (enc (x :: ys)) (acc b)) = state (enc ys) (acc (op b x)) := by
        unfold step
        rw [he]
        simp only [pending, state, firstFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq, List.length_append, length_delimit, List.length_nil,
          List.length_replicate]
        exact ite_eq_left (by have := hg x ys b; omega)
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply, hstep, List.foldl_cons]
        exact ih _ _ (by omega)
  exact run xs init _ (by simp only [length_bitEncode_bits, state, List.length_append,
    length_delimit, List.length_nil]; omega)

private theorem reverse_time : IsPolyTime (List.reverse : Word → Word) := by
  let push (s : Word) := [(pending s).headD false] ++ afterFrame s
  have hu : IsPolyTime push := polyAppend
    ((polyHead (polyFirstFrame.comp polyFirstFrame)).comp isPolyTime_singleton) polyAfterFrame
  obtain ⟨f, hf, h⟩ := fold_machine id (id : Word → Word) (fun a x => x :: a) []
    List.tail push polyTail hu rfl (by simp) (by simp)
    (by
      intros
      simp only [push, pending, state, id_eq, firstFrame_delimit, afterFrame_delimit]
      rfl)
    (by intros; simp; omega)
  have he : f = List.reverse := by
    funext xs
    rw [show f xs = _ from h xs, id_eq, ← List.reverse_inj]
    simp
  exact he ▸ hf

-- Use the target field of the PARTITION membership reduction to add binary numbers.
private theorem sum_field (xs : List ℕ) :
    firstFrame (reduceToSubsetSum (bitEncode xs)) = encodeNat xs.sum := by
  simp [reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]

private theorem plus_time {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => encodeNat (decodeNat (f x) + decodeNat (g x))) := by
  have h := ((polyPack hf (hg.comp polyDelimit)).comp
    MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  convert h using 2 with x
  have hd : bitDecode (α := List ℕ) (delimit (f x) ++ delimit (g x)) =
      some [decodeNat (f x), decodeNat (g x)] := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat]
    have u := undelimitBlocks_flatten_delimit [f x, g x]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at u
    rw [u]
    rfl
  simp [Function.comp_def, reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS]

-- Horner's rule reads the most significant bit first. Store the current prefix a with its
-- square, so the next square uses only additions: (2a + b)² = 4(a² + ab) + b.
private def registers (a : ℕ) : Word := delimit (encodeNat a) ++ encodeNat (a ^ 2)

private def digit (s : Word) : ℕ := cond ((pending s).headD false) 1 0

private def advanceSquare (s : Word) : Word :=
  let a := decodeNat (firstFrame (afterFrame s))
  let q := decodeNat (afterFrame (afterFrame s))
  delimit (encodeNat (2 * a + digit s)) ++ encodeNat (4 * (q + a * digit s) + digit s)

private theorem advance_time : IsPolyTime advanceSquare := by
  let a (s : Word) := firstFrame (afterFrame s)
  let q (s : Word) := afterFrame (afterFrame s)
  have ha : IsPolyTime a := polyAfterFrame.comp polyFirstFrame
  have hq : IsPolyTime q := polyAfterFrame.comp polyAfterFrame
  have hb : IsPolyTime (fun s => (pending s).headD false) :=
    polyHead (polyFirstFrame.comp polyFirstFrame)
  have hd : IsPolyTime (fun s => encodeNat (digit s)) := by
    convert polyIte hb (polyConst (encodeNat 1)) (polyConst (encodeNat 0)) using 2 with s
    unfold digit
    cases (pending s).headD false <;> rfl
  have hc := plus_time hq (polyIte hb ha (polyConst []))
  have h2 := plus_time hc hc
  have h4 := plus_time h2 h2
  convert polyPack (plus_time (plus_time ha ha) hd) (plus_time h4 hd) using 2 with s
  simp only [advanceSquare, a, q, digit, Computability.decode_encodeNat]
  have four (v : ℕ) : 4 * v = v + v + (v + v) := by ring
  cases (pending s).headD false <;>
    simp [show decodeNat [] = 0 from rfl, two_mul, four]

private theorem square_machine : ∃ f : Word → Word, IsPolyTime f ∧
    ∀ a, f (encodeNat a) = encodeNat (a ^ 2) := by
  let op (a : ℕ) (b : Bool) := 2 * a + cond b 1 0
  have upd (x : Bool) (xs : Word) (a : ℕ) :
      advanceSquare (state (x :: xs) (registers a)) = registers (op a x) := by
    simp only [advanceSquare, registers, digit, state, pending, afterFrame_delimit,
      firstFrame_delimit, Computability.decode_encodeNat, List.headD_cons, op]
    have h : 4 * (a ^ 2 + a * cond x 1 0) + cond x 1 0 = (2 * a + cond x 1 0) ^ 2 := by
      cases x <;> simp <;> ring
    rw [h]
  have growth (x : Bool) (xs : Word) (a : ℕ) :
      4 * xs.length + (registers (op a x)).length ≤
        4 * (x :: xs).length + (registers a).length + 12 := by
    have hx : op a x ≤ 2 * a + 1 := by cases x <;> simp [op]
    have h₁ : (op a x).size ≤ a.size + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self a
      omega
    have h₂ : (op a x ^ 2).size ≤ (a ^ 2).size + 3 := by
      rw [Nat.size_le, pow_add]
      have := Nat.lt_size_self (a ^ 2)
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a]
    simp only [registers, List.length_append, length_delimit, length_encodeNat, List.length_cons]
    omega
  obtain ⟨f, hf, h⟩ := fold_machine id registers op 0 List.tail advanceSquare polyTail
    advance_time rfl (by simp) (by simp) upd growth
  refine ⟨_, (reverse_time.comp hf).comp polyAfterFrame, fun a => ?_⟩
  change afterFrame (f (encodeNat a).reverse) = _
  have he : (encodeNat a).reverse.foldl op 0 = a := by
    rw [List.foldl_reverse]
    exact TM2Recursive.bitsVal_encodeNat a
  rw [show f (encodeNat a).reverse = _ from h (encodeNat a).reverse, he, registers,
    afterFrame_delimit]

-- Concatenate one output chunk per number. In particular a zero can emit no job.
private theorem emit_machine (chunk : Word → Word) (hp : IsPolyTime chunk)
    (hc : ∀ a, (chunk (encodeNat a)).length ≤ 8 * a.size + 16) :
    ∃ f : Word → Word, IsPolyTime f ∧
      ∀ xs : List ℕ, f (bitEncode xs) = xs.flatMap (fun a => chunk (encodeNat a)) := by
  let emit (s : Word) := afterFrame s ++ chunk (firstFrame (pending s))
  let op (b : Word) (a : ℕ) := b ++ chunk (encodeNat a)
  have hp' : IsPolyTime emit := polyAppend polyAfterFrame
    (((polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame).comp hp)
  have cons (a : ℕ) (xs : List ℕ) : bitEncode (a :: xs) =
      delimit (encodeNat a) ++ bitEncode xs := rfl
  obtain ⟨f, hf, h⟩ := fold_machine (bitEncode (α := List ℕ)) id op [] afterFrame emit
    polyAfterFrame hp' rfl (by simp [cons, length_delimit])
    (by simp [cons])
    (by intros; simp only [cons, emit, op, pending, state, firstFrame_delimit,
      afterFrame_delimit, id_eq])
    (by
      intro x xs b
      simp only [id_eq, op, List.length_append, cons, length_delimit, length_encodeNat]
      have := hc x
      omega)
  refine ⟨f, hf, fun xs => ?_⟩
  have aux (ys : List ℕ) (b : Word) :
      ys.foldl op b = b ++ ys.flatMap (fun a => chunk (encodeNat a)) := by
    induction ys generalizing b with
    | nil => simp
    | cons y ys ih => simp only [List.foldl_cons, ih, op, List.flatMap_cons, List.append_assoc]
  rw [h, id_eq, aux, List.nil_append]

private theorem jobs_machine : ∃ f : Word → Word, IsPolyTime f ∧
    ∀ xs, f (bitEncode xs) = bitEncode (jobs xs) := by
  let double (s : Word) := encodeNat (decodeNat s + decodeNat s)
  let chunk (s : Word) := if s.isEmpty then [] else delimit (delimit (double s) ++ double s)
  have hi : IsPolyTime (fun x : Word => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hd : IsPolyTime double := plus_time hi hi
  have hp : IsPolyTime chunk := polyIte polyIsEmpty (polyConst [])
    ((polyPack hd hd).comp polyDelimit)
  have eq (a : ℕ) : chunk (encodeNat a) =
      if a = 0 then [] else delimit (delimit (encodeNat (2 * a)) ++ encodeNat (2 * a)) := by
    have hem : (encodeNat a).isEmpty = true ↔ a = 0 := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, length_encodeNat, Nat.size_eq_zero]
    simp only [chunk, double, hem, Computability.decode_encodeNat, two_mul]
  obtain ⟨f, hf, h⟩ := emit_machine chunk hp (by
    intro a
    have hs : (2 * a).size ≤ a.size + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self a
      omega
    rw [eq]
    split <;> simp only [List.length_nil, List.length_append, length_delimit, length_encodeNat] <;>
      omega)
  refine ⟨f, hf, fun xs => ?_⟩
  rw [h]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, eq, ih]
    unfold jobs
    rw [List.flatMap_cons]
    split <;> rfl

private theorem target_machine : ∃ f : Word → Word, IsPolyTime f ∧
    ∀ xs, f (bitEncode xs) = bitEncode (target xs) := by
  obtain ⟨sq, hs, es⟩ := square_machine
  obtain ⟨j, hj, ej⟩ := jobs_machine
  obtain ⟨qs, hqs, eqs⟩ := emit_machine (fun p => delimit (sq p)) (hs.comp polyDelimit) (by
    intro a
    have h : (a ^ 2).size ≤ a.size + a.size := by
      rw [Nat.size_le, pow_add, pow_two]
      exact Nat.mul_self_lt_mul_self (Nat.lt_size_self a)
    rw [es, length_delimit, length_encodeNat]
    omega)
  have eq (xs : List ℕ) : qs (bitEncode xs) = bitEncode (xs.map (· ^ 2)) := by
    rw [eqs]
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, ih, es]; rfl
  have ht := MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame
  have hq := hqs.comp ht
  have hk := polyIte (ht.comp polyIsEmpty) (polyConst (encodeNat 1))
    (plus_time (ht.comp hs) (plus_time hq hq))
  refine ⟨_, polyPack (polyConst (encodeNat 2)) (polyPack hj hk), fun xs => ?_⟩
  have hem : (encodeNat xs.sum).isEmpty = true ↔ xs.sum = 0 := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, length_encodeNat, Nat.size_eq_zero]
  simp only [Function.comp_apply, eq, ej, sum_field, es, Computability.decode_encodeNat, hem]
  have layout (m k : ℕ) : bitEncode (m, jobs xs, k) =
      delimit (encodeNat m) ++ (delimit (bitEncode (jobs xs)) ++ encodeNat k) := rfl
  rw [target, layout, two_mul]
  split <;> rfl

/-- **SAT reduces to SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS13]; Lenstra, Rinnooy Kan and
Brucker (1977). -/
public theorem satDec_polyManyOneRed_schedulingToMinimizeWeightedCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec schedulingToMinimizeWeightedCompletionTimeDec := by
  classical
  obtain ⟨g, hg, eg⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨f, hf, ef⟩ := target_machine
  refine ⟨_, (hg.comp HardnessMachine.isPolyTime_reduceFromSubsetSum).comp hf, fun x => ?_⟩
  -- Even a malformed SUBSET-SUM string is sent to a canonical PARTITION encoding (of [1]).
  have h : ∃ xs : List ℕ, reduceFromSubsetSum (g x) = bitEncode xs := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  obtain ⟨xs, hx⟩ := h
  rw [eg, reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, hx, ef,
    Bool.eq_iff_iff, partitionDec_bitEncode]
  simp [schedulingToMinimizeWeightedCompletionTimeDec, (target_spec xs).1, target_correct]

end MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime
