/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobsDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# SAT reduces to multipurpose open-shop scheduling with three jobs

The reduction goes through PARTITION. For item lengths of total `2 * B`, each of three jobs
needs `B` time on a shared machine. Each of the two auxiliary jobs also needs `2 * B` time on
its own machine. To finish by `3 * B`, these jobs must take the first and last shared-machine
slots. The item job takes the middle slot, leaving two windows of length `B` for its items.
A partition fills both windows. Conversely, summing the disjoint item intervals in each window
recovers a partition.

The reduction writes the singleton machine sets and the three rows of processing times in
polynomial time. A malformed PARTITION input maps to a rejected string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobs

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage
  processingTime)

open Finset BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)

private def stageSets (n : ℕ) : List (List ℕ) :=
  (List.range n).map fun k => [k]

private abbrev gadget (B : ℕ) (xs : List ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  (xs.length + 3, stageSets (xs.length + 3),
    [B :: 0 :: 0 :: xs, B :: (2 * B) :: 0 :: List.replicate xs.length 0,
      B :: 0 :: (2 * B) :: List.replicate xs.length 0], 3 * B)

private theorem gadget_wellFormed (B : ℕ) (xs : List ℕ) : WellFormed (gadget B xs) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, rfl, ?_⟩, ?_⟩
  · obtain ⟨n, h⟩ : ∃ n, xs.length + 3 = n + 1 := ⟨xs.length + 2, rfl⟩
    simp [stageSets, h, List.range_succ]
  · simp [stageSets]
  · have hinj : Function.Injective (fun k : ℕ => ({k} : Finset ℕ)) := by
      intro a b h
      simpa using h
    simpa [gadget, stageSets, List.map_map, Function.comp_def] using
      List.nodup_range.map hinj
  · simp [stageSets, List.mem_cons]
  · simp [stageSets]

private abbrev col (B : ℕ) (xs : List ℕ) (k : ℕ) (hk : k < xs.length + 3) :
    Stage (gadget B xs) :=
  ⟨k, by simpa [gadget, stageSets] using hk⟩

private theorem stage_get (B : ℕ) (xs : List ℕ) (s : Stage (gadget B xs)) :
    (gadget B xs).2.1.get s = [s.val] := by
  obtain ⟨i, hi⟩ := s
  rw [List.get_eq_getElem]
  simp [stageSets]

private theorem duration (B : ℕ) (xs : List ℕ)
    (j : Job (gadget B xs)) (s : Stage (gadget B xs)) :
    processingTime (gadget B xs) j s =
      if s.val = 0 then B
      else if j.val = 0 then if 3 ≤ s.val then xs.getD (s.val - 3) 0 else 0
      else if s.val = j.val then 2 * B else 0 := by
  change Fin 3 at j
  rcases s with ⟨(_ | _ | _ | k), hk⟩ <;>
    fin_cases j <;>
    simp [processingTime, gadget, List.getD_eq_getElem?_getD,
      List.getElem?_getD_replicate_default_eq]

private abbrev interval (t d : ℕ) := Ico t (t + d)

private theorem interval_disjoint {t d u e : ℕ} :
    Disjoint (interval t d) (interval u e) ↔
      d = 0 ∨ e = 0 ∨ t + d ≤ u ∨ u + e ≤ t := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
    min_le_iff, le_max_iff, le_max_iff]
  omega

private theorem sum_le_window {ι : Type*} {T : Finset ι} {p σ : ι → ℕ} {lo hi : ℕ}
    (hd : (T : Set ι).PairwiseDisjoint fun j => interval (σ j) (p j))
    (hw : ∀ j ∈ T, interval (σ j) (p j) ⊆ Ico lo hi) :
    ∑ j ∈ T, p j ≤ hi - lo := by
  have hs : T.biUnion (fun j => interval (σ j) (p j)) ⊆ Ico lo hi := by
    intro t ht
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp ht
    exact hw j hj h
  simpa only [card_biUnion hd, Nat.card_Ico, Nat.add_sub_cancel_left] using card_le_card hs

private theorem packing_of_schedule {B : ℕ} (xs : List ℕ) (htotal : xs.sum = 2 * B)
    (hf : MultipurposeOpenShopThreeJobsFeasible (gadget B xs)) :
    ∃ S : Finset (Fin xs.length), ∑ i ∈ S, xs.get i = B := by
  by_cases hB : B = 0
  · exact ⟨∅, by simp [hB]⟩
  obtain ⟨σ, a, ⟨ha, hj, hm⟩, hb⟩ := hf
  let s₀ := col B xs 0 (by omega)
  let s₁ := col B xs 1 (by omega)
  let s₂ := col B xs 2 (by omega)
  let item (i : Fin xs.length) := col B xs (i.val + 3) (by omega)
  have end_le (j s) : σ j s + processingTime (gadget B xs) j s ≤ 3 * B :=
    (le_sup (f := fun t => σ j t + processingTime (gadget B xs) j t)
      (mem_univ s)).trans (hb j)
  have p₀ (j) : processingTime (gadget B xs) j s₀ = B := by simp [duration, s₀]
  have p₁ : processingTime (gadget B xs) 1 s₁ = 2 * B := by simp [duration, s₁]
  have p₂ : processingTime (gadget B xs) 2 s₂ = 2 * B := by simp [duration, s₂]
  have pi (i : Fin xs.length) : processingTime (gadget B xs) 0 (item i) = xs.get i := by
    simp [duration, item]
  have machine (j) : a j s₀ = ⟨0, by simp⟩ := by
    have h := ha j s₀
    rw [stage_get B xs] at h
    exact Fin.ext (List.mem_singleton.mp h)
  have common (j k : Job (gadget B xs)) (hne : j ≠ k) :
      σ j s₀ + B ≤ σ k s₀ ∨ σ k s₀ + B ≤ σ j s₀ := by
    have h := hm j s₀ k s₀ (fun h => hne (congrArg Prod.fst h))
      ((machine j).trans (machine k).symm)
    simpa [interval_disjoint, p₀, hB] using h
  have outer₁ : σ 1 s₀ = 0 ∨ σ 1 s₀ = 2 * B := by
    have h := hj 1 s₀ s₁ (by intro h; have := congrArg Fin.val h; simp [s₀, s₁] at this)
    simp only [interval_disjoint, p₀, p₁, hB, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, or_false] at h
    have h₁ := end_le 1 s₀
    have h₂ := end_le 1 s₁
    rw [p₀] at h₁
    rw [p₁] at h₂
    omega
  have outer₂ : σ 2 s₀ = 0 ∨ σ 2 s₀ = 2 * B := by
    have h := hj 2 s₀ s₂ (by intro h; have := congrArg Fin.val h; simp [s₀, s₂] at this)
    simp only [interval_disjoint, p₀, p₂, hB, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, or_false] at h
    have h₁ := end_le 2 s₀
    have h₂ := end_le 2 s₂
    rw [p₀] at h₁
    rw [p₂] at h₂
    omega
  have center : σ 0 s₀ = B := by
    have h₁ := common 0 1 (by decide : (0 : Fin 3) ≠ 1)
    have h₂ := common 0 2 (by decide : (0 : Fin 3) ≠ 2)
    have h₃ := common 1 2 (by decide : (1 : Fin 3) ≠ 2)
    have h₄ := end_le 0 s₀
    rw [p₀] at h₄
    omega
  let S : Finset (Fin xs.length) := univ.filter fun i => σ 0 (item i) + xs.get i ≤ B
  have pairwise (T : Finset (Fin xs.length)) :
      (T : Set (Fin xs.length)).PairwiseDisjoint fun i => interval (σ 0 (item i)) (xs.get i) := by
    intro i _ j _ hne
    have h := hj 0 (item i) (item j) (fun he => hne (Fin.ext (by
      have := congrArg Fin.val he
      change i.val + 3 = j.val + 3 at this
      omega)))
    simpa only [pi] using h
  have left := sum_le_window (pairwise S) (lo := 0) (hi := B) (by
    intro i hi
    exact Ico_subset_Ico (Nat.zero_le _) (by simpa [S] using hi))
  have right := sum_le_window (pairwise Sᶜ) (lo := 2 * B) (hi := 3 * B) (by
    intro i hi
    have hsep := hj 0 (item i) s₀ (by
      intro h
      have := congrArg Fin.val h
      change i.val + 3 = 0 at this
      omega)
    rw [pi, p₀, center, interval_disjoint] at hsep
    have hnot : ¬ σ 0 (item i) + xs.get i ≤ B := by simpa [S] using hi
    have hl := end_le 0 (item i)
    rw [pi] at hl
    by_cases hz : xs.get i = 0
    · rw [hz]
      simp [interval]
    · exact Ico_subset_Ico (by omega) hl)
  have hsum := sum_add_sum_compl S xs.get
  have ht : (∑ i : Fin xs.length, xs.get i) = xs.sum := Fin.sum_univ_getElem xs
  rw [ht] at hsum
  exact ⟨S, by omega⟩

private theorem place_items {B : ℕ} (xs : List ℕ) (S : Finset (Fin xs.length))
    (hS : ∑ i ∈ S, xs.get i = B) (hC : ∑ i ∈ Sᶜ, xs.get i = B) :
    ∃ t : Fin xs.length → ℕ,
      (∀ i, t i + xs.get i ≤ B ∨ 2 * B ≤ t i ∧ t i + xs.get i ≤ 3 * B) ∧
      (∀ i j, i ≠ j → Disjoint (interval (t i) (xs.get i)) (interval (t j) (xs.get j))) := by
  let part (i : Fin xs.length) := if i ∈ S then S else Sᶜ
  let offset (i : Fin xs.length) := if i ∈ S then 0 else 2 * B
  let prior (i : Fin xs.length) := (part i).filter (· < i)
  let t (i : Fin xs.length) := offset i + ∑ j ∈ prior i, xs.get j
  have own (i) : i ∈ part i := by by_cases hi : i ∈ S <;> simp [part, hi]
  have finish (i) : t i + xs.get i = offset i + ∑ j ∈ insert i (prior i), xs.get j := by
    rw [sum_insert (by simp [prior])]
    simp only [t]
    omega
  have load (i) : ∑ j ∈ insert i (prior i), xs.get j ≤ B := by
    have ht : ∑ j ∈ part i, xs.get j = B := by unfold part; split <;> assumption
    exact (sum_le_sum_of_subset (insert_subset (own i) (filter_subset _ _))).trans ht.le
  have window (i) : offset i ≤ t i ∧ t i + xs.get i ≤ offset i + B := by
    refine ⟨Nat.le_add_right .., ?_⟩
    rw [finish]
    exact Nat.add_le_add_left (load i) _
  have order (i j : Fin xs.length) (hij : i < j) (hside : i ∈ S ↔ j ∈ S) :
      t i + xs.get i ≤ t j := by
    have hpart : part i = part j := by simp [part, hside]
    have hoff : offset i = offset j := by simp [offset, hside]
    rw [finish, hoff]
    apply Nat.add_le_add_left
    apply sum_le_sum_of_subset
    apply insert_subset
    · exact mem_filter.mpr ⟨hpart ▸ own i, hij⟩
    · intro k hk
      obtain ⟨hk, hki⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hpart ▸ hk, hki.trans hij⟩
  refine ⟨t, ?_, ?_⟩
  · intro i
    have h := window i
    by_cases hi : i ∈ S <;> simp only [offset, hi, ↓reduceIte] at h <;> omega
  · intro i j hne
    rw [interval_disjoint]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr (Or.inr (Or.inl (order i j h (by simp [hi, hj]))))
      · exact Or.inr (Or.inr (Or.inr (order j i h (by simp [hi, hj]))))
    · have h₁ := window i
      have h₂ := window j
      simp only [offset, hi, hj, ↓reduceIte] at h₁ h₂
      omega
    · have h₁ := window i
      have h₂ := window j
      simp only [offset, hi, hj, ↓reduceIte] at h₁ h₂
      omega
    · rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr (Or.inr (Or.inl (order i j h (by simp [hi, hj]))))
      · exact Or.inr (Or.inr (Or.inr (order j i h (by simp [hi, hj]))))

-- Each entry records a start time and a duration. Stages after the first three
-- carry the partition items in job zero.
private def operation (B : ℕ) (items : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, 0 => (B, B)
  | 0, k + 3 => items k
  | 1, 0 => (0, B)
  | 1, 1 => (B, 2 * B)
  | 2, 0 => (2 * B, B)
  | 2, 2 => (0, 2 * B)
  | _, _ => (0, 0)

private abbrev occupied (op : ℕ × ℕ) := interval op.1 op.2

private theorem operation_bounds (B : ℕ) (items : ℕ → ℕ × ℕ)
    (hw : ∀ i, (items i).1 + (items i).2 ≤ B ∨
      2 * B ≤ (items i).1 ∧ (items i).1 + (items i).2 ≤ 3 * B)
    (hd : ∀ i k, i ≠ k → Disjoint (occupied (items i)) (occupied (items k))) :
    (∀ (j : Fin 3) s, (operation B items j s).1 + (operation B items j s).2 ≤ 3 * B) ∧
    (∀ (j : Fin 3) s u, s ≠ u →
      Disjoint (occupied (operation B items j s)) (occupied (operation B items j u))) ∧
    (∀ (j k : Fin 3), j ≠ k → ∀ s,
      Disjoint (occupied (operation B items j s)) (occupied (operation B items k s))) := by
  have sep (x y : ℕ × ℕ) : Disjoint (occupied x) (occupied y) ↔
      x.2 = 0 ∨ y.2 = 0 ∨ x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1 := interval_disjoint
  refine ⟨?_, ?_, ?_⟩
  · intro j s
    rcases s with (_ | _ | _ | i)
    all_goals try have hi := hw i
    all_goals fin_cases j <;> simp [operation] <;> omega
  · intro j s u hne
    rw [sep]
    fin_cases j <;> rcases s with (_ | _ | _ | i) <;> rcases u with (_ | _ | _ | k)
    all_goals try exact (hne rfl).elim
    all_goals try have hi := hw i
    all_goals try have hk := hw k
    all_goals try exact (sep _ _).mp (hd i k (fun e => hne (congrArg (· + 3) e)))
    all_goals simp [operation]
    all_goals omega
  · intro j k hne s
    rw [sep]
    fin_cases j <;> fin_cases k
    all_goals try exact (hne rfl).elim
    all_goals rcases s with (_ | _ | _ | i) <;> simp [operation]
    all_goals omega

private theorem schedule_of_packing {B : ℕ} (xs : List ℕ) (htotal : xs.sum = 2 * B)
    (S : Finset (Fin xs.length)) (hS : ∑ i ∈ S, xs.get i = B) :
    MultipurposeOpenShopThreeJobsFeasible (gadget B xs) := by
  have he := sum_add_sum_compl S xs.get
  have ht : (∑ i : Fin xs.length, xs.get i) = xs.sum := Fin.sum_univ_getElem xs
  rw [ht] at he
  obtain ⟨t, hw, hd⟩ := place_items xs S hS (by omega)
  let items (i : ℕ) := if h : i < xs.length then (t ⟨i, h⟩, xs[i]) else (0, 0)
  obtain ⟨bound, jobs, machines⟩ := operation_bounds B items (by
    intro i
    unfold items
    split
    · next h => exact hw ⟨i, h⟩
    · simp) (by
    intro i k hik
    by_cases hi : i < xs.length <;> by_cases hk : k < xs.length
    · simpa only [items, dite_eq_left hi, dite_eq_left hk, occupied, List.get_eq_getElem] using
        hd ⟨i, hi⟩ ⟨k, hk⟩ (fun e => hik (congrArg Fin.val e))
    all_goals simp [items, hi, hk, occupied, interval])
  have lengths (j : Job (gadget B xs)) (s : Stage (gadget B xs)) :
      (operation B items j s).2 = processingTime (gadget B xs) j s := by
    change Fin 3 at j
    obtain ⟨n, hn⟩ := s
    have hn' : n < xs.length + 3 := by simpa [gadget, stageSets] using hn
    rcases n with (_ | _ | _ | i)
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl
    · have hi : i < xs.length := by omega
      fin_cases j <;> simp [operation, duration, items, hi]
  refine ⟨fun j s => (operation B items j s).1,
    fun _ s => ⟨s.val, by simpa [gadget, stageSets] using s.isLt⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j s
    rw [stage_get B xs]
    exact List.mem_singleton.mpr rfl
  · intro j s u hne
    rw [← lengths j s, ← lengths j u]
    exact jobs j s u (fun h => hne (Fin.ext h))
  · intro j s k u hne hm
    have hsu : s.val = u.val := congrArg (fun m : Fin (xs.length + 3) => m.val) hm
    obtain rfl : s = u := Fin.ext hsu
    rw [← lengths j s, ← lengths k s]
    exact machines j k (fun e => hne (by rw [e])) s
  · intro j
    apply Finset.sup_le
    intro s _
    rw [← lengths j s]
    exact bound j s

private theorem gadget_feasible_iff {B : ℕ} (xs : List ℕ) (htotal : xs.sum = 2 * B) :
    MultipurposeOpenShopThreeJobsFeasible (gadget B xs) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = B := by
  have hs :
      (∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = B) ↔
        ∃ S : Finset (Fin xs.length), ∑ i ∈ S, xs.get i = B := by
    simpa [← List.ofFn_eq_map] using
      List.exists_sublist_map_sum_eq_iff (List.finRange xs.length) (List.nodup_finRange _)
        xs.get B
  rw [hs]
  exact ⟨packing_of_schedule xs htotal, fun ⟨S, hS⟩ => schedule_of_packing xs htotal S hS⟩

open Computability (encodeNat decodeNat decode_encodeNat)
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private theorem stageSets_succ (n : ℕ) : stageSets (n + 1) = stageSets n ++ [[n]] := by
  simp [stageSets, List.range_succ]

-- On each step one unary marker is consumed. The shrinking reserve pays for writing
-- a binary machine label while meeting the iteration theorem's uniform length bound.
private def reserve (w ctx : Bits) : Bits :=
  List.replicate (8 * (w.length + ctx.length + 5) ^ 2) false

private def labelState (w c ctx out : Bits) : Bits :=
  delimit w ++ (delimit c ++ (delimit ctx ++ (delimit (reserve w ctx) ++ out)))

private def labelsOut (s : Bits) : Bits := afterFrame (afterFrame (afterFrame (afterFrame s)))

private def nextLabel (s : Bits) : Bits :=
  let w := (firstFrame s).tail
  let c := firstFrame (afterFrame s)
  let ctx := firstFrame (afterFrame (afterFrame s))
  labelState w (encodeNat (decodeNat c + 1)) ctx (labelsOut s ++ delimit (delimit c))

private def writeLabel (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else if (nextLabel s).length ≤ s.length then nextLabel s else s

private theorem polyLabelsOut : IsPolyTime labelsOut :=
  polyAfterFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))

private theorem polyLabelState {w c ctx out : Bits → Bits}
    (hw : IsPolyTime w) (hc : IsPolyTime c) (ht : IsPolyTime ctx) (ho : IsPolyTime out) :
    IsPolyTime fun s => labelState (w s) (c s) (ctx s) (out s) := by
  have hp := (polyAppend hw ht).comp
    (polySize (Polynomial.C 8 * (Polynomial.X + Polynomial.C 5) ^ 2))
  have hr : IsPolyTime (fun s => reserve (w s) (ctx s)) := by
    simpa [Function.comp_def, reserve] using hp
  exact polyPack hw (polyPack hc (polyPack ht (polyPack hr ho)))

private theorem polyWriteLabel : IsPolyTime writeLabel := by
  have hc := polyAfterFrame.comp polyFirstFrame
  have ht := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hi : IsPolyTime (id : Bits → Bits) := isPolyTime_id
  have hinc := polyEncodeAdd hc (polyConst (encodeNat 1))
  simp only [decode_encodeNat] at hinc
  have hn : IsPolyTime nextLabel := polyLabelState (polyFirstFrame.comp polyTail) hinc ht
    (polyAppend polyLabelsOut (hc.comp (polyDelimit.comp polyDelimit)))
  have hg := (polyPair hi hn).comp polyLengthLe
  unfold writeLabel
  simpa only [Function.comp_apply, id_eq, decide_eq_true_eq] using
    polyIte (polyFirstFrame.comp polyIsEmpty) hi (polyIte hg hn hi)

private theorem writeLabel_step (b : Bool) (w ctx : Bits) (k : ℕ)
    (hk : k + w.length ≤ ctx.length + 3) :
    writeLabel (labelState (b :: w) (encodeNat k) ctx (bitEncode (stageSets k))) =
      labelState w (encodeNat (k + 1)) ctx (bitEncode (stageSets (k + 1))) := by
  let out := bitEncode (stageSets k)
  have hnew : bitEncode (stageSets (k + 1)) = out ++ delimit (delimit (encodeNat k)) := by
    change bitEncode (stageSets (k + 1)) = bitEncode (stageSets k) ++ _
    rw [stageSets_succ, bitEncode_eq_flatMap (stageSets k ++ [[k]]),
      bitEncode_eq_flatMap (stageSets k), List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bitEncode_eq_flatMap]
    rfl
  have hnext : nextLabel (labelState (b :: w) (encodeNat k) ctx out) =
      labelState w (encodeNat (k + 1)) ctx (bitEncode (stageSets (k + 1))) := by
    simp [nextLabel, labelState, labelsOut, decode_encodeNat, hnew]
  have hp : (reserve (b :: w) ctx).length =
      (reserve w ctx).length + 16 * (w.length + ctx.length + 5) + 8 := by
    simp only [reserve, List.length_replicate, List.length_cons]
    ring
  have hlen : (labelState w (encodeNat (k + 1)) ctx (bitEncode (stageSets (k + 1)))).length ≤
      (labelState (b :: w) (encodeNat k) ctx out).length := by
    rw [hnew]
    simp only [labelState, List.length_append, length_delimit, List.length_cons, hp]
    have := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le (k + 1)
    have := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le k
    omega
  have hguard : (nextLabel (labelState (b :: w) (encodeNat k) ctx out)).length ≤
      (labelState (b :: w) (encodeNat k) ctx out).length := hnext ▸ hlen
  unfold writeLabel
  rw [ite_eq_right (by simp [labelState]), ite_eq_left hguard]
  exact hnext

private theorem writeLabels_run (w ctx : Bits) (k t : ℕ) (ht : w.length ≤ t)
    (hk : k + w.length ≤ ctx.length + 3) :
    writeLabel^[t] (labelState w (encodeNat k) ctx (bitEncode (stageSets k))) =
      labelState [] (encodeNat (k + w.length)) ctx (bitEncode (stageSets (k + w.length))) := by
  induction w generalizing k t with
  | nil =>
    simp only [List.length_nil, Nat.add_zero]
    exact Function.iterate_fixed (by simp [writeLabel, labelState]) t
  | cons b w ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      simp only [List.length_cons] at ht hk ⊢
      rw [Function.iterate_succ_apply, writeLabel_step _ _ _ _ (by omega)]
      have hindex : k + 1 + w.length = k + (w.length + 1) := by omega
      rw [ih (k + 1) t (by omega) (by omega), hindex]

private def writeLabels (w : Bits) : Bits :=
  let s := labelState w (encodeNat 3) w (bitEncode (stageSets 3))
  writeLabel^[(bitEncode s).length + 1] s

private theorem polyWriteLabels : IsPolyTime writeLabels := by
  have hi : IsPolyTime (id : Bits → Bits) := isPolyTime_id
  have hiter := polyWriteLabel.iterate 0 (by
    intro s
    rw [length_bitEncode_bits, length_bitEncode_bits, writeLabel]
    split_ifs <;> omega)
  exact (polyLabelState hi (polyConst (encodeNat 3)) hi
    (polyConst (bitEncode (stageSets 3)))).comp hiter

private theorem writeLabels_eq (w : Bits) :
    writeLabels w = labelState [] (encodeNat (w.length + 3)) w
      (bitEncode (stageSets (w.length + 3))) := by
  unfold writeLabels
  rw [writeLabels_run _ _ _ _ (by
    simp only [length_bitEncode_bits, labelState, List.length_append, length_delimit]
    omega) (by omega)]
  rw [Nat.add_comm 3]

private def itemMarks : Bits → Bits := marks [false]

private theorem polyItemMarks : IsPolyTime itemMarks :=
  polyBlocks [] (fun _ => []) (fun _ => [false])

private theorem itemMarks_encode (xs : List ℕ) :
    itemMarks (bitEncode xs) = List.replicate xs.length false := by
  change marks [false] ((xs.map bitEncode).map delimit).flatten = _
  rw [marks_frames, List.length_map]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, ih]

private def assemble (x : Bits) : Bits :=
  let items := afterFrame x
  let B := firstFrame x
  let double := encodeNat (2 * decodeNat B)
  let limit := encodeNat (3 * decodeNat B)
  let zeros := itemMarks items
  let labels := writeLabels zeros
  let machines := firstFrame (afterFrame labels)
  let rows := delimit (delimit B ++ ([false, false] ++ items)) ++
    (delimit (delimit B ++ (delimit double ++ ([false] ++ zeros))) ++
      delimit (delimit B ++ ([false] ++ (delimit double ++ zeros))))
  delimit machines ++ (delimit (labelsOut labels) ++ (delimit rows ++ limit))

private theorem polyAssemble : IsPolyTime assemble := by
  have hi := polyAfterFrame
  have hb := polyFirstFrame
  have hd : IsPolyTime (fun x => encodeNat (2 * decodeNat (firstFrame x))) := by
    simpa only [two_mul] using polyEncodeAdd hb hb
  have hl : IsPolyTime (fun x => encodeNat (3 * decodeNat (firstFrame x))) := by
    have h := polyEncodeAdd hd hb
    simp only [decode_encodeNat] at h
    convert h using 2 with x
    congr 1
    omega
  have hz := hi.comp polyItemMarks
  have hg := hz.comp polyWriteLabels
  have hr₀ := polyPack hb (polyAppend (polyConst [false, false]) hi)
  have hr₁ := polyPack hb (polyPack hd (polyAppend (polyConst [false]) hz))
  have hr₂ := polyPack hb (polyAppend (polyConst [false]) (polyPack hd hz))
  exact polyPack (hg.comp (polyAfterFrame.comp polyFirstFrame))
    (polyPack (hg.comp polyLabelsOut)
      (polyPack (polyPack hr₀ (polyPack hr₁ (hr₂.comp polyDelimit))) hl))

private theorem assemble_encode (B : ℕ) (xs : List ℕ) :
    assemble (encodeSS xs B) = bitEncode (gadget B xs) := by
  have he : encodeSS xs B = delimit (encodeNat B) ++ bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    rfl
  have hz : bitEncode (List.replicate xs.length (0 : ℕ)) = List.replicate xs.length false := by
    rw [bitEncode_eq_flatMap]
    generalize xs.length = n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.flatMap_cons, ih]
      rfl
  rw [he]
  simp only [assemble, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, itemMarks_encode,
    writeLabels_eq, List.length_replicate, labelState, labelsOut]
  change _ = delimit (encodeNat (xs.length + 3)) ++
    (delimit (bitEncode (stageSets (xs.length + 3))) ++
      (delimit (bitEncode ([B :: 0 :: 0 :: xs,
        B :: (2 * B) :: 0 :: List.replicate xs.length 0,
        B :: 0 :: (2 * B) :: List.replicate xs.length 0] : List (List ℕ))) ++ encodeNat (3 * B)))
  rw [← hz]
  simp only [bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private def reducePartition (x : Bits) : Bits :=
  if (undelimitBlocks x).isSome then assemble (Partition.reduceToSubsetSum x) else []

private theorem polyReducePartition : IsPolyTime reducePartition :=
  polyIte polyUndelimitBlocksIsSome
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyAssemble) (polyConst [])

private theorem reducePartition_correct (x : Bits) :
    Partition.partitionDec x = multipurposeOpenShopThreeJobsDec (reducePartition x) := by
  classical
  have hd : (undelimitBlocks x).isSome = (bitDecode (α := List ℕ) x).isSome := by
    rw [decode_list_nat]
    cases undelimitBlocks x <;> rfl
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, h, reducePartition, hd, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  | some as =>
    have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    rw [Bool.eq_iff_iff]
    simpa only [reducePartition, hd, h, Option.isSome_some, ↓reduceIte,
      Partition.reduceToSubsetSum, assemble_encode, Partition.partitionDec,
      multipurposeOpenShopThreeJobsDec, bitDecode_bitEncode, decide_eq_true_eq,
      gadget_wellFormed, true_and, gadget_feasible_iff _ hsum] using
      Partition.feasible_iff_doubled_sublist as

/-- **SAT reduces to `OMPM|n = 3|C_max`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Section 10.2; Gonzalez and Sahni (1976);
Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopThreeJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopThreeJobsDec
    := by
  obtain ⟨f, hf, h⟩ :=
    Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨reducePartition ∘ f, hf.comp polyReducePartition,
    fun x => (h x).trans (reducePartition_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobs
