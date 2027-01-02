/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackDefs

import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to partially ordered knapsack

This module proves `satDec_polyManyOneRed_partiallyOrderedKnapsack` by composing
reductions through subset sum. The final instances have an empty order and equal
sizes and values. Zero entries are discarded, and zero targets receive a fixed
feasible instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem sum_pick {α : Type} (as : List α) (f : α → ℕ)
    (w : Fin as.length → Bool) :
    (∑ i, if w i then f (as.get i) else 0) =
      (SSVerify.pick (as.map f) (List.ofFn w)).sum := by
  induction as with
  | nil => simp [SSVerify.pick]
  | cons a as ih =>
    erw [Fin.sum_univ_succ
      (fun i : Fin (as.length + 1) => if w i then f ((a :: as).get i) else 0),
      List.ofFn_succ (n := as.length) (f := w)]
    change (if w 0 then f a else 0) +
      (∑ i, if w i.succ then f (as.get i) else 0) = _
    rw [ih]
    cases w 0 <;> simp [SSVerify.pick]

private theorem subset_sum_iff {α : Type} (as : List α) (f : α → ℕ) (t : ℕ) :
    (∃ S : Finset (Fin as.length), ∑ i ∈ S, f (as.get i) = t) ↔
      ∃ chosen : List ℕ, chosen.Sublist (as.map f) ∧ chosen.sum = t := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    let w : Fin as.length → Bool := fun i => decide (i ∈ S)
    refine ⟨SSVerify.pick (as.map f) (List.ofFn w), SSVerify.pick_sublist _ _, ?_⟩
    rw [← sum_pick]
    simpa [w, ← Finset.sum_filter] using hS
  · rintro ⟨chosen, hc, ht⟩
    obtain ⟨mask, hm, hp⟩ := SSVerify.exists_pick hc
    have hm' : mask.length = as.length := by simpa using hm
    let w : Fin as.length → Bool := fun i => mask.get (Fin.cast hm'.symm i)
    refine ⟨Finset.univ.filter fun i => w i, ?_⟩
    rw [Finset.sum_filter]
    rw [sum_pick]
    have hw : List.ofFn w = mask := by
      simpa [w] using (List.ofFn_congr hm' mask.get).symm.trans (List.ofFn_get mask)
    rw [hw, hp, ht]

private def diagonal (as : List ℕ) (t : ℕ) : PartiallyOrderedKnapsackInstance :=
  (as.map (fun a => (a, a)), [], t, t)

private theorem diagonal_wellFormed (as : List ℕ) (t : ℕ)
    (ha : ∀ a ∈ as, 0 < a) (ht : 0 < t) : WellFormed (diagonal as t) := by
  refine ⟨by simp [diagonal], ?_, ?_, ht, ht⟩
  · exact { irrefl := fun _ h => by simp [Precedes, diagonal] at h
            trans := fun _ _ _ h => by simp [Precedes, diagonal] at h }
  · simpa [diagonal] using ha

private theorem diagonal_feasible (as : List ℕ) (t : ℕ) :
    PartiallyOrderedKnapsackFeasible (diagonal as t) ↔
      ∃ chosen : List ℕ, chosen.Sublist as ∧ chosen.sum = t := by
  have hv (i : Fin (diagonal as t).1.length) :
      value (diagonal as t) i = size (diagonal as t) i := by
    have key : ∀ j : Fin (as.map (fun a => (a, a))).length,
        ((as.map (fun a => (a, a))).get j).2 = ((as.map (fun a => (a, a))).get j).1 := by
      intro j
      simp
    exact key i
  have hf : PartiallyOrderedKnapsackFeasible (diagonal as t) ↔
      ∃ S : Finset (Fin (diagonal as t).1.length), ∑ i ∈ S, size (diagonal as t) i = t := by
    simp only [PartiallyOrderedKnapsackFeasible, hv]
    constructor
    · rintro ⟨S, _, h₁, h₂⟩
      exact ⟨S, Nat.le_antisymm h₁ h₂⟩
    · rintro ⟨S, hS⟩
      exact ⟨S, by simp [Precedes, diagonal], hS.le, hS.ge⟩
  rw [hf]
  change (∃ S : Finset (Fin (as.map (fun a => (a, a))).length),
    ∑ i ∈ S, Prod.fst ((as.map (fun a => (a, a))).get i) = t) ↔ _
  rw [subset_sum_iff]
  simp [List.map_map, Function.comp_def]

private theorem sum_filter_positive (as : List ℕ) :
    (as.filter (fun a => 0 < a)).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : 0 < a
    · simp [ha, ih]
    · have : a = 0 := by omega
      simp [this, ih]

private theorem sublist_filter_positive (as : List ℕ) (t : ℕ) :
    (∃ chosen : List ℕ, chosen.Sublist (as.filter (fun a => 0 < a)) ∧ chosen.sum = t) ↔
      ∃ chosen : List ℕ, chosen.Sublist as ∧ chosen.sum = t := by
  constructor
  · rintro ⟨chosen, hc, ht⟩
    exact ⟨chosen, hc.trans (List.filter_sublist), ht⟩
  · rintro ⟨chosen, hc, ht⟩
    exact ⟨chosen.filter (fun a => 0 < a), hc.filter _, (sum_filter_positive chosen).trans ht⟩

private def state (remaining acc : List Bool) : List Bool :=
  delimit (delimit remaining) ++ acc

private theorem firstFrame_delimit' (p : List Bool) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

private def itemCode (p : List Bool) : List Bool :=
  if p.isEmpty then [] else delimit (delimit p ++ p)

private def step (s : List Bool) : List Bool :=
  let r := firstFrame (firstFrame s)
  state (afterFrame r) (afterFrame s ++ itemCode (firstFrame r))

private theorem poly_step : IsPolyTime step := by
  have hr := polyFirstFrame.comp polyFirstFrame
  have hp := hr.comp polyFirstFrame
  have hi' : IsPolyTime itemCode := by
    apply polyIte polyIsEmpty (polyConst [])
    exact (polyAppend polyDelimit
      (show IsPolyTime (fun x : List Bool => x) from
        ⟨Turing.idComputableInPolyTime bitEncode⟩)).comp polyDelimit
  exact polyPack ((hr.comp polyAfterFrame).comp polyDelimit)
    (polyAppend polyAfterFrame (hp.comp hi'))

private theorem length_step (s : List Bool) : (step s).length ≤ s.length + 6 := by
  have h₁ := length_frames s
  have h₂ := length_frames (firstFrame s)
  have h₃ := length_frames (firstFrame (firstFrame s))
  simp only [step, state, List.length_append, length_delimit]
  unfold itemCode
  split <;> simp only [List.length_nil, List.length_append, length_delimit] <;> omega

private def items (x : List Bool) : List Bool :=
  let s := state (field false true x) []
  afterFrame (step^[(bitEncode s).length + 1] s)

private theorem poly_items : IsPolyTime items := by
  have hi : IsPolyTime (fun x => state (field false true x) []) :=
    polyPack ((polyField false true).comp polyDelimit) (polyConst [])
  have hl := (poly_step.iterate 18 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_step s
    omega))
  exact (hi.comp hl).comp polyAfterFrame

private def row (as : List ℕ) : List Bool :=
  as.flatMap (fun a => delimit (encodeNat a))

private theorem step_state (as : List ℕ) (acc : List Bool) :
    step (state (row as) acc) =
      match as with
      | [] => state [] acc
      | a :: rest => state (row rest) (acc ++ itemCode (encodeNat a)) := by
  cases as with
  | nil =>
    change step (delimit (delimit []) ++ acc) = state [] acc
    simp [step, firstFrame_delimit', itemCode]
  | cons a as =>
    change step (delimit (delimit (delimit (encodeNat a) ++ row as)) ++ acc) =
      state (row as) (acc ++ itemCode (encodeNat a))
    simp only [step, firstFrame_delimit, firstFrame_delimit', afterFrame_delimit]

private theorem itemCode_nat (a : ℕ) :
    itemCode (encodeNat a) =
      if 0 < a then delimit (bitEncode ((a, a) : ℕ × ℕ)) else [] := by
  have hz : (encodeNat a).isEmpty = true ↔ a = 0 := by
    rw [List.isEmpty_iff]
    constructor
    · intro h
      have h' := decode_encodeNat a
      rw [h] at h'
      exact h'.symm.trans rfl
    · rintro rfl
      rfl
  unfold itemCode
  by_cases ha : 0 < a
  · rw [ite_eq_right (by simpa [hz] using (show a ≠ 0 by omega)), ite_eq_left ha]
    rfl
  · rw [ite_eq_left (hz.mpr (by omega)), ite_eq_right ha]

private theorem iterate_state (as : List ℕ) (acc : List Bool) (n : ℕ)
    (hn : as.length ≤ n) :
    step^[n] (state (row as) acc) =
      state [] (acc ++ bitEncode ((as.filter (fun a => 0 < a)).map (fun a => (a, a)))) := by
  induction n generalizing as acc with
  | zero =>
    have : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst as
    change state [] acc = state [] (acc ++ [])
    rw [List.append_nil]
  | succ n ih =>
    rw [Function.iterate_succ_apply, step_state]
    cases as with
    | nil => simpa [row] using ih [] acc (by simp)
    | cons a as =>
      rw [ih as (acc ++ itemCode (encodeNat a)) (by simpa using hn)]
      rw [itemCode_nat]
      by_cases ha : 0 < a
      · simp only [ha, ↓reduceIte, List.filter_cons, decide_true, List.map_cons]
        congr 1
        change (acc ++ delimit (bitEncode (a, a))) ++ _ = acc ++ (delimit _ ++ _)
        exact List.append_assoc ..
      · simp [ha]

private theorem items_encode (as : List ℕ) (t : ℕ) :
    items (encodeSS as t) =
      bitEncode ((as.filter (fun a => 0 < a)).map (fun a => (a, a))) := by
  have hi : field false true (encodeSS as t) = row as := by
    simp [encodeSS, field_delimit, row]
  unfold items
  dsimp only
  rw [hi]
  rw [iterate_state as [] _]
  · simp [state]
  · have h := length_le_length_flatten_delimit (as.map encodeNat)
    simp only [List.length_map] at h
    have hr : row as = ((as.map encodeNat).map delimit).flatten := by
      simp [row, List.flatMap_def, Function.comp_def]
    rw [← hr] at h
    simp [state, length_bitEncode_bits]
    omega

private def translate (x : List Bool) : List Bool :=
  if (field true false x).isEmpty then bitEncode (diagonal [1] 1)
  else delimit (items x) ++ false :: (delimit (field true false x) ++ field true false x)

private theorem poly_translate : IsPolyTime translate := by
  apply polyIte ((polyField true false).comp polyIsEmpty) (polyConst _)
  exact polyAppend (poly_items.comp polyDelimit)
    (polyAppend (polyConst [false]) (polyPack (polyField true false) (polyField true false)))

private theorem translate_encode (as : List ℕ) (t : ℕ) (ht : 0 < t) :
    translate (encodeSS as t) = bitEncode (diagonal (as.filter (fun a => 0 < a)) t) := by
  have hne : (encodeNat t).isEmpty ≠ true := by
    intro h
    have := (decodeNat_eq_zero_iff (encodeNat t)).mpr (List.isEmpty_iff.mp h)
    have he : t = 0 := by simpa using this
    exact ht.ne' he
  simp only [translate, encodeSS, field_delimit, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, ite_eq_right hne]
  rw [← encodeSS, items_encode]
  rfl

private theorem translate_correct (as : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS as t) = partiallyOrderedKnapsackDec (translate (encodeSS as t)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [subsetSumDec_encodeSS_eq_true]
  by_cases ht : 0 < t
  · rw [translate_encode as t ht]
    have hw := diagonal_wellFormed (as.filter (fun a => 0 < a)) t
      (by intro a ha; exact of_decide_eq_true (List.mem_filter.mp ha).2) ht
    simp only [partiallyOrderedKnapsackDec, bitDecode_bitEncode, decide_eq_true_eq,
      hw, true_and, diagonal_feasible, sublist_filter_positive]
  · have ht : t = 0 := by omega
    subst t
    simp only [translate, encodeSS, field_delimit, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    change (∃ chosen : List ℕ, chosen.Sublist as ∧ chosen.sum = 0) ↔
      partiallyOrderedKnapsackDec (bitEncode (diagonal [1] 1)) = true
    have hw := diagonal_wellFormed [1] 1 (by simp) (by decide)
    simp only [partiallyOrderedKnapsackDec, bitDecode_bitEncode, decide_eq_true_eq, hw,
      true_and, diagonal_feasible]
    exact ⟨fun _ => ⟨[1], List.Sublist.refl _, rfl⟩, fun _ => ⟨[], List.nil_sublist _, rfl⟩⟩

private theorem subset_sum_reduction :
    PolyManyOneRed vertexCoverDec partiallyOrderedKnapsackDec := by
  refine ⟨translate ∘ reduceSS, isPolyTime_reduceSS.comp poly_translate, fun x => ?_⟩
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS, Function.comp_apply]
  have hr : ∃ as t, reduceSS x = encodeSS as t := by
    unfold reduceSS
    split
    · split
      · exact ⟨_, _, rfl⟩
      · exact ⟨[], 1, rfl⟩
    · exact ⟨[], 1, rfl⟩
  obtain ⟨as, t, hr⟩ := hr
  rw [hr]
  exact translate_correct as t

end Helpers

/-- **SAT reduces to PARTIALLY ORDERED KNAPSACK.** The reduction is polynomial-time and preserves
the decision on every bit string.

Underlying hardness: Johnson and Niemi (1983), as stated in Kolliopoulos and Steiner,
*Partially-ordered knapsack and applications to scheduling*, §1, the paragraph stating that
partially ordered knapsack is strongly NP-complete even when the partial order is bipartite. -/
public theorem satDec_polyManyOneRed_partiallyOrderedKnapsack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partiallyOrderedKnapsackDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.PolyManyOneRed.trans
      (Cslib.Complexity.PolyManyOneRed.trans
        Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
        Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec)
      Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec)
    subset_sum_reduction

end MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack
