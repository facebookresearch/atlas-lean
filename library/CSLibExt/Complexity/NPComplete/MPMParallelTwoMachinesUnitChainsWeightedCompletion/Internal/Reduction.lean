/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact 4-bin packing to `PMPM2|chains; p_i=1|Σw_iC_i`

Internal Stage 1 combinatorial reduction from exact 4-bin packing (`ExactFourBin`) to
`PMPM2|chains; p_i=1|Σw_iC_i` (`toMPM`), with well-formedness and feasibility equivalence.

The reduction from exact 4-bin packing (skeleton chain of length `p * (B + 8)`, item chains
`1 -> 2^a -> 1`, weights `W` and `W + 1`, and objective bound `K`) is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
namespace Internal

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open MultipurposeParallelTwoMachinesUnitChainsMakespan
  (MultipurposeParallelTwoMachinesUnitChainsMakespanInstance IsChains)

-- Stage 1: Exact 4-bin packing to `PMPM2|chains; p_i=1|Σw_iC_i`.

-- Exact 4-bin packing: a list `as` admits a partition into `p` bins of size `4` and sum `B`.
def ExactFourBin (p B : ℕ) (as : List ℕ) : Prop :=
  ∃ bin : Fin as.length → Fin p,
    (∀ q : Fin p, (Finset.univ.filter fun i => bin i = q).card = 4) ∧
    (∀ q : Fin p, (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) = B)

-- A single unit-time job eligible only on machine `1`.
def job1 : List (ℕ × List ℕ) := [(1, [1])]

-- A single unit-time job eligible only on machine `2`.
def job2 : List (ℕ × List ℕ) := [(1, [2])]

-- One period of the skeleton chain: `4` jobs on machine `2`, `B` on machine `1`, `4` on `2`.
def skelPeriod (B : ℕ) : List (List (ℕ × List ℕ)) :=
  List.replicate 4 job2 ++ List.replicate B job1 ++ List.replicate 4 job2

-- The skeleton chain of length `p * (B + 8)`.
def skelJobs (p B : ℕ) : List (List (ℕ × List ℕ)) :=
  (List.replicate p (skelPeriod B)).flatten

-- The job chain `1 → 2^a → 1` for an item of size `a`.
def itemJobChain (a : ℕ) : List (List (ℕ × List ℕ)) :=
  job1 :: (List.replicate a job2 ++ [job1])

-- All item chains concatenated.
def itemJobs (as : List ℕ) : List (List (ℕ × List ℕ)) :=
  as.flatMap itemJobChain

-- All jobs of `toMPM p B as`: length `p * (B + 8) + as.sum + 2 * as.length`
-- (which equals `2 * p * (B + 8)` when `as.length = 4 * p` and `as.sum = p * B`).
def allJobs (p B : ℕ) (as : List ℕ) : List (List (ℕ × List ℕ)) :=
  skelJobs p B ++ itemJobs as

-- Arc bitmask for the skeleton chain: `p * (B + 8) - 1` ones followed by `false`
-- (requires `1 ≤ p` so the skeleton is nonempty and ends with the trailing separator `false`).
def skelMask (p B : ℕ) : List Bool :=
  List.replicate (p * (B + 8) - 1) true ++ [false]

-- Arc bitmask for the item chains: for each item `a`, `a + 1` ones followed by `false`.
def itemMask (as : List ℕ) : List Bool :=
  as.flatMap fun a => List.replicate (a + 1) true ++ [false]

-- Combined arc bitmask of length `max (p * (B + 8)) 1 + as.sum + 2 * as.length`
-- (which equals `2 * p * (B + 8)` when `1 ≤ p`, `as.length = 4 * p`, and `as.sum = p * B`).
def arcMask (p B : ℕ) (as : List ℕ) : List Bool :=
  skelMask p B ++ itemMask as

-- Precedence arcs `(j, j + 1)` emitted at each `true` position of a bitmask starting at `j`.
def arcsFrom (j : ℕ) : List Bool → List (ℕ × ℕ)
  | [] => []
  | b :: bs => if b then (j, j + 1) :: arcsFrom (j + 1) bs else arcsFrom (j + 1) bs

-- Precedence arcs of the `toMPM` instance.
def allArcs (p B : ℕ) (as : List ℕ) : List (ℕ × ℕ) :=
  arcsFrom 0 (arcMask p B as)

-- Base job weight `W = 4 * p * T + 1` ensuring zero idle time.
def mpmW (p B : ℕ) : ℕ :=
  4 * p * (p * (B + 8)) + 1

-- Target closing-job completion sum `K* = 2 * (B + 8) * p * (p - 1) + p * (4 * B + 26)`.
def mpmKstar (p B : ℕ) : ℕ :=
  2 * (B + 8) * p * (p - 1) + p * (4 * B + 26)

-- Objective bound `K = W * T * (T + 1) + K*` for `toMPM`.
def mpmK (p B : ℕ) : ℕ :=
  let T := p * (B + 8)
  mpmW p B * T * (T + 1) + mpmKstar p B

-- Job weights of `toMPM`: `W` on every job except the closing job of each item (`W + 1`).
def allWeights (p B : ℕ) (as : List ℕ) : List ℕ :=
  let W := mpmW p B
  List.replicate (p * (B + 8)) W ++
    as.flatMap fun a => List.replicate (a + 1) W ++ [W + 1]

-- The `PMPM2|chains; p_i=1|Σw_iC_i` instance constructed from a 4-bin packing instance.
-- Domain hypotheses: `1 ≤ p`, `as.length = 4 * p`, and `as.sum = p * B` for `toMPM_wellFormed`;
-- additionally `∀ a ∈ as, 0 < a` (positive item sizes) for `toMPM_feasible_iff`, because zero-size
-- items can make the raw scheduling instance feasible when no exact 4-bin packing exists.
def toMPM (p B : ℕ) (as : List ℕ) :
    MPMParallelTwoMachinesUnitChainsWeightedCompletionInstance :=
  (((2, allJobs p B as, mpmK p B), allArcs p B as), allWeights p B as)

private theorem length_skelJobs (p B : ℕ) : (skelJobs p B).length = p * (B + 8) := by
  simp [skelJobs, skelPeriod, List.length_flatten, List.map_replicate, List.sum_replicate]

private theorem length_itemJobs (as : List ℕ) :
    (itemJobs as).length = as.sum + 2 * as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [itemJobs, List.flatMap_cons, List.length_append, itemJobChain, List.length_cons,
      List.length_replicate, List.sum_cons]
    change a + 1 + 1 + (itemJobs as).length = _
    rw [ih]; omega

private theorem length_allJobs (p B : ℕ) (as : List ℕ)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (allJobs p B as).length = 2 * (p * (B + 8)) := by
  simp only [allJobs, List.length_append, length_skelJobs, length_itemJobs, hlen, hsum]
  ring

private theorem length_itemMask (as : List ℕ) :
    (itemMask as).length = as.sum + 2 * as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [itemMask, List.flatMap_cons, List.length_append, List.length_replicate,
      List.sum_cons, List.length_cons]
    change a + 1 + 1 + (itemMask as).length = _
    rw [ih]; omega

private theorem length_arcMask (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (arcMask p B as).length = 2 * (p * (B + 8)) := by
  have hT : 1 ≤ p * (B + 8) := by nlinarith
  have hmul : p * (B + 8) = p * B + 8 * p := by ring
  simp only [arcMask, skelMask, List.length_append, List.length_replicate, List.length_singleton,
    length_itemMask, hlen, hsum]
  omega

private theorem length_allWeights (p B : ℕ) (as : List ℕ)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (allWeights p B as).length = 2 * (p * (B + 8)) := by
  have hflat : ∀ l : List ℕ,
      (l.flatMap fun a => List.replicate (a + 1) (mpmW p B) ++ [mpmW p B + 1]).length =
        l.sum + 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, List.sum_cons]
      omega
  simp only [allWeights, List.length_append, List.length_replicate, hflat, hlen, hsum]
  ring

private theorem mem_arcsFrom_iff (j : ℕ) (bs : List Bool) (e : ℕ × ℕ) :
    e ∈ arcsFrom j bs ↔ ∃ k : ℕ, ∃ hk : k < bs.length, e = (j + k, j + k + 1) ∧ bs[k] = true := by
  induction bs generalizing j with
  | nil => simp [arcsFrom]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [arcsFrom, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨k, hk, he, hb⟩
        exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using he,
          by simpa using hb⟩
      · rintro ⟨k, hk, he, hb⟩
        cases k with
        | zero => simp at hb
        | succ k =>
          exact ⟨k, by simp at hk; omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using he,
            by simpa using hb⟩
    | true =>
      simp only [arcsFrom, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, hk, he, hb⟩)
        · exact ⟨0, by simp, by simp, by simp⟩
        · exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using he,
            by simpa using hb⟩
      · rintro ⟨k, hk, he, hb⟩
        cases k with
        | zero => left; simpa using he
        | succ k =>
          right
          exact ⟨k, by simp at hk; omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using he,
            by simpa using hb⟩

private theorem getLast_itemMask (as : List ℕ) (hne : as ≠ []) :
    (itemMask as).getLast (by
      intro h
      have := congrArg List.length h
      rw [length_itemMask] at this
      cases as with
      | nil => exact hne rfl
      | cons _ _ => simp at this) = false := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [itemMask]
    | cons a' as' =>
      have hne' : a' :: as' ≠ [] := List.cons_ne_nil _ _
      have hlen' : itemMask (a' :: as') ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [length_itemMask] at this
        simp at this
      simpa [itemMask, List.getLast_append_of_ne_nil _ hlen'] using ih hne'

private theorem getLast_arcMask_false (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) :
    ∀ h : (arcMask p B as).length > 0, (arcMask p B as)[(arcMask p B as).length - 1]'(by omega) =
      false := by
  intro _
  have hne : as ≠ [] := by intro h; simp [h] at hlen; omega
  have hneI : itemMask as ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [length_itemMask] at this
    cases as with
    | nil => exact hne rfl
    | cons _ _ => simp at this
  have hneA : arcMask p B as ≠ [] := by simp [arcMask, hneI]
  rw [← List.getLast_eq_getElem hneA]
  simpa [arcMask, List.getLast_append_of_ne_nil _ hneI] using getLast_itemMask as hne

private theorem arcsFrom_step_only {N : ℕ} {bs : List Bool}
    (hlen : bs.length = N)
    (hlast : ∀ h : 0 < bs.length, bs[bs.length - 1]'(by omega) = false) :
    (∀ e ∈ arcsFrom 0 bs, e.2 = e.1 + 1 ∧ e.2 < N) := by
  intro e he
  obtain ⟨k, hk, rfl, hb⟩ := (mem_arcsFrom_iff 0 bs e).1 he
  simp only [Nat.zero_add, true_and]
  by_contra hge
  have hk' : k = bs.length - 1 := by omega
  have hfalse := hlast (by omega)
  subst hk'
  rw [hb] at hfalse
  exact Bool.noConfusion hfalse

private theorem precWellFormed_and_isChains_of_step
    {i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance}
    (hstep : ∀ e ∈ i.2, e.2 = e.1 + 1 ∧ e.2 < i.1.2.1.length) :
    PrecWellFormed i.1.2.1.length i.2 ∧ IsChains i := by
  have hlt : ∀ a b : Fin i.1.2.1.length, Relation.TransGen (Prec i.2) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => have := hstep _ hab; omega
    | tail _ hbc ih => have := hstep _ hbc; omega
  have hpwf : PrecWellFormed i.1.2.1.length i.2 := by
    refine ⟨fun e he => ?_, fun j hc => lt_irrefl _ (hlt j j hc)⟩
    have := hstep e he; omega
  have himm : ∀ a b : Fin i.1.2.1.length, ImmediatePredecessor i.2 a b → (b : ℕ) = a + 1 := by
    intro a b hab
    obtain ⟨c, hac, hcb⟩ := Relation.TransGen.head'_iff.1 hab.1
    have hca : (c : ℕ) = a + 1 := (hstep _ hac).1
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hcb with rfl | hcb
    · exact hca
    · exact absurd ⟨Relation.TransGen.single hac, hcb⟩ (hab.2 c)
  refine ⟨hpwf, ⟨fun j a b ha hb => Fin.ext (by have := himm j a ha; have := himm j b hb; omega),
    fun j a b ha hb => Fin.ext (by have := himm a j ha; have := himm b j hb; omega)⟩⟩

private theorem mem_allJobs_eq (p B : ℕ) (as : List ℕ) (job : List (ℕ × List ℕ))
    (hj : job ∈ allJobs p B as) : job = job1 ∨ job = job2 := by
  simp only [allJobs, List.mem_append, skelJobs, List.mem_flatten, List.mem_replicate,
    itemJobs, List.mem_flatMap] at hj
  rcases hj with ⟨l, ⟨_, rfl⟩, hl⟩ | ⟨a, _, ha⟩
  · simp only [skelPeriod, List.mem_append, List.mem_replicate] at hl
    rcases hl with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [itemJobChain, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ⟨_, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

-- The `toMPM` instance is well formed whenever `p ≥ 1`, `as.length = 4 * p`, and `as.sum = p * B`.
theorem toMPM_wellFormed (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    WellFormed (toMPM p B as) := by
  have hjlen := length_allJobs p B as hlen hsum
  have hmlen := length_arcMask p B as hp hlen hsum
  have hwlen := length_allWeights p B as hlen hsum
  have hstep := arcsFrom_step_only (N := (allJobs p B as).length)
    (bs := arcMask p B as) (hmlen.trans hjlen.symm) (getLast_arcMask_false p B as hp hlen)
  obtain ⟨hpwf, hch⟩ := precWellFormed_and_isChains_of_step (i := (toMPM p B as).1) hstep
  refine ⟨⟨⟨rfl, ?_, ?_, ?_⟩, ?_, hpwf, hch⟩, hwlen.trans hjlen.symm⟩
  · intro job hj
    rcases mem_allJobs_eq p B as job hj with rfl | rfl <;> decide
  · intro job hj o ho
    rcases mem_allJobs_eq p B as job hj with rfl | rfl
    · simp only [job1, List.mem_singleton] at ho; subst ho; decide
    · simp only [job2, List.mem_singleton] at ho; subst ho; decide
  · intro job hj o ho M hM
    rcases mem_allJobs_eq p B as job hj with rfl | rfl
    · simp only [job1, List.mem_singleton] at ho; subst ho
      simp only [List.mem_singleton] at hM; subst hM
      change 1 ≤ 1 ∧ 1 ≤ 2; decide
    · simp only [job2, List.mem_singleton] at ho; subst ho
      simp only [List.mem_singleton] at hM; subst hM
      change 1 ≤ 2 ∧ 2 ≤ 2; decide
  · intro job hj
    rcases mem_allJobs_eq p B as job hj with rfl | rfl <;> decide

-- Indexing helpers for `toMPM`.

private def itemBase (p B : ℕ) (as : List ℕ) (i : ℕ) : ℕ :=
  p * (B + 8) + ((as.take i).map (· + 2)).sum

private theorem itemBase_zero (p B : ℕ) (as : List ℕ) :
    itemBase p B as 0 = p * (B + 8) := by
  simp [itemBase]

private theorem itemBase_succ (p B : ℕ) (as : List ℕ) {i : ℕ} (hi : i < as.length) :
    itemBase p B as (i + 1) = itemBase p B as i + (as[i] + 2) := by
  simp only [itemBase, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton, Nat.add_assoc]

private theorem itemBase_length (p B : ℕ) (as : List ℕ) :
    itemBase p B as as.length = p * (B + 8) + as.sum + 2 * as.length := by
  have h : (as.map (· + 2)).sum = as.sum + 2 * as.length := by
    induction as with
    | nil => rfl
    | cons a as ih => simp [ih]; omega
  simp [itemBase, h, Nat.add_assoc]

private theorem itemBase_mono (p B : ℕ) (as : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    itemBase p B as i ≤ itemBase p B as j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < as.length
    · rw [itemBase_succ p B as hm]; omega
    · simp only [itemBase, List.take_of_length_le (show as.length ≤ m by omega),
        List.take_of_length_le (show as.length ≤ m + 1 by omega)] at ih ⊢
      exact ih

private theorem skelJobs_getElem (p B t : ℕ) (ht : t < p * (B + 8)) :
    (skelJobs p B)[t]'(by rw [length_skelJobs]; exact ht) =
      if 4 ≤ t % (B + 8) ∧ t % (B + 8) < 4 + B then job1 else job2 := by
  have hG : 0 < B + 8 := by omega
  have hperLen : (skelPeriod B).length = B + 8 := by simp [skelPeriod]
  have hflat : ∀ (k : ℕ) (l : List (List (ℕ × List ℕ))) (idx : ℕ) (hl : l.length = B + 8)
      (hidx : idx < k * (B + 8)),
      ((List.replicate k l).flatten)[idx]'(by
        simp [List.length_flatten, List.map_replicate, List.sum_replicate, hl, hidx]) =
      l[idx % (B + 8)]'(by rw [hl]; exact Nat.mod_lt idx hG) := by
    intro k l idx hl hidx
    induction k generalizing idx with
    | zero => simp at hidx
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons]
      by_cases hlt : idx < B + 8
      · rw [List.getElem_append_left (by rw [hl]; exact hlt)]
        congr 1
        exact (Nat.mod_eq_of_lt hlt).symm
      · rw [List.getElem_append_right (by rw [hl]; omega)]
        have hidx' : idx - (B + 8) < k * (B + 8) := by
          have : (k + 1) * (B + 8) = k * (B + 8) + (B + 8) := by ring
          omega
        have hmod : (idx - (B + 8)) % (B + 8) = idx % (B + 8) := by
          conv_rhs => rw [show idx = (idx - (B + 8)) + (B + 8) by omega]
          simp
        simpa only [hl, hmod] using ih (idx - (B + 8)) hidx'
  unfold skelJobs
  rw [hflat p (skelPeriod B) t hperLen ht]
  simp only [skelPeriod]
  set r := t % (B + 8)
  split_ifs with hcond
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega), List.getElem_replicate]
  · by_cases h1 : r < 4
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

private theorem flatMap_getElem_of_take {α β : Type} (f : α → List β) (xs : List α)
    (i : ℕ) (hi : i < xs.length) (k : ℕ) (hk : k < (f xs[i]).length) :
    (xs.flatMap f)[((xs.take i).map (fun x => (f x).length)).sum + k]'(by
      have hsplit : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
        simp [List.take_append_drop]
      conv_rhs => rw [hsplit]
      simp only [List.flatMap_append, List.flatMap_cons, List.length_append, List.length_flatMap]
      omega) = (f xs[i])[k]'hk := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
        List.getElem_cons_zero]
      exact List.getElem_append_left hk
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.getElem_cons_succ, Nat.add_assoc]
      rw [List.getElem_append_right (by omega)]
      simpa only [Nat.add_sub_cancel_left] using ih i (by simpa using hi) hk

private theorem itemBase_lt_two_T (p B : ℕ) (as : List ℕ) {i : ℕ} (hi : i < as.length)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    itemBase p B as i + as[i] + 2 ≤ 2 * (p * (B + 8)) := by
  have hb := itemBase_mono p B as (show i + 1 ≤ as.length by omega)
  rw [itemBase_succ p B as hi, itemBase_length, hlen, hsum] at hb
  have hmul : p * (B + 8) = p * B + 8 * p := by ring
  omega

private theorem itemJobs_getElem_open (p B : ℕ) (as : List ℕ) {i : ℕ} (hi : i < as.length)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (allJobs p B as)[itemBase p B as i]'(by
      have := itemBase_lt_two_T p B as hi hlen hsum
      rw [length_allJobs p B as hlen hsum]; omega) = job1 := by
  have hsk : (skelJobs p B).length = p * (B + 8) := length_skelJobs p B
  simp only [allJobs, itemBase]
  rw [List.getElem_append_right (by rw [hsk]; omega)]
  have hsub : p * (B + 8) + ((as.take i).map (· + 2)).sum - (skelJobs p B).length =
      ((as.take i).map (fun a => (itemJobChain a).length)).sum + 0 := by
    have hmap : (fun a => (itemJobChain a).length) = (· + 2) := by
      funext a; simp [itemJobChain]
    rw [hsk, hmap]; omega
  have hget := flatMap_getElem_of_take itemJobChain as i hi 0 (by simp [itemJobChain])
  have h0 : (itemJobChain as[i])[0]'(by simp [itemJobChain]) = job1 := rfl
  simpa only [itemJobs, hsub, h0] using hget

private theorem itemJobs_getElem_mid (p B : ℕ) (as : List ℕ) {i r : ℕ}
    (hi : i < as.length) (hr : r < as[i])
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (allJobs p B as)[itemBase p B as i + 1 + r]'(by
      have := itemBase_lt_two_T p B as hi hlen hsum
      rw [length_allJobs p B as hlen hsum]; omega) = job2 := by
  have hsk : (skelJobs p B).length = p * (B + 8) := length_skelJobs p B
  simp only [allJobs, itemBase]
  rw [List.getElem_append_right (by rw [hsk]; omega)]
  have hsub : p * (B + 8) + ((as.take i).map (· + 2)).sum + 1 + r - (skelJobs p B).length =
      ((as.take i).map (fun a => (itemJobChain a).length)).sum + (1 + r) := by
    have hmap : (fun a => (itemJobChain a).length) = (· + 2) := by
      funext a; simp [itemJobChain]
    rw [hsk, hmap]; omega
  have hget := flatMap_getElem_of_take itemJobChain as i hi (1 + r) (by simp [itemJobChain]; omega)
  have hmid : (itemJobChain as[i])[1 + r]'(by simp [itemJobChain]; omega) = job2 := by
    simp only [itemJobChain, show 1 + r = r + 1 by omega, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hr]), List.getElem_replicate]
  simpa only [itemJobs, hsub, hmid] using hget

private theorem itemJobs_getElem_close (p B : ℕ) (as : List ℕ) {i : ℕ} (hi : i < as.length)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (allJobs p B as)[itemBase p B as i + as[i] + 1]'(by
      have := itemBase_lt_two_T p B as hi hlen hsum
      rw [length_allJobs p B as hlen hsum]; omega) = job1 := by
  have hsk : (skelJobs p B).length = p * (B + 8) := length_skelJobs p B
  simp only [allJobs, itemBase]
  rw [List.getElem_append_right (by rw [hsk]; omega)]
  have hsub : p * (B + 8) + ((as.take i).map (· + 2)).sum + as[i] + 1 - (skelJobs p B).length =
      ((as.take i).map (fun a => (itemJobChain a).length)).sum + (as[i] + 1) := by
    have hmap : (fun a => (itemJobChain a).length) = (· + 2) := by
      funext a; simp [itemJobChain]
    rw [hsk, hmap]; omega
  have hget := flatMap_getElem_of_take itemJobChain as i hi (as[i] + 1) (by simp [itemJobChain])
  have hcl : (itemJobChain as[i])[as[i] + 1]'(by simp [itemJobChain]) = job1 := by
    simp only [itemJobChain, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    simp
  simpa only [itemJobs, hsub, hcl] using hget

private theorem exists_item_of_ge_T (p B : ℕ) (as : List ℕ) (j : ℕ)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B)
    (hlo : p * (B + 8) ≤ j) (hhi : j < 2 * (p * (B + 8))) :
    ∃ i : Fin as.length, itemBase p B as i ≤ j ∧ j < itemBase p B as (i + 1) := by
  have hmul : 2 * (p * (B + 8)) = p * (B + 8) + p * B + 2 * (4 * p) := by ring
  have hbound : j < itemBase p B as as.length := by
    rw [itemBase_length, hlen, hsum]; omega
  have h0 : itemBase p B as 0 ≤ j := by rw [itemBase_zero]; exact hlo
  have aux : ∀ k ≤ as.length, j < itemBase p B as k →
      ∃ i : Fin as.length, itemBase p B as i ≤ j ∧ j < itemBase p B as (i + 1) := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro hk hlt
      by_cases hprev : j < itemBase p B as k
      · exact ih (by omega) hprev
      · exact ⟨⟨k, by omega⟩, Nat.le_of_not_lt hprev, hlt⟩
  exact aux as.length le_rfl hbound

private theorem item_index_unique (p B : ℕ) (as : List ℕ) {i₁ i₂ : Fin as.length} {j : ℕ}
    (h1 : itemBase p B as i₁ ≤ j ∧ j < itemBase p B as (i₁ + 1))
    (h2 : itemBase p B as i₂ ≤ j ∧ j < itemBase p B as (i₂ + 1)) : i₁ = i₂ := by
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have hm := itemBase_mono p B as (show i₁.1 + 1 ≤ i₂.1 by omega); omega
  · exact Fin.ext heq
  · have hm := itemBase_mono p B as (show i₂.1 + 1 ≤ i₁.1 by omega); omega

private theorem allWeights_getElem_eq (p B : ℕ) (as : List ℕ) (j : ℕ)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B)
    (hj : j < 2 * (p * (B + 8))) :
    (allWeights p B as)[j]'(by rw [length_allWeights p B as hlen hsum]; exact hj) =
      mpmW p B + if ∃ i : Fin as.length, j = itemBase p B as i + as[i.1] + 1 then 1 else 0 := by
  set W := mpmW p B
  by_cases hsk : j < p * (B + 8)
  · have hnot : ¬ ∃ i : Fin as.length, j = itemBase p B as i + as[i.1] + 1 := by
      rintro ⟨i, hi⟩
      simp [itemBase] at hi; omega
    simp only [hnot, ↓reduceIte, Nat.add_zero, allWeights]
    rw [List.getElem_append_left (by simp [hsk]), List.getElem_replicate]
  · simp only [allWeights]
    rw [List.getElem_append_right (by simp; omega)]
    obtain ⟨i, hlo, hhi⟩ := exists_item_of_ge_T p B as j hlen hsum (by omega) hj
    rw [itemBase_succ p B as i.isLt] at hhi
    set k := j - itemBase p B as i
    have hk : k < as[i.1] + 2 := by omega
    have hsub : j - (List.replicate (p * (B + 8)) W).length =
        ((as.take i).map (fun a => (List.replicate (a + 1) W ++ [W + 1]).length)).sum + k := by
      have hmap : (fun a => (List.replicate (a + 1) W ++ [W + 1]).length) = (· + 2) := by
        funext a; simp
      simp only [List.length_replicate, hmap]
      simp only [itemBase, k] at hlo ⊢; omega
    have hget := flatMap_getElem_of_take (fun a => List.replicate (a + 1) W ++ [W + 1])
      as i.1 i.isLt k (by simp; omega)
    have hval : (as.flatMap fun a => List.replicate (a + 1) W ++ [W + 1])[j -
        (List.replicate (p * (B + 8)) W).length]'(by
          have hfl : (as.flatMap fun a => List.replicate (a + 1) W ++ [W + 1]).length =
              p * (B + 8) := by
            have := length_allWeights p B as hlen hsum
            simp only [allWeights, List.length_append, List.length_replicate] at this
            change p * (B + 8) + (as.flatMap fun a => List.replicate (a + 1) W ++ [W + 1]).length =
              2 * (p * (B + 8)) at this
            omega
          simp only [List.length_replicate]
          omega) =
        (List.replicate (as[i.1] + 1) W ++ [W + 1])[k]'(by simp; omega) := by
      simpa only [hsub] using hget
    rw [hval]
    by_cases hcl : k = as[i.1] + 1
    · have hex' : ∃ i' : Fin as.length, j = itemBase p B as i' + as[i'.1] + 1 := ⟨i, by omega⟩
      simp only [hex', ↓reduceIte, hcl]
      rw [List.getElem_append_right (by simp)]; simp
    · have hnot : ¬ ∃ i' : Fin as.length, j = itemBase p B as i' + as[i'.1] + 1 := by
        rintro ⟨i', hi'⟩
        have heq : i' = i := item_index_unique p B as
          ⟨by omega, by rw [itemBase_succ p B as i'.isLt]; omega⟩
          ⟨hlo, by rw [itemBase_succ p B as i.isLt]; exact hhi⟩
        subst heq; omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]

private theorem arcMask_getElem_skel (p B : ℕ) (as : List ℕ) {t : ℕ}
    (ht : t + 1 < p * (B + 8)) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (arcMask p B as)[t]'(by rw [length_arcMask p B as hp hlen hsum]; omega) = true := by
  simp only [arcMask, skelMask]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_replicate]

private theorem arcMask_getElem_skel_end (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (arcMask p B as)[p * (B + 8) - 1]'(by
      have hT : 1 ≤ p * (B + 8) := by nlinarith
      rw [length_arcMask p B as hp hlen hsum]; omega) = false := by
  have hT : 1 ≤ p * (B + 8) := by nlinarith
  simp only [arcMask, skelMask]
  rw [List.getElem_append_left (by simp)]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton]

private theorem arcMask_getElem_item (p B : ℕ) (as : List ℕ) {i k : ℕ}
    (hi : i < as.length) (hk : k < as[i] + 2) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    (arcMask p B as)[itemBase p B as i + k]'(by
      have := itemBase_lt_two_T p B as hi hlen hsum
      rw [length_arcMask p B as hp hlen hsum]; omega) = decide (k < as[i] + 1) := by
  have hT : 1 ≤ p * (B + 8) := by nlinarith
  have hsk : (skelMask p B).length = p * (B + 8) := by
    simp only [skelMask, List.length_append, List.length_replicate, List.length_singleton]; omega
  simp only [arcMask]
  rw [List.getElem_append_right (by rw [hsk]; simp only [itemBase]; omega)]
  have hsub : itemBase p B as i + k - (skelMask p B).length =
      ((as.take i).map (fun a => (List.replicate (a + 1) true ++ [false]).length)).sum + k := by
    have hmap : (fun a => (List.replicate (a + 1) true ++ [false]).length) = (· + 2) := by
      funext a; simp
    rw [hsk, hmap, itemBase]; omega
  have hget := flatMap_getElem_of_take (fun a => List.replicate (a + 1) true ++ [false])
    as i hi k (by simp; omega)
  have hval : (itemMask as)[itemBase p B as i + k - (skelMask p B).length]'(by
        have := itemBase_lt_two_T p B as hi hlen hsum
        have hml : (itemMask as).length = p * (B + 8) := by
          rw [length_itemMask, hlen, hsum]; ring
        rw [hsk, hml]; omega) =
      (List.replicate (as[i] + 1) true ++ [false])[k]'(by simp; omega) := by
    simpa only [itemMask, hsub] using hget
  rw [hval]
  by_cases hlt : k < as[i] + 1
  · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    simp [hlt]
  · have heq : k = as[i] + 1 := by omega
    rw [List.getElem_append_right (by simp; omega)]
    simp [heq]

-- Triangular sum and objective bound helpers.

private theorem sum_ge_triangular {ι : Type*} (S : Finset ι) (f : ι → ℕ) (s : ℕ)
    (hinj : Set.InjOn f S) (hlo : ∀ x ∈ S, s ≤ f x) :
    S.card * (2 * s + 1 + S.card) ≤ 2 * ∑ x ∈ S, (f x + 1) := by
  classical
  induction hn : S.card generalizing S with
  | zero => simp [Finset.card_eq_zero.1 hn]
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hneImg : (S.image f).Nonempty := hne.image f
    set m := (S.image f).max' hneImg
    have hm_mem : m ∈ S.image f := Finset.max'_mem (S.image f) hneImg
    obtain ⟨x₀, hx₀S, hfx₀⟩ := Finset.mem_image.1 hm_mem
    set S' := S.erase x₀
    have hcard' : S'.card = k := by
      have h1 := Finset.card_erase_add_one hx₀S
      change S'.card + 1 = S.card at h1
      omega
    have hinj' : Set.InjOn f S' := hinj.mono (Finset.erase_subset x₀ S)
    have hlo' : ∀ x ∈ S', s ≤ f x := fun x hx => hlo x (Finset.mem_of_mem_erase hx)
    have hih := ih S' hinj' hlo' hcard'
    have hsub : S'.image f ⊆ Finset.Ico s m := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hxne : x ≠ x₀ := Finset.ne_of_mem_erase hx
      have hle : f x ≤ m := Finset.le_max' (S.image f) (f x) (Finset.mem_image_of_mem f hxS)
      have hne' : f x ≠ m := fun he => hxne (hinj hxS hx₀S (he.trans hfx₀.symm))
      exact Finset.mem_Ico.2 ⟨hlo x hxS, by omega⟩
    have hm_ge : s + k ≤ m := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj', hcard', Nat.card_Ico] at hc
      have hsm : s ≤ m := hfx₀ ▸ hlo x₀ hx₀S
      omega
    have hsum : ∑ x ∈ S, (f x + 1) = (f x₀ + 1) + ∑ x ∈ S', (f x + 1) := by
      rw [← Finset.add_sum_erase S (fun x => f x + 1) hx₀S]
    rw [hsum, hfx₀]
    nlinarith

private theorem lt_card_of_sum_eq_triangular {ι : Type*} (S : Finset ι)
    (f : ι → ℕ) (hinj : Set.InjOn f S)
    (heq : 2 * ∑ x ∈ S, (f x + 1) = S.card * (S.card + 1)) :
    ∀ x ∈ S, f x < S.card := by
  classical
  intro x hx
  have hne : S.Nonempty := ⟨x, hx⟩
  set m := (S.image f).max' (hne.image f)
  have hm_mem : m ∈ S.image f := Finset.max'_mem (S.image f) (hne.image f)
  obtain ⟨x₀, hx₀S, hfx₀⟩ := Finset.mem_image.1 hm_mem
  set S' := S.erase x₀
  have hcard' : S'.card + 1 = S.card := Finset.card_erase_add_one hx₀S
  have hih := sum_ge_triangular S' f 0 (hinj.mono (Finset.erase_subset x₀ S))
    (fun _ _ => Nat.zero_le _)
  have hsum : ∑ y ∈ S, (f y + 1) = (f x₀ + 1) + ∑ y ∈ S', (f y + 1) := by
    rw [← Finset.add_sum_erase S (fun y => f y + 1) hx₀S]
  have hle : f x ≤ m := Finset.le_max' (S.image f) (f x) (Finset.mem_image_of_mem f hx)
  rw [hsum, hfx₀] at heq
  nlinarith

private theorem sum_kstar_identity (p B : ℕ) (hp : 1 ≤ p) :
    (∑ r ∈ Finset.Ico 1 (p + 1), ((8 : ℤ) * (B + 8 : ℤ) * (r : ℤ) - 12)) =
      2 * (mpmKstar p B : ℤ) := by
  have h2 : 2 * (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ)) = (p : ℤ) * ((p : ℤ) + 1) := by
    have hnat : (∑ r ∈ Finset.range (p + 1), r) * 2 = (p + 1) * p :=
      Finset.sum_range_id_mul_two (p + 1)
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1), zero_add]
      at hnat
    have hz := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast at hz
    linarith
  have h8r : (∑ r ∈ Finset.Ico 1 (p + 1), (8 : ℤ) * (B + 8 : ℤ) * (r : ℤ)) =
      4 * (B + 8 : ℤ) * (p : ℤ) * ((p : ℤ) + 1) := by
    rw [← Finset.mul_sum]
    have : (8 : ℤ) * (B + 8 : ℤ) * ∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) =
        4 * (B + 8 : ℤ) * (2 * ∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ)) := by ring
    rw [this, h2]
    ring
  rw [Finset.sum_sub_distrib, h8r, Finset.sum_const, Nat.card_Ico, show p + 1 - 1 = p by omega]
  simp only [nsmul_eq_mul, mpmKstar]
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp
  push_cast [hp1]
  ring

private theorem mpmKstar_lt_mpmW (p B : ℕ) (hp : 1 ≤ p) : mpmKstar p B < mpmW p B := by
  simp only [mpmKstar, mpmW]
  rcases eq_or_lt_of_le hp with rfl | hgt
  · simp; omega
  · have h1 : p - 1 + 1 = p := by omega
    have h2 : p * (4 * B + 26) ≤ 4 * p * (B + 8) := by nlinarith
    have h3 : 2 * (B + 8) * p * (p - 1) + 4 * p * (B + 8) = 2 * p * (p + 1) * (B + 8) := by
      have : (p - 1 : ℕ) * (2 * (B + 8) * p) + 4 * p * (B + 8) =
          ((p - 1) + 2) * (2 * p * (B + 8)) := by ring
      have hp2 : (p - 1) + 2 = p + 1 := by omega
      rw [hp2] at this
      linarith
    have h4 : 2 * p * (p + 1) ≤ 4 * p * p := by nlinarith
    nlinarith

-- Operations of `toMPM`.

private theorem toMPM_op_unique (p B : ℕ) (as : List ℕ)
    (j : Fin (allJobs p B as).length) :
    ((allJobs p B as).get j).length = 1 := by
  rcases mem_allJobs_eq p B as ((allJobs p B as).get j) (List.get_mem _ j) with h | h
  · rw [h]; rfl
  · rw [h]; rfl

private theorem toMPM_opLength (p B : ℕ) (as : List ℕ)
    (t : Operation (toMPM p B as).1.1) :
    opLength (toMPM p B as).1.1 t = 1 := by
  have hj := mem_allJobs_eq p B as ((allJobs p B as).get t.1) (List.get_mem _ t.1)
  have ht0 : t.2.1 = 0 := by
    have hlen : ((allJobs p B as).get t.1).length = 1 := toMPM_op_unique p B as t.1
    have hlt : t.2.1 < ((allJobs p B as).get t.1).length := t.2.isLt
    omega
  unfold opLength
  change (((allJobs p B as).get t.1)[t.2.1]).1 = 1
  rcases hj with h | h <;> simp [h, ht0, job1, job2]

private theorem toMPM_eligible_eq (p B : ℕ) (as : List ℕ)
    (t : Operation (toMPM p B as).1.1) :
    eligible (toMPM p B as).1.1 t =
      if (allJobs p B as).get t.1 = job1 then [1] else [2] := by
  have hj := mem_allJobs_eq p B as ((allJobs p B as).get t.1) (List.get_mem _ t.1)
  have ht0 : t.2.1 = 0 := by
    have hlen : ((allJobs p B as).get t.1).length = 1 := toMPM_op_unique p B as t.1
    have hlt : t.2.1 < ((allJobs p B as).get t.1).length := t.2.isLt
    omega
  unfold eligible
  have hlt : t.2.1 < ((allJobs p B as).get t.1).length := t.2.isLt
  change (((allJobs p B as).get t.1)[t.2.1]'hlt).2 = _
  rw [← List.getD_eq_getElem _ (0, []) hlt, ht0]
  rcases hj with h | h
  · rw [h]; decide
  · rw [h]; decide

private def opOfFin (p B : ℕ) (as : List ℕ) (j : Fin (allJobs p B as).length) :
    Operation (toMPM p B as).1.1 :=
  ⟨j, ⟨0, by change 0 < ((allJobs p B as).get j).length; rw [toMPM_op_unique]; omega⟩⟩

private theorem op_eq_opOfFin (p B : ℕ) (as : List ℕ) (t : Operation (toMPM p B as).1.1) :
    t = opOfFin p B as t.1 := by
  cases t with
  | mk j k =>
    have h1 : ((allJobs p B as).get j).length = 1 := toMPM_op_unique p B as j
    simp only [opOfFin, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    have hlt : k.1 < ((allJobs p B as).get j).length := k.isLt
    exact Fin.ext (by change k.1 = 0; omega)

private theorem sum_operation_eq_fin (p B : ℕ) (as : List ℕ)
    (f : Operation (toMPM p B as).1.1 → ℕ) :
    (∑ t : Operation (toMPM p B as).1.1, f t) =
      ∑ j : Fin (allJobs p B as).length, f (opOfFin p B as j) := by
  refine Fintype.sum_equiv
    { toFun := fun t => t.1
      invFun := opOfFin p B as
      left_inv := fun t => (op_eq_opOfFin p B as t).symm
      right_inv := fun _ => rfl } f (fun j => f (opOfFin p B as j)) ?_
  intro t
  change f t = f (opOfFin p B as t.1)
  rw [← op_eq_opOfFin p B as t]

private theorem count_allJobs_job1 (p B : ℕ) (as : List ℕ)
    (hlen : as.length = 4 * p) :
    (allJobs p B as).count job1 = p * (B + 8) := by
  have hne : job2 ≠ job1 := by decide
  have hsk1 : (skelJobs p B).count job1 = p * B := by
    have hper : (skelPeriod B).count job1 = B := by
      simp [skelPeriod, List.count_append, hne]
    have hflat : ∀ k : ℕ, ((List.replicate k (skelPeriod B)).flatten).count job1 = k * B := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.count_append, hper, ih]
        ring
    exact hflat p
  have hit1 : ∀ l : List ℕ, (itemJobs l).count job1 = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [itemJobs, List.flatMap_cons, List.count_append, itemJobChain, List.count_cons,
        beq_self_eq_true, List.count_replicate, beq_iff_eq, hne, ↓reduceIte,
        List.length_cons]
      change 1 + (0 + 1) + (itemJobs xs).count job1 = _
      rw [ih]; omega
  simp only [allJobs, List.count_append, hsk1, hit1 as, hlen]
  ring

private theorem toMPM_obj_split (p B : ℕ) (as : List ℕ)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B)
    (σ : Operation (toMPM p B as).1.1 → ℕ) :
    (∑ t : Operation (toMPM p B as).1.1,
      weight (toMPM p B as) t.1 * (σ t + opLength (toMPM p B as).1.1 t)) =
    mpmW p B * (∑ j : Fin (allJobs p B as).length, (σ (opOfFin p B as j) + 1)) +
      ∑ j : Fin (allJobs p B as).length,
        if ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1
        then σ (opOfFin p B as j) + 1 else 0 := by
  have hjlen := length_allJobs p B as hlen hsum
  rw [sum_operation_eq_fin]
  have hrew : ∀ j : Fin (allJobs p B as).length,
      weight (toMPM p B as) (opOfFin p B as j).1 *
        (σ (opOfFin p B as j) + opLength (toMPM p B as).1.1 (opOfFin p B as j)) =
      mpmW p B * (σ (opOfFin p B as j) + 1) +
        (if ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1
         then σ (opOfFin p B as j) + 1 else 0) := by
    intro j
    rw [toMPM_opLength]
    have hjlt : j.1 < 2 * (p * (B + 8)) := by rw [← hjlen]; exact j.isLt
    have hw : weight (toMPM p B as) j =
        (allWeights p B as)[j.1]'(by rw [length_allWeights p B as hlen hsum]; exact hjlt) := by
      unfold weight
      change (allWeights p B as).getD j.1 0 = _
      exact List.getD_eq_getElem _ _ (by rw [length_allWeights p B as hlen hsum]; exact hjlt)
    change weight (toMPM p B as) j * (σ (opOfFin p B as j) + 1) = _
    rw [hw, allWeights_getElem_eq p B as j.1 hlen hsum hjlt]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hrew j), Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem sep_lt_of_mid (B : ℕ) {t₁ tm t₂ : ℕ}
    (h1m : t₁ < tm) (hm2 : tm < t₂)
    (hs1 : t₁ % (B + 8) < 4 ∨ 4 + B ≤ t₁ % (B + 8))
    (hsm : 4 ≤ tm % (B + 8) ∧ tm % (B + 8) < 4 + B)
    (hs2 : t₂ % (B + 8) < 4 ∨ 4 + B ≤ t₂ % (B + 8)) :
    (t₁ + 4) / (B + 8) ≤ tm / (B + 8) ∧ tm / (B + 8) + 1 ≤ (t₂ + 4) / (B + 8) := by
  set G := B + 8
  have hGpos : 0 < G := by omega
  have hdiv1 : G * (t₁ / G) + t₁ % G = t₁ := Nat.div_add_mod t₁ G
  have hdivm : G * (tm / G) + tm % G = tm := Nat.div_add_mod tm G
  have hdiv2 : G * (t₂ / G) + t₂ % G = t₂ := Nat.div_add_mod t₂ G
  have hmod1 : t₁ % G < G := Nat.mod_lt t₁ hGpos
  have hmod2 : t₂ % G < G := Nat.mod_lt t₂ hGpos
  have h1 : t₁ + 4 < (tm / G + 1) * G := by
    have hmul : (tm / G + 1) * G = G * (tm / G) + G := by ring
    rw [hmul]
    have hq1 : t₁ / G ≤ tm / G := Nat.div_le_div_right (by omega)
    rcases eq_or_lt_of_le hq1 with heq | hlt
    · rcases hs1 with h | h
      · rw [← hdiv1, heq]; omega
      · exfalso; rw [← hdiv1, ← hdivm, heq] at h1m; omega
    · have : t₁ / G + 1 ≤ tm / G := hlt
      have : G * (t₁ / G) + G ≤ G * (tm / G) := by nlinarith
      omega
  have h2 : (tm / G + 1) * G ≤ t₂ + 4 := by
    have hmul : (tm / G + 1) * G = G * (tm / G) + G := by ring
    rw [hmul]
    have hq2 : tm / G ≤ t₂ / G := Nat.div_le_div_right (by omega)
    rcases eq_or_lt_of_le hq2 with heq | hlt
    · rcases hs2 with h | h
      · exfalso; rw [← hdivm, ← hdiv2, heq] at hm2; omega
      · rw [← hdiv2, heq]; omega
    · have : tm / G + 1 ≤ t₂ / G := hlt
      have : G * (tm / G) + G ≤ G * (t₂ / G) := by nlinarith
      omega
  refine ⟨?_, ?_⟩
  · have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    omega
  · exact (Nat.le_div_iff_mul_le hGpos).2 h2

-- Forward direction: `ExactFourBin → toMPM` feasible.

private def binRank {n p : ℕ} (bin : Fin n → Fin p) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => bin j = bin i ∧ j.1 < i.1).card

private def binOffset {p : ℕ} (as : List ℕ) (bin : Fin as.length → Fin p)
    (i : Fin as.length) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin as.length => bin j = bin i ∧ j.1 < i.1), as.get j

private theorem binRank_lt {n p : ℕ} {bin : Fin n → Fin p}
    (hcard : ∀ q : Fin p, (Finset.univ.filter fun i => bin i = q).card = 4) (i : Fin n) :
    binRank bin i < 4 := by
  have hsub : (Finset.univ.filter fun j : Fin n => bin j = bin i ∧ j.1 < i.1) ⊂
      (Finset.univ.filter fun j : Fin n => bin j = bin i) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j hj => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
    · have hi : i ∈ Finset.univ.filter (fun j : Fin n => bin j = bin i) := by simp
      rw [← heq] at hi; simp at hi
  have hc := Finset.card_lt_card hsub
  rw [hcard (bin i)] at hc
  exact hc

private theorem binRank_inj {n p : ℕ} {bin : Fin n → Fin p} {i₁ i₂ : Fin n}
    (hbeq : bin i₁ = bin i₂) (hr : binRank bin i₁ = binRank bin i₂) : i₁ = i₂ := by
  by_contra hne
  wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
  · exact this hbeq.symm hr.symm (Ne.symm hne) (by omega)
  have hsub : (Finset.univ.filter fun j : Fin n => bin j = bin i₁ ∧ j.1 < i₁.1) ⊂
      (Finset.univ.filter fun j : Fin n => bin j = bin i₂ ∧ j.1 < i₂.1) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j hj => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1.trans hbeq, by omega⟩
    · have hi : i₁ ∈ Finset.univ.filter (fun j : Fin n => bin j = bin i₂ ∧ j.1 < i₂.1) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hbeq, hlt⟩
      rw [← heq] at hi; simp at hi
  have hc := Finset.card_lt_card hsub
  unfold binRank at hr
  omega

private theorem binOffset_add_le {p B : ℕ} {as : List ℕ} {bin : Fin as.length → Fin p}
    (hbinsum : ∀ q : Fin p, (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) = B)
    (i : Fin as.length) : binOffset as bin i + as.get i ≤ B := by
  have hsub : insert i (Finset.univ.filter fun j : Fin as.length => bin j = bin i ∧ j.1 < i.1) ⊆
      Finset.univ.filter (fun j : Fin as.length => bin j = bin i) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | ⟨h1, _⟩
    · rfl
    · exact h1
  have hnot : i ∉ Finset.univ.filter (fun j : Fin as.length => bin j = bin i ∧ j.1 < i.1) := by
    simp
  have hle := Finset.sum_le_sum_of_subset (f := fun j => as.get j) hsub
  rw [Finset.sum_insert hnot, hbinsum (bin i)] at hle
  unfold binOffset
  omega

private theorem binOffset_sep {p : ℕ} {as : List ℕ} {bin : Fin as.length → Fin p}
    {i₁ i₂ : Fin as.length} (hbeq : bin i₁ = bin i₂) (hlt : i₁.1 < i₂.1) :
    binOffset as bin i₁ + as.get i₁ ≤ binOffset as bin i₂ := by
  have hsub : insert i₁ (Finset.univ.filter fun j : Fin as.length => bin j = bin i₁ ∧ j.1 < i₁.1) ⊆
      Finset.univ.filter (fun j : Fin as.length => bin j = bin i₂ ∧ j.1 < i₂.1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | ⟨h1, h2⟩
    · exact ⟨hbeq, hlt⟩
    · exact ⟨h1.trans hbeq, by omega⟩
  have hnot : i₁ ∉ Finset.univ.filter (fun j : Fin as.length => bin j = bin i₁ ∧ j.1 < i₁.1) := by
    simp
  have hle := Finset.sum_le_sum_of_subset (f := fun j => as.get j) hsub
  rw [Finset.sum_insert hnot] at hle
  unfold binOffset
  omega

private theorem fwd_aIdx_skel (p B : ℕ) (as : List ℕ) (j : Fin (allJobs p B as).length)
    (hlt : j.1 < p * (B + 8)) :
    (if (allJobs p B as).get j = job1 then 1 else 2) =
      if 4 ≤ j.1 % (B + 8) ∧ j.1 % (B + 8) < 4 + B then 1 else 2 := by
  have hget : (allJobs p B as).get j =
      if 4 ≤ j.1 % (B + 8) ∧ j.1 % (B + 8) < 4 + B then job1 else job2 := by
    change (allJobs p B as)[j.1] = _
    simp only [allJobs]
    rw [List.getElem_append_left (by rw [length_skelJobs]; exact hlt)]
    exact skelJobs_getElem p B j.1 hlt
  rw [hget]
  by_cases h : 4 ≤ j.1 % (B + 8) ∧ j.1 % (B + 8) < 4 + B
  · simp [h]
  · have hne : job2 ≠ job1 := by decide
    simp [h, hne]

private theorem fwd_aIdx_item (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) (j : Fin (allJobs p B as).length) (i : Fin as.length)
    (hlo : itemBase p B as i ≤ j.1) (hhi : j.1 < itemBase p B as (i + 1)) :
    (if (allJobs p B as).get j = job1 then 1 else 2) =
      if j.1 - itemBase p B as i = 0 ∨ j.1 - itemBase p B as i = as[i.1] + 1 then 1 else 2 := by
  rw [itemBase_succ p B as i.isLt] at hhi
  by_cases hk0 : j.1 - itemBase p B as i = 0
  · have hj : j.1 = itemBase p B as i := by omega
    have hget : (allJobs p B as).get j = job1 := by
      change (allJobs p B as)[j.1] = job1
      rw [getElem_congr_idx hj]
      exact itemJobs_getElem_open p B as i.isLt hlen hsum
    rw [hget]; simp [hk0]
  · by_cases hkm : j.1 - itemBase p B as i = as[i.1] + 1
    · have hj : j.1 = itemBase p B as i + as[i.1] + 1 := by omega
      have hget : (allJobs p B as).get j = job1 := by
        change (allJobs p B as)[j.1] = job1
        rw [getElem_congr_idx hj]
        exact itemJobs_getElem_close p B as i.isLt hlen hsum
      rw [hget]; simp [hkm]
    · have hltm : j.1 - itemBase p B as i - 1 < as[i.1] := by omega
      have hj : j.1 = itemBase p B as i + 1 + (j.1 - itemBase p B as i - 1) := by omega
      have hget : (allJobs p B as).get j = job2 := by
        change (allJobs p B as)[j.1] = job2
        rw [getElem_congr_idx hj]
        exact itemJobs_getElem_mid p B as i.isLt hltm hlen hsum
      rw [hget]
      have hne : job2 ≠ job1 := by decide
      simp [hne, hk0, hkm]

private noncomputable def fwdTime (p B : ℕ) (as : List ℕ)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) (bin : Fin as.length → Fin p)
    (j : Fin (allJobs p B as).length) : ℕ :=
  if hlt : j.1 < p * (B + 8) then j.1
  else
    let hi := exists_item_of_ge_T p B as j.1 hlen hsum (by omega)
      (by have := length_allJobs p B as hlen hsum; omega)
    let i := Classical.choose hi
    let k := j.1 - itemBase p B as i
    if k = 0 then (bin i).1 * (B + 8) + binRank bin i
    else if k ≤ as[i.1] then (bin i).1 * (B + 8) + 4 + binOffset as bin i + (k - 1)
    else (bin i).1 * (B + 8) + 4 + B + binRank bin i

private theorem fwdTime_skel (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) (bin : Fin as.length → Fin p)
    (j : Fin (allJobs p B as).length) (hlt : j.1 < p * (B + 8)) :
    fwdTime p B as hlen hsum bin j = j.1 := by
  simp [fwdTime, hlt]

private theorem fwdTime_item (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) (bin : Fin as.length → Fin p)
    (j : Fin (allJobs p B as).length) (i : Fin as.length)
    (hlo : itemBase p B as i ≤ j.1) (hhi : j.1 < itemBase p B as (i + 1)) :
    fwdTime p B as hlen hsum bin j =
      let k := j.1 - itemBase p B as i
      if k = 0 then (bin i).1 * (B + 8) + binRank bin i
      else if k ≤ as[i.1] then (bin i).1 * (B + 8) + 4 + binOffset as bin i + (k - 1)
      else (bin i).1 * (B + 8) + 4 + B + binRank bin i := by
  have hge : ¬ j.1 < p * (B + 8) := by
    have : p * (B + 8) ≤ itemBase p B as i := by simp [itemBase]
    omega
  unfold fwdTime
  rw [dite_eq_right (fun h => absurd h hge)]
  have hjlt : j.1 < 2 * (p * (B + 8)) := by have := length_allJobs p B as hlen hsum; omega
  have hspec := Classical.choose_spec (exists_item_of_ge_T p B as j.1 hlen hsum (by omega) hjlt)
  have heq : Classical.choose (exists_item_of_ge_T p B as j.1 hlen hsum (by omega) hjlt) = i :=
    item_index_unique p B as hspec ⟨hlo, hhi⟩
  simp only [heq]

private theorem fwdTime_lt_T (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) {bin : Fin as.length → Fin p}
    (hcard : ∀ q : Fin p, (Finset.univ.filter fun i => bin i = q).card = 4)
    (hbinsum : ∀ q : Fin p, (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) = B)
    (j : Fin (allJobs p B as).length) :
    fwdTime p B as hlen hsum bin j < p * (B + 8) := by
  by_cases hlt : j.1 < p * (B + 8)
  · rw [fwdTime_skel p B as hlen hsum bin j hlt]; exact hlt
  · have hjlt : j.1 < 2 * (p * (B + 8)) := by have := length_allJobs p B as hlen hsum; omega
    obtain ⟨i, hlo, hhi⟩ := exists_item_of_ge_T p B as j.1 hlen hsum (by omega) hjlt
    rw [fwdTime_item p B as hlen hsum bin j i hlo hhi]
    rw [itemBase_succ p B as i.isLt] at hhi
    have hbi : (bin i).1 + 1 ≤ p := (bin i).isLt
    have hmul : (bin i).1 * (B + 8) + (B + 8) ≤ p * (B + 8) := by
      have := Nat.mul_le_mul_right (B + 8) hbi
      rwa [Nat.add_mul, Nat.one_mul] at this
    have hr := binRank_lt hcard i
    have ho := binOffset_add_le hbinsum i
    have hget : as.get i = as[i.1] := rfl
    dsimp only
    split_ifs <;> omega

private theorem fwd_item_vs_skel (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) {bin : Fin as.length → Fin p}
    (hcard : ∀ q : Fin p, (Finset.univ.filter fun i => bin i = q).card = 4)
    (hbinsum : ∀ q : Fin p, (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) = B)
    (j : Fin (allJobs p B as).length) (i : Fin as.length)
    (hlo : itemBase p B as i ≤ j.1) (hhi : j.1 < itemBase p B as (i + 1)) :
    (if (allJobs p B as).get j = job1 then 1 else 2) ≠
      if 4 ≤ (fwdTime p B as hlen hsum bin j) % (B + 8) ∧
        (fwdTime p B as hlen hsum bin j) % (B + 8) < 4 + B then 1 else 2 := by
  have ha := fwd_aIdx_item p B as hlen hsum j i hlo hhi
  have hs := fwdTime_item p B as hlen hsum bin j i hlo hhi
  rw [itemBase_succ p B as i.isLt] at hhi
  have hr := binRank_lt hcard i
  have ho := binOffset_add_le hbinsum i
  have hget : as.get i = as[i.1] := rfl
  rw [ha, hs]
  set k := j.1 - itemBase p B as i
  set G := B + 8
  by_cases hk0 : k = 0
  · simp only [hk0, true_or, ↓reduceIte]
    have hmod : ((bin i).1 * G + binRank bin i) % G = binRank bin i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hnc : ¬ (4 ≤ binRank bin i ∧ binRank bin i < 4 + B) := by omega
    simp [hnc]
  · by_cases hkm : k ≤ as[i.1]
    · have hne : k ≠ as[i.1] + 1 := by omega
      simp only [hk0, hne, or_self, ↓reduceIte, hkm]
      have hltG : 4 + binOffset as bin i + (k - 1) < G := by omega
      have hmod : ((bin i).1 * G + 4 + binOffset as bin i + (k - 1)) % G =
          4 + binOffset as bin i + (k - 1) := by
        rw [show (bin i).1 * G + 4 + binOffset as bin i + (k - 1) =
          G * (bin i).1 + (4 + binOffset as bin i + (k - 1)) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hltG]
      rw [hmod]
      have hc : 4 ≤ 4 + binOffset as bin i + (k - 1) ∧
          4 + binOffset as bin i + (k - 1) < 4 + B := by omega
      simp [hc]
    · have hcl : k = as[i.1] + 1 := by omega
      simp only [hcl, or_true, ↓reduceIte]
      have hne0 : ¬ as[i.1] + 1 = 0 := by omega
      have hle : ¬ as[i.1] + 1 ≤ as[i.1] := by omega
      simp only [hne0, hle, ↓reduceIte]
      have hltG : 4 + B + binRank bin i < G := by omega
      have hmod : ((bin i).1 * G + 4 + B + binRank bin i) % G = 4 + B + binRank bin i := by
        rw [show (bin i).1 * G + 4 + B + binRank bin i =
          G * (bin i).1 + (4 + B + binRank bin i) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hltG]
      rw [hmod]
      simp

private theorem fwd_inj (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) {bin : Fin as.length → Fin p}
    (hcard : ∀ q : Fin p, (Finset.univ.filter fun i => bin i = q).card = 4)
    (hbinsum : ∀ q : Fin p, (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) = B)
    (j₁ j₂ : Fin (allJobs p B as).length)
    (ha : (if (allJobs p B as).get j₁ = job1 then 1 else 2) =
      if (allJobs p B as).get j₂ = job1 then 1 else 2)
    (hs : fwdTime p B as hlen hsum bin j₁ = fwdTime p B as hlen hsum bin j₂) : j₁ = j₂ := by
  have hjlen := length_allJobs p B as hlen hsum
  by_cases h1 : j₁.1 < p * (B + 8) <;> by_cases h2 : j₂.1 < p * (B + 8)
  · rw [fwdTime_skel p B as hlen hsum bin j₁ h1, fwdTime_skel p B as hlen hsum bin j₂ h2] at hs
    exact Fin.ext hs
  · obtain ⟨i₂, hlo₂, hhi₂⟩ := exists_item_of_ge_T p B as j₂.1 hlen hsum (by omega) (by omega)
    have hbad := fwd_item_vs_skel p B as hlen hsum hcard hbinsum j₂ i₂ hlo₂ hhi₂
    rw [← hs, fwdTime_skel p B as hlen hsum bin j₁ h1, ← ha, fwd_aIdx_skel p B as j₁ h1] at hbad
    exact absurd rfl hbad
  · obtain ⟨i₁, hlo₁, hhi₁⟩ := exists_item_of_ge_T p B as j₁.1 hlen hsum (by omega) (by omega)
    have hbad := fwd_item_vs_skel p B as hlen hsum hcard hbinsum j₁ i₁ hlo₁ hhi₁
    rw [hs, fwdTime_skel p B as hlen hsum bin j₂ h2, ha, fwd_aIdx_skel p B as j₂ h2] at hbad
    exact absurd rfl hbad
  · obtain ⟨i₁, hlo₁, hhi₁⟩ := exists_item_of_ge_T p B as j₁.1 hlen hsum (by omega) (by omega)
    obtain ⟨i₂, hlo₂, hhi₂⟩ := exists_item_of_ge_T p B as j₂.1 hlen hsum (by omega) (by omega)
    have hs₁ := fwdTime_item p B as hlen hsum bin j₁ i₁ hlo₁ hhi₁
    have hs₂ := fwdTime_item p B as hlen hsum bin j₂ i₂ hlo₂ hhi₂
    rw [itemBase_succ p B as i₁.isLt] at hhi₁
    rw [itemBase_succ p B as i₂.isLt] at hhi₂
    have hr₁ := binRank_lt hcard i₁; have hr₂ := binRank_lt hcard i₂
    have ho₁ := binOffset_add_le hbinsum i₁; have ho₂ := binOffset_add_le hbinsum i₂
    have hget₁ : as.get i₁ = as[i₁.1] := rfl
    have hget₂ : as.get i₂ = as[i₂.1] := rfl
    set G := B + 8
    have hGpos : 0 < G := by omega
    have hdiv : ∀ (q r : ℕ), r < G → (q * G + r) / G = q := fun q r hr => by
      rw [Nat.mul_comm, Nat.mul_add_div hGpos, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hdiv_item : ∀ (j : Fin (allJobs p B as).length) (i : Fin as.length),
        itemBase p B as i ≤ j.1 → j.1 < itemBase p B as i + (as[i.1] + 2) →
        fwdTime p B as hlen hsum bin j / G = (bin i).1 := by
      intro j i hlo hhi
      rw [fwdTime_item p B as hlen hsum bin j i hlo
        (by rw [itemBase_succ p B as i.isLt]; exact hhi)]
      have hr := binRank_lt hcard i
      have ho := binOffset_add_le hbinsum i
      have hgi : as.get i = as[i.1] := rfl
      dsimp only
      split_ifs
      · exact hdiv _ _ (by omega)
      · rw [show (bin i).1 * G + 4 + binOffset as bin i + (j.1 - itemBase p B as i - 1) =
          (bin i).1 * G + (4 + binOffset as bin i + (j.1 - itemBase p B as i - 1)) by ring]
        exact hdiv _ _ (by omega)
      · rw [show (bin i).1 * G + 4 + B + binRank bin i =
          (bin i).1 * G + (4 + B + binRank bin i) by ring]
        exact hdiv _ _ (by omega)
    have hq : bin i₁ = bin i₂ := Fin.ext (by
      rw [← hdiv_item j₁ i₁ hlo₁ hhi₁, ← hdiv_item j₂ i₂ hlo₂ hhi₂, hs])
    rw [hs₁, hs₂, hq] at hs
    dsimp only at hs
    split_ifs at hs with c1 c2 c3 c4 c5 c6
    · have hi : i₁ = i₂ := binRank_inj hq (by omega)
      subst hi; exact Fin.ext (by omega)
    · omega
    · omega
    · omega
    · have hi : i₁ = i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have := binOffset_sep (as := as) hq hlt; omega
        · have := binOffset_sep (as := as) hq.symm hgt; omega
      subst hi; exact Fin.ext (by omega)
    · omega
    · omega
    · omega
    · have hi : i₁ = i₂ := binRank_inj hq (by omega)
      subst hi; exact Fin.ext (by omega)

private theorem fwd_sum_all (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) {bin : Fin as.length → Fin p}
    (hcard : ∀ q : Fin p, (Finset.univ.filter fun i => bin i = q).card = 4)
    (hbinsum : ∀ q : Fin p, (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) = B) :
    (∑ j : Fin (allJobs p B as).length, (fwdTime p B as hlen hsum bin j + 1)) =
      (p * (B + 8)) * (p * (B + 8) + 1) := by
  classical
  set T := p * (B + 8)
  let aIdx (j : Fin (allJobs p B as).length) : ℕ := if (allJobs p B as).get j = job1 then 1 else 2
  let S1 := Finset.univ.filter fun j : Fin (allJobs p B as).length => aIdx j = 1
  let S2 := Finset.univ.filter fun j : Fin (allJobs p B as).length => aIdx j = 2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext j; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true, aIdx]; split_ifs <;> simp
  have hinj1 : Set.InjOn (fwdTime p B as hlen hsum bin) S1 := fun x hx y hy hs =>
    fwd_inj p B as hlen hsum hcard hbinsum x y
      (by simp only [S1, Finset.mem_coe, Finset.mem_filter, aIdx] at hx hy; omega) hs
  have hinj2 : Set.InjOn (fwdTime p B as hlen hsum bin) S2 := fun x hx y hy hs =>
    fwd_inj p B as hlen hsum hcard hbinsum x y
      (by simp only [S2, Finset.mem_coe, Finset.mem_filter, aIdx] at hx hy; omega) hs
  have hsub1 : S1.image (fwdTime p B as hlen hsum bin) ⊆ Finset.range T := fun t ht => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_range.2 (fwdTime_lt_T p B as hlen hsum hcard hbinsum j)
  have hsub2 : S2.image (fwdTime p B as hlen hsum bin) ⊆ Finset.range T := fun t ht => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_range.2 (fwdTime_lt_T p B as hlen hsum hcard hbinsum j)
  have hc1 : S1.card ≤ T := by
    have := Finset.card_le_card hsub1
    rwa [Finset.card_image_of_injOn hinj1, Finset.card_range] at this
  have hc2 : S2.card ≤ T := by
    have := Finset.card_le_card hsub2
    rwa [Finset.card_image_of_injOn hinj2, Finset.card_range] at this
  have htot : S1.card + S2.card = 2 * T := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin,
      length_allJobs p B as hlen hsum]
  have heq1 : S1.image (fwdTime p B as hlen hsum bin) = Finset.range T :=
    Finset.eq_of_subset_of_card_le hsub1 (by
      rw [Finset.card_image_of_injOn hinj1, Finset.card_range]; omega)
  have heq2 : S2.image (fwdTime p B as hlen hsum bin) = Finset.range T :=
    Finset.eq_of_subset_of_card_le hsub2 (by
      rw [Finset.card_image_of_injOn hinj2, Finset.card_range]; omega)
  have hs1 : ∑ j ∈ S1, (fwdTime p B as hlen hsum bin j + 1) = ∑ t ∈ Finset.range T, (t + 1) := by
    rw [← heq1, Finset.sum_image (fun x hx y hy h => hinj1 hx hy h)]
  have hs2 : ∑ j ∈ S2, (fwdTime p B as hlen hsum bin j + 1) = ∑ t ∈ Finset.range T, (t + 1) := by
    rw [← heq2, Finset.sum_image (fun x hx y hy h => hinj2 hx hy h)]
  rw [← hunion, Finset.sum_union hdisj, hs1, hs2]
  have h2 := Finset.sum_range_id_mul_two (T + 1)
  rw [Finset.sum_range_succ'] at h2
  simp only [add_zero, Nat.add_sub_cancel] at h2
  nlinarith

private theorem fwd_sum_close (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hpos : ∀ a ∈ as, 1 ≤ a) (hsum : as.sum = p * B) {bin : Fin as.length → Fin p}
    (hcard : ∀ q : Fin p, (Finset.univ.filter fun i => bin i = q).card = 4) :
    (∑ j : Fin (allJobs p B as).length,
      if ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1
      then fwdTime p B as hlen hsum bin j + 1 else 0) = mpmKstar p B := by
  classical
  set G := B + 8
  have hjlen := length_allJobs p B as hlen hsum
  let cl (i : Fin as.length) : Fin (allJobs p B as).length :=
    ⟨itemBase p B as i + as[i.1] + 1, by
      have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩
  have hcl_inj : Function.Injective cl := fun i₁ i₂ h => by
    have hv : itemBase p B as i₁ + as[i₁.1] + 1 = itemBase p B as i₂ + as[i₂.1] + 1 :=
      congrArg Fin.val h
    exact item_index_unique p B as (j := itemBase p B as i₁ + as[i₁.1] + 1)
      ⟨by omega, by rw [itemBase_succ p B as i₁.isLt]; omega⟩
      ⟨by omega, by rw [itemBase_succ p B as i₂.isLt]; omega⟩
  have hfilt : (Finset.univ.filter fun j : Fin (allJobs p B as).length =>
      ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1) = Finset.univ.image cl := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, Fin.ext hi.symm⟩, fun ⟨i, h⟩ => ⟨i, congrArg Fin.val h.symm⟩⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_image (fun _ _ _ _ h => hcl_inj h)]
  have hcl_t (i : Fin as.length) :
      fwdTime p B as hlen hsum bin (cl i) = (bin i).1 * G + 4 + B + binRank bin i := by
    have hs := fwdTime_item p B as hlen hsum bin (cl i) i (by dsimp [cl]; omega)
      (by rw [itemBase_succ p B as i.isLt]; dsimp [cl]; omega)
    have hpos_i : 1 ≤ as[i.1] := hpos as[i.1] (List.getElem_mem i.isLt)
    simp only [cl] at hs
    have hsub : itemBase p B as i + as[i.1] + 1 - itemBase p B as i = as[i.1] + 1 := by omega
    rw [hsub] at hs
    have hc1 : as[i.1] + 1 ≠ 0 := by omega
    have hc2 : ¬ as[i.1] + 1 ≤ as[i.1] := by omega
    simpa [hc1, hc2, G] using hs
  simp_rw [hcl_t]
  rw [← Finset.sum_fiberwise_of_maps_to (g := bin) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hbin_sum (q : Fin p) :
      (∑ i ∈ Finset.univ.filter (fun i : Fin as.length => bin i = q),
        ((bin i).1 * G + 4 + B + binRank bin i + 1)) = 4 * (q.1 * G + B + 5) + 6 := by
    have hr_img : (Finset.univ.filter fun i : Fin as.length => bin i = q).image (binRank bin) =
        Finset.range 4 := by
      refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr
        exact Finset.mem_range.2 (binRank_lt hcard i)
      · rw [Finset.card_image_of_injOn (fun x hx y hy h => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact binRank_inj (hx.trans hy.symm) h), hcard q, Finset.card_range]
    have hrewrite : ∀ i ∈ Finset.univ.filter (fun i : Fin as.length => bin i = q),
        (bin i).1 * G + 4 + B + binRank bin i + 1 = (q.1 * G + B + 5) + binRank bin i := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]; omega
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, Finset.sum_const, hcard q,
      smul_eq_mul]
    have hsum_r : ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => bin i = q),
        binRank bin i = 6 := by
      have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => bin i = q), binRank bin i =
          ∑ r ∈ (Finset.univ.filter fun i : Fin as.length => bin i = q).image (binRank bin), r :=
        (Finset.sum_image (f := id) (g := binRank bin) fun x hx y hy h => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact binRank_inj (hx.trans hy.symm) h).symm
      rw [heq, hr_img]; decide
    rw [hsum_r]
  simp_rw [hbin_sum]
  rw [Fin.sum_univ_eq_sum_range (fun q => 4 * (q * G + B + 5) + 6) p]
  have hterm : ∀ q ∈ Finset.range p, 4 * (q * G + B + 5) + 6 = 4 * G * q + (4 * B + 26) := by
    intro q _; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : 2 * ∑ q ∈ Finset.range p, q = p * (p - 1) := by
    rw [mul_comm]; exact Finset.sum_range_id_mul_two p
  simp only [mpmKstar, G]
  have : 4 * (B + 8) * ∑ q ∈ Finset.range p, q = 2 * (B + 8) * (2 * ∑ q ∈ Finset.range p, q) := by
    ring
  rw [this, h2]; ring

private theorem exactFourBin_to_toMPM (p B : ℕ) (as : List ℕ)
    (hp : 1 ≤ p) (hlen : as.length = 4 * p)
    (hpos : ∀ a ∈ as, 1 ≤ a) (hsum : as.sum = p * B)
    (hbin : ExactFourBin p B as) :
    MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (toMPM p B as) := by
  classical
  obtain ⟨bin, hcard, hbinsum⟩ := hbin
  have hjlen := length_allJobs p B as hlen hsum
  let a : Operation (toMPM p B as).1.1 → ℕ :=
    fun t => if (allJobs p B as).get t.1 = job1 then 1 else 2
  let σ : Operation (toMPM p B as).1.1 → ℕ := fun t => fwdTime p B as hlen hsum bin t.1
  refine ⟨a, σ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t; rw [toMPM_eligible_eq]; dsimp only [a]; split_ifs <;> simp
  · intro t₁ t₂ hne ha _ _
    rw [toMPM_opLength, toMPM_opLength]
    have hne1 : t₁.1 ≠ t₂.1 := fun h => hne (by
      rw [op_eq_opOfFin p B as t₁, op_eq_opOfFin p B as t₂, h])
    have hσne : σ t₁ ≠ σ t₂ :=
      fun hs => hne1 (fwd_inj p B as hlen hsum hcard hbinsum t₁.1 t₂.1 ha hs)
    omega
  · intro j k k' hk
    have h1 : ((allJobs p B as).get j).length = 1 := toMPM_op_unique p B as j
    have hlt1 : k.1 < ((allJobs p B as).get j).length := k.isLt
    have hlt2 : k'.1 < ((allJobs p B as).get j).length := k'.isLt
    omega
  · intro t₁ t₂ hprec
    rw [toMPM_opLength]
    obtain ⟨k, hk, he, hb⟩ := (mem_arcsFrom_iff 0 (arcMask p B as) (t₁.1.1, t₂.1.1)).1 hprec
    have h1 : t₁.1.1 = k := by simpa using congrArg Prod.fst he
    have h2 : t₂.1.1 = k + 1 := by simpa using congrArg Prod.snd he
    have hklt : k < 2 * (p * (B + 8)) := by rw [← length_arcMask p B as hp hlen hsum]; exact hk
    change fwdTime p B as hlen hsum bin t₁.1 + 1 ≤ fwdTime p B as hlen hsum bin t₂.1
    by_cases hsk : k + 1 < p * (B + 8)
    · rw [fwdTime_skel p B as hlen hsum bin t₁.1 (by omega),
        fwdTime_skel p B as hlen hsum bin t₂.1 (by omega)]; omega
    · by_cases hkt : k = p * (B + 8) - 1
      · have hf := arcMask_getElem_skel_end p B as hp hlen hsum
        have : (arcMask p B as)[k]'hk = (arcMask p B as)[p * (B + 8) - 1]'(by omega) := by
          congr 1
        rw [this, hf] at hb; exact Bool.noConfusion hb
      · have hTpos : 1 ≤ p * (B + 8) := by nlinarith
        obtain ⟨i, hlo, hhi⟩ := exists_item_of_ge_T p B as k hlen hsum (by omega) hklt
        rw [itemBase_succ p B as i.isLt] at hhi
        have hmask := arcMask_getElem_item p B as i.isLt
          (show k - itemBase p B as i < as[i.1] + 2 by omega) hp hlen hsum
        have hidx : itemBase p B as i + (k - itemBase p B as i) = k := by omega
        have hb' : decide (k - itemBase p B as i < as[i.1] + 1) = true := by
          rw [← hmask, getElem_congr_idx hidx]; exact hb
        have hnotlast : k - itemBase p B as i < as[i.1] + 1 := of_decide_eq_true hb'
        have hs₁ := fwdTime_item p B as hlen hsum bin t₁.1 i (by omega)
          (by rw [itemBase_succ p B as i.isLt]; omega)
        have hs₂ := fwdTime_item p B as hlen hsum bin t₂.1 i (by omega)
          (by rw [itemBase_succ p B as i.isLt]; omega)
        rw [hs₁, hs₂, h1, h2]
        have hr := binRank_lt hcard i
        have ho := binOffset_add_le hbinsum i
        have hpos_i : 1 ≤ as[i.1] := hpos as[i.1] (List.getElem_mem i.isLt)
        have hgi : as.get i = as[i.1] := rfl
        dsimp only; split_ifs <;> omega
  · rw [toMPM_obj_split p B as hlen hsum σ]
    change mpmW p B * (∑ j : Fin (allJobs p B as).length, (fwdTime p B as hlen hsum bin j + 1)) +
      (∑ j : Fin (allJobs p B as).length,
        if ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1
        then fwdTime p B as hlen hsum bin j + 1 else 0) ≤ mpmK p B
    rw [fwd_sum_all p B as hlen hsum hcard hbinsum, fwd_sum_close p B as hlen hpos hsum hcard]
    simp [mpmK, mul_assoc]

-- Backward direction: `toMPM` feasible → `ExactFourBin`.

private theorem bwd_zero_idle (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B)
    (aIdx σIdx : Fin (allJobs p B as).length → ℕ)
    (ha_eq : ∀ j, aIdx j = if (allJobs p B as).get j = job1 then 1 else 2)
    (hinj : ∀ j₁ j₂, aIdx j₁ = aIdx j₂ → σIdx j₁ = σIdx j₂ → j₁ = j₂)
    (hobj : mpmW p B * (∑ j : Fin (allJobs p B as).length, (σIdx j + 1)) +
      (∑ j : Fin (allJobs p B as).length,
        if ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1
        then σIdx j + 1 else 0) ≤ mpmK p B) :
    (∀ j, σIdx j < p * (B + 8)) ∧
    (∑ j : Fin (allJobs p B as).length,
      if ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1
      then σIdx j + 1 else 0) ≤ mpmKstar p B := by
  classical
  set T := p * (B + 8)
  let S1 := Finset.univ.filter fun j : Fin (allJobs p B as).length => aIdx j = 1
  let S2 := Finset.univ.filter fun j : Fin (allJobs p B as).length => aIdx j = 2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext j; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true, ha_eq]; split_ifs <;> simp
  have hcard1 : S1.card = T := by
    have h1 : S1 = Finset.univ.filter fun j : Fin (allJobs p B as).length =>
        (allJobs p B as).get j = job1 := by
      ext j; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, ha_eq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by decide) h
    change S1.card = p * (B + 8)
    rw [h1, ← count_allJobs_job1 p B as hlen, List.count_eq_countP, List.countP_eq_length_filter]
    have hmap : (allJobs p B as).filter (· == job1) =
        ((List.finRange (allJobs p B as).length).filter
          fun j => (allJobs p B as).get j == job1).map (allJobs p B as).get := by
      conv_lhs => rw [← List.map_get_finRange (allJobs p B as)]
      rw [List.filter_map]; rfl
    rw [hmap, List.length_map]
    have hnodup : ((List.finRange (allJobs p B as).length).filter
        fun j => (allJobs p B as).get j == job1).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext j; simp
  have hcard2 : S2.card = T := by
    have htot : S1.card + S2.card = 2 * T := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin,
        length_allJobs p B as hlen hsum]
    omega
  have hinj1 : Set.InjOn σIdx S1 := fun x hx y hy hs =>
    hinj x y (by simp only [S1, Finset.mem_coe, Finset.mem_filter] at hx hy; omega) hs
  have hinj2 : Set.InjOn σIdx S2 := fun x hx y hy hs =>
    hinj x y (by simp only [S2, Finset.mem_coe, Finset.mem_filter] at hx hy; omega) hs
  have htri1 := sum_ge_triangular S1 σIdx 0 hinj1 (fun _ _ => Nat.zero_le _)
  have htri2 := sum_ge_triangular S2 σIdx 0 hinj2 (fun _ _ => Nat.zero_le _)
  rw [hcard1, show T * (2 * 0 + 1 + T) = T * (T + 1) by ring] at htri1
  rw [hcard2, show T * (2 * 0 + 1 + T) = T * (T + 1) by ring] at htri2
  have hsum_all_eq : ∑ j : Fin (allJobs p B as).length, (σIdx j + 1) =
      (∑ j ∈ S1, (σIdx j + 1)) + ∑ j ∈ S2, (σIdx j + 1) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hge_TT : T * (T + 1) ≤ ∑ j : Fin (allJobs p B as).length, (σIdx j + 1) := by omega
  have hKltW : mpmKstar p B < mpmW p B := mpmKstar_lt_mpmW p B hp
  have hsum_exact : ∑ j : Fin (allJobs p B as).length, (σIdx j + 1) = T * (T + 1) := by
    by_contra hne
    have hgt : T * (T + 1) + 1 ≤ ∑ j : Fin (allJobs p B as).length, (σIdx j + 1) := by omega
    have h1 : mpmW p B * (T * (T + 1) + 1) ≤
        mpmW p B * ∑ j : Fin (allJobs p B as).length, (σIdx j + 1) := Nat.mul_le_mul_left _ hgt
    have hKdef : mpmK p B = mpmW p B * (T * (T + 1)) + mpmKstar p B := by
      simp [mpmK, T, mul_assoc]
    rw [hKdef] at hobj
    have hdist : mpmW p B * (T * (T + 1) + 1) = mpmW p B * (T * (T + 1)) + mpmW p B := by ring
    omega
  have hclose_le : (∑ j : Fin (allJobs p B as).length,
      if ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1
      then σIdx j + 1 else 0) ≤ mpmKstar p B := by
    rw [hsum_exact] at hobj
    have hKdef : mpmK p B = mpmW p B * (T * (T + 1)) + mpmKstar p B := by
      simp [mpmK, T, mul_assoc]
    rw [hKdef] at hobj
    omega
  have htri1_eq : 2 * ∑ j ∈ S1, (σIdx j + 1) = S1.card * (S1.card + 1) := by rw [hcard1]; omega
  have htri2_eq : 2 * ∑ j ∈ S2, (σIdx j + 1) = S2.card * (S2.card + 1) := by rw [hcard2]; omega
  refine ⟨fun j => ?_, hclose_le⟩
  have hm : j ∈ S1 ∪ S2 := by rw [hunion]; exact Finset.mem_univ j
  rcases Finset.mem_union.1 hm with h1 | h2
  · simpa [hcard1] using lt_card_of_sum_eq_triangular S1 σIdx hinj1 htri1_eq j h1
  · simpa [hcard2] using lt_card_of_sum_eq_triangular S2 σIdx hinj2 htri2_eq j h2

private theorem bwd_skel_pin (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B)
    (σIdx : Fin (allJobs p B as).length → ℕ)
    (hlt_T : ∀ j, σIdx j < p * (B + 8))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < (allJobs p B as).length),
      (arcMask p B as)[k]'(by
        rw [length_arcMask p B as hp hlen hsum, ← length_allJobs p B as hlen hsum]; omega) = true →
      σIdx ⟨k, by omega⟩ + 1 ≤ σIdx ⟨k + 1, hk⟩) :
    ∀ (t : ℕ) (ht : t < p * (B + 8)),
      σIdx ⟨t, by rw [length_allJobs p B as hlen hsum]; omega⟩ = t := by
  set T := p * (B + 8)
  have hjlen := length_allJobs p B as hlen hsum
  have hge : ∀ (t : ℕ) (ht : t < T), t ≤ σIdx ⟨t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hstep t (by omega) (arcMask_getElem_skel p B as ht hp hlen hsum)
      omega
  have hle : ∀ (d : ℕ) (hd : d < T), σIdx ⟨T - 1 - d, by rw [hjlen]; omega⟩ + d ≤ T - 1 := by
    have hTpos : 1 ≤ T := by change 1 ≤ p * (B + 8); nlinarith
    intro d
    induction d with
    | zero =>
      intro hd
      have h0 : σIdx ⟨T - 1, by rw [hjlen]; omega⟩ < T := hlt_T ⟨T - 1, by rw [hjlen]; omega⟩
      simp only [Nat.sub_zero, Nat.add_zero]
      omega
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hlt_step : T - 1 - (d + 1) + 1 < p * (B + 8) := by change _ < T; omega
      have h2 := hstep (T - 1 - (d + 1)) (by rw [hjlen]; omega)
        (arcMask_getElem_skel p B as hlt_step hp hlen hsum)
      have heq : T - 1 - (d + 1) + 1 = T - 1 - d := by omega
      have h2' : σIdx ⟨T - 1 - (d + 1), by rw [hjlen]; omega⟩ + 1 ≤
          σIdx ⟨T - 1 - d, by rw [hjlen]; omega⟩ := by
        simpa only [heq] using h2
      omega
  intro t ht
  have h1 := hge t ht
  have h2 := hle (T - 1 - t) (by omega)
  have heq : T - 1 - (T - 1 - t) = t := by omega
  have h2' : σIdx ⟨t, by omega⟩ + (T - 1 - t) ≤ T - 1 := by simpa only [heq] using h2
  omega

private theorem bwd_sep_counts (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p)
    (uTime vTime : Fin as.length → ℕ)
    (hu_lt : ∀ i, uTime i < p * (B + 8)) (hv_lt : ∀ i, vTime i < p * (B + 8))
    (hu_slot : ∀ i, uTime i % (B + 8) < 4 ∨ 4 + B ≤ uTime i % (B + 8))
    (hv_slot : ∀ i, vTime i % (B + 8) < 4 ∨ 4 + B ≤ vTime i % (B + 8))
    (hu_inj : Function.Injective uTime) (hv_inj : Function.Injective vTime)
    (huv_disj : ∀ i₁ i₂, uTime i₁ ≠ vTime i₂)
    (hsep_lt : ∀ i, (uTime i + 4) / (B + 8) < (vTime i + 4) / (B + 8))
    (hv_sum : (∑ i : Fin as.length, (vTime i + 1)) ≤ mpmKstar p B) :
    (∀ r ∈ Finset.range p,
      (Finset.univ.filter fun i : Fin as.length => (uTime i + 4) / (B + 8) = r).card = 4) ∧
    (∀ i : Fin as.length, (vTime i + 4) / (B + 8) = (uTime i + 4) / (B + 8) + 1) := by
  classical
  set G := B + 8
  set T := p * G
  let sep (t : ℕ) : ℕ := (t + 4) / G
  have hGpos : 0 < G := by omega
  have hv_le_p (i : Fin as.length) : sep (vTime i) ≤ p := by
    have hlt : vTime i < p * G := hv_lt i
    have hmul : (p + 1) * G = p * G + G := by ring
    have hlt2 : vTime i + 4 < (p + 1) * G := by omega
    have hdiv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2)
    change (vTime i + 4) / G ≤ p; omega
  let c (r : ℕ) : ℕ := (Finset.univ.filter fun i : Fin as.length => sep (vTime i) = r).card
  let o (r : ℕ) : ℕ := (Finset.univ.filter fun i : Fin as.length => sep (uTime i) = r).card
  have hc0 : c 0 = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hlt : 0 < (vTime i + 4) / G := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsep_lt i)
    exact Nat.ne_of_gt hlt
  have hsep_cap : ∀ r ≤ p, o r + c r ≤ if r = 0 ∨ r = p then 4 else 8 := by
    intro r hr
    let Uset := (Finset.univ.filter fun i : Fin as.length => sep (uTime i) = r).image uTime
    let Vset := (Finset.univ.filter fun i : Fin as.length => sep (vTime i) = r).image vTime
    have hdisj_uv : Disjoint Uset Vset := by
      rw [Finset.disjoint_left]; intro t htU htV
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.1 htU
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.1 htV
      exact huv_disj i₁ i₂ heq.symm
    have hcard_uv : (Uset ∪ Vset).card = o r + c r := by
      rw [Finset.card_union_of_disjoint hdisj_uv,
        Finset.card_image_of_injective _ hu_inj, Finset.card_image_of_injective _ hv_inj]
    rw [← hcard_uv]
    have hmem : ∀ t ∈ Uset ∪ Vset, t < T ∧ sep t = r ∧ (t % G < 4 ∨ 4 + B ≤ t % G) := by
      intro t ht
      rcases Finset.mem_union.1 ht with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨hu_lt i, hi, hu_slot i⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨hv_lt i, hi, hv_slot i⟩
    split_ifs with hend
    · rcases hend with rfl | hrp
      · have hsub : Uset ∪ Vset ⊆ Finset.range 4 := fun t ht => by
          obtain ⟨_, hs, hslot⟩ := hmem t ht
          have h1 : t + 4 < G := (Nat.div_eq_zero_iff_lt hGpos).1 hs
          have : t % G = t := Nat.mod_eq_of_lt (by omega)
          rw [Finset.mem_range]; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : Uset ∪ Vset ⊆ Finset.Ico (T - 4) T := fun t ht => by
          obtain ⟨hlt, hs, _⟩ := hmem t ht
          change (t + 4) / G = r at hs
          have : p * G ≤ t + 4 := (Nat.le_div_iff_mul_le hGpos).1 (by omega)
          rw [Finset.mem_Ico]; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    · have hsub : Uset ∪ Vset ⊆ Finset.Ico (r * G - 4) (r * G + 4) := fun t ht => by
        obtain ⟨_, hs, hslot⟩ := hmem t ht
        change (t + 4) / G = r at hs
        have hlo : r * G ≤ t + 4 := (Nat.le_div_iff_mul_le hGpos).1 (by omega)
        have hhi : t + 4 < (r + 1) * G := (Nat.div_lt_iff_lt_mul hGpos).1 (by omega)
        have hmul1 : (r + 1) * G = G * r + G := by ring
        have hmul2 : r * G = G * r := Nat.mul_comm r G
        have hdiv : G * (t / G) + t % G = t := Nat.div_add_mod t G
        have hmodlt : t % G < G := Nat.mod_lt t hGpos
        have hbound : t < r * G + 4 := by
          have hq : t / G ≤ r := by
            have : t < (r + 1) * G := by omega
            have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
            omega
          rcases eq_or_lt_of_le hq with heq | hlt
          · rcases hslot with h | h
            · rw [← hdiv, heq]; omega
            · exfalso; rw [← hdiv, heq] at hhi; omega
          · have : t / G + 1 ≤ r := hlt
            have : G * (t / G) + G ≤ G * r := by
              have := Nat.mul_le_mul_left G this; rwa [Nat.mul_add, Nat.mul_one] at this
            omega
        rw [Finset.mem_Ico]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have hpref_sub : ∀ k, 1 ≤ k → k ≤ p →
      (Finset.univ.filter fun i : Fin as.length => sep (vTime i) ≤ k) ⊆
      (Finset.univ.filter fun i : Fin as.length => sep (uTime i) < k) := fun k _ _ i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sep] at hi ⊢
    have := hsep_lt i; omega
  have hsum_c_le : ∀ k, (Finset.univ.filter fun i : Fin as.length => sep (vTime i) ≤ k).card =
      ∑ r ∈ Finset.Ico 1 (k + 1), c r := fun k => by
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico,
        sep]
      have hpos : 1 ≤ (vTime i + 4) / G :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hsep_lt i))
      exact ⟨fun h => ⟨(vTime i + 4) / G, ⟨hpos, by omega⟩, rfl⟩,
        fun ⟨r, ⟨_, hr⟩, he⟩ => by omega⟩
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.2 fun i h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
  have hsum_o_lt : ∀ k, (Finset.univ.filter fun i : Fin as.length => sep (uTime i) < k).card =
      ∑ r ∈ Finset.range k, o r := fun k => by
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun h => ⟨sep (uTime i), h, rfl⟩, fun ⟨r, hr, he⟩ => by omega⟩
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.2 fun i h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
  let D (k : ℕ) : ℤ := ∑ r ∈ Finset.Ico 1 (k + 1), ((c r : ℤ) - 4)
  have hD0 : D 0 = 0 := by simp [D]
  have hDp : D p = 0 := by
    have hall : (Finset.univ.filter fun i : Fin as.length => sep (vTime i) ≤ p) = Finset.univ := by
      ext i; simp [hv_le_p i]
    have hc_sum : ∑ r ∈ Finset.Ico 1 (p + 1), c r = 4 * p := by
      rw [← hsum_c_le p, hall, Finset.card_univ, Fintype.card_fin, hlen]
    simp only [D, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      show p + 1 - 1 = p by omega, nsmul_eq_mul]
    have : (∑ r ∈ Finset.Ico 1 (p + 1), (c r : ℤ)) = (4 * p : ℤ) := by exact_mod_cast hc_sum
    rw [this]; ring
  have hD_step (r : ℕ) (hr : 1 ≤ r) : (c r : ℤ) - 4 = D r - D (r - 1) := by
    simp only [D]; rw [show r - 1 + 1 = r by omega, Finset.sum_Ico_succ_top hr]; ring
  have hD_pair : ∀ k ∈ Finset.Ico 1 (p + 1), D k + D (k - 1) ≤ 0 := by
    intro k hk; rw [Finset.mem_Ico] at hk
    have hcard_le := Finset.card_le_card (hpref_sub k hk.1 (by omega))
    rw [hsum_c_le k, hsum_o_lt k] at hcard_le
    have ho_bound : ∑ r ∈ Finset.range k, o r + ∑ r ∈ Finset.Ico 1 k, c r ≤ 4 + 8 * (k - 1) := by
      have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.add_assoc, ← Finset.sum_add_distrib]
      have ho0 : o 0 ≤ 4 := by
        have h := hsep_cap 0 (Nat.zero_le p)
        simpa only [hc0, Nat.add_zero, true_or, ↓reduceIte] using h
      have hor : ∀ r ∈ Finset.Ico 1 k, o r + c r ≤ 8 := fun r hr => by
        rw [Finset.mem_Ico] at hr; have hcap := hsep_cap r (by omega)
        have hne : ¬ (r = 0 ∨ r = p) := by omega
        rwa [ite_eq_right (fun h => absurd h hne)] at hcap
      have hsum8 : ∑ r ∈ Finset.Ico 1 k, (o r + c r) ≤ 8 * (k - 1) :=
        (Finset.sum_le_sum hor).trans (by simp [Nat.mul_comm])
      omega
    have hcombZ : (∑ r ∈ Finset.Ico 1 (k + 1), (c r : ℤ)) +
        (∑ r ∈ Finset.Ico 1 k, (c r : ℤ)) ≤ 4 + 8 * ((k : ℤ) - 1) := by
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk.1
      have hnat : (∑ r ∈ Finset.Ico 1 (k + 1), c r) + (∑ r ∈ Finset.Ico 1 k, c r) ≤
          4 + 8 * (k - 1) := by omega
      have := Int.ofNat_le.2 hnat; push_cast [hk1] at this; exact this
    have hDk : D k = (∑ r ∈ Finset.Ico 1 (k + 1), (c r : ℤ)) - 4 * (k : ℤ) := by
      simp only [D, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
        show k + 1 - 1 = k by omega, nsmul_eq_mul]; ring
    have hDk1 : D (k - 1) = (∑ r ∈ Finset.Ico 1 k, (c r : ℤ)) - 4 * ((k : ℤ) - 1) := by
      simp only [D, show k - 1 + 1 = k by omega, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul]
      rw [Nat.cast_sub hk.1]; ring
    linarith
  have hsep_lb : ∀ r ∈ Finset.Ico 1 (p + 1),
      (c r : ℤ) * (2 * ((r : ℤ) * G - 4) + 1 + c r) ≤
      2 * ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => sep (vTime i) = r),
        ((vTime i : ℤ) + 1) := by
    intro r hr; rw [Finset.mem_Ico] at hr
    have hrG : 4 ≤ r * G := by
      have := Nat.mul_le_mul_right G hr.1; omega
    have hlo : ∀ i ∈ Finset.univ.filter (fun i : Fin as.length => sep (vTime i) = r),
        r * G - 4 ≤ vTime i := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sep] at hi
      have : r * G ≤ vTime i + 4 := (Nat.le_div_iff_mul_le hGpos).1 (by omega); omega
    have hnat := sum_ge_triangular
      (Finset.univ.filter fun i : Fin as.length => sep (vTime i) = r)
      vTime (r * G - 4) (hv_inj.injOn) hlo
    have hz := Int.ofNat_le.2 hnat
    have hsubZ : ((r * G - 4 : ℕ) : ℤ) = (r : ℤ) * (G : ℤ) - 4 := by
      rw [Nat.cast_sub hrG]; push_cast; rfl
    push_cast [hsubZ] at hz; exact hz
  have hsq_le : ∑ r ∈ Finset.Ico 1 (p + 1), ((c r : ℤ) - 4) ^ 2 ≤ 0 := by
    have hsum_lb := Finset.sum_le_sum hsep_lb
    rw [← Finset.mul_sum] at hsum_lb
    have hfib : ∑ r ∈ Finset.Ico 1 (p + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => sep (vTime i) = r), (vTime i + 1) =
        ∑ i : Fin as.length, (vTime i + 1) :=
      Finset.sum_fiberwise_of_maps_to (f := fun i => vTime i + 1)
        (g := fun i => sep (vTime i)) (t := Finset.Ico 1 (p + 1))
        (fun i _ => by
          rw [Finset.mem_Ico]
          have hpos : 1 ≤ (vTime i + 4) / G :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hsep_lt i))
          have h2 : (vTime i + 4) / G ≤ p := hv_le_p i
          exact ⟨hpos, Nat.lt_succ_of_le h2⟩)
    have hfibZ : (∑ r ∈ Finset.Ico 1 (p + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => sep (vTime i) = r),
          ((vTime i : ℤ) + 1)) ≤ (mpmKstar p B : ℤ) := by
      have : (∑ r ∈ Finset.Ico 1 (p + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => sep (vTime i) = r), (vTime i + 1)) ≤
          mpmKstar p B := by rw [hfib]; exact hv_sum
      have := Int.ofNat_le.2 this; push_cast at this; exact this
    have hmain : (∑ r ∈ Finset.Ico 1 (p + 1),
        ((c r : ℤ) * (2 * ((r : ℤ) * G - 4) + 1 + c r) - (8 * (G : ℤ) * (r : ℤ) - 12))) ≤ 0 := by
      have hk := sum_kstar_identity p B hp
      have hGcast : (G : ℤ) = (B : ℤ) + 8 := by simp [G]
      rw [hGcast] at hsum_lb
      rw [Finset.sum_sub_distrib, hGcast, hk]; linarith
    have hident : ∀ r ∈ Finset.Ico 1 (p + 1),
        (c r : ℤ) * (2 * ((r : ℤ) * G - 4) + 1 + c r) - (8 * (G : ℤ) * (r : ℤ) - 12) =
        2 * (G : ℤ) * ((r : ℤ) * (D r - D (r - 1))) + ((c r : ℤ) - 4) + ((c r : ℤ) - 4) ^ 2 := by
      intro r hr; rw [Finset.mem_Ico] at hr; rw [← hD_step r hr.1]; ring
    have hsbp : (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) * (D r - D (r - 1))) =
        - ∑ k ∈ Finset.Ico 1 p, D k := by
      have hG : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), (D i - D (i - 1))) = D n := fun n => by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel, sub_self, add_zero, Finset.sum_range_sub D n, hD0, sub_zero]
      have hbp := Finset.sum_Ico_by_parts (f := fun r => (r : ℤ))
        (g := fun r => D r - D (r - 1)) (by omega : 1 < p + 1)
      simp only [smul_eq_mul, Nat.add_sub_cancel, hG, hDp, hD0, mul_zero, sub_zero, zero_sub] at hbp
      rw [hbp]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have hpair : 2 * (∑ k ∈ Finset.Ico 1 p, D k) =
        ∑ k ∈ Finset.Ico 1 (p + 1), (D k + D (k - 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_Ico_succ_top hp, hDp, add_zero]
      have hsh : (∑ k ∈ Finset.Ico 1 (p + 1), D (k - 1)) = ∑ k ∈ Finset.Ico 0 p, D k := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, ← Finset.sum_Ico_add']
        simp only [Nat.add_sub_cancel]
      rw [hsh, Finset.sum_eq_sum_Ico_succ_bot hp, hD0, zero_add, two_mul]
    rw [Finset.sum_congr rfl hident, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsbp] at hmain
    have hlin0 : ∑ r ∈ Finset.Ico 1 (p + 1), ((c r : ℤ) - 4) = 0 := hDp
    rw [hlin0, add_zero] at hmain
    have hD_nonpos : 2 * (∑ k ∈ Finset.Ico 1 p, D k) ≤ 0 := by
      rw [hpair]; exact Finset.sum_nonpos hD_pair
    have hGnn : (0 : ℤ) ≤ G := Int.natCast_nonneg G
    have hterm_nn : 0 ≤ -(G : ℤ) * (2 * ∑ k ∈ Finset.Ico 1 p, D k) := by nlinarith
    have hrew : 2 * (G : ℤ) * -∑ k ∈ Finset.Ico 1 p, D k =
        -(G : ℤ) * (2 * ∑ k ∈ Finset.Ico 1 p, D k) := by ring
    rw [hrew] at hmain; linarith
  have hc_eq_4 : ∀ r ∈ Finset.Ico 1 (p + 1), c r = 4 := fun r hr => by
    have hge := Finset.single_le_sum (f := fun k => ((c k : ℤ) - 4) ^ 2)
      (fun k _ => sq_nonneg _) hr
    have hnn : 0 ≤ ((c r : ℤ) - 4) ^ 2 := sq_nonneg _
    have hsub : (c r : ℤ) - 4 = 0 := sq_eq_zero_iff.1 (by linarith)
    omega
  have ho_le_4 : ∀ r ∈ Finset.range p, o r ≤ 4 := fun r hr => by
    rw [Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      have h := hsep_cap 0 (Nat.zero_le p)
      simpa only [hc0, Nat.add_zero, true_or, ↓reduceIte] using h
    · have hc4 := hc_eq_4 r (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hcap := hsep_cap r (by omega); have hne : ¬ (r = 0 ∨ r = p) := by omega
      rw [ite_eq_right (fun h => absurd h hne)] at hcap; omega
  have ho_sum : ∑ r ∈ Finset.range p, o r = 4 * p := by
    rw [← hsum_o_lt p]
    have hall : (Finset.univ.filter fun i : Fin as.length => sep (uTime i) < p) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h1 := hsep_lt i; have h2 := hv_le_p i
      change (uTime i + 4) / G < p; change (vTime i + 4) / G ≤ p at h2; omega
    rw [hall, Finset.card_univ, Fintype.card_fin, hlen]
  have ho_eq_4 : ∀ r ∈ Finset.range p, o r = 4 := fun r hr => by
    by_contra hne
    have hlt : o r < 4 := by have := ho_le_4 r hr; omega
    have hsum_lt := Finset.sum_lt_sum (fun k hk => ho_le_4 k hk) ⟨r, hr, hlt⟩
    simp at hsum_lt; omega
  refine ⟨ho_eq_4, fun i => ?_⟩
  have heq_sets : ∀ k, 1 ≤ k → k ≤ p →
      (Finset.univ.filter fun i : Fin as.length => sep (vTime i) ≤ k) =
      (Finset.univ.filter fun i : Fin as.length => sep (uTime i) < k) := fun k hk1 hkp => by
    refine Finset.eq_of_subset_of_card_le (hpref_sub k hk1 hkp) ?_
    rw [hsum_c_le k, hsum_o_lt k]
    have hs1 : ∑ r ∈ Finset.Ico 1 (k + 1), c r = 4 * k := by
      rw [Finset.sum_congr rfl fun r hr => hc_eq_4 r (by rw [Finset.mem_Ico] at hr ⊢; omega)]
      simp [Nat.mul_comm]
    have hs2 : ∑ r ∈ Finset.range k, o r = 4 * k := by
      rw [Finset.sum_congr rfl fun r hr => ho_eq_4 r (by rw [Finset.mem_range] at hr ⊢; omega)]
      simp [Nat.mul_comm]
    omega
  have h1 := hsep_lt i; have h2 := hv_le_p i
  change (vTime i + 4) / G ≤ p at h2
  have hmem : i ∈ Finset.univ.filter (fun j : Fin as.length => sep (uTime j) < sep (uTime i) + 1) :=
    by simp
  rw [← heq_sets (sep (uTime i) + 1) (by omega)
    (by change (uTime i + 4) / G + 1 ≤ p; omega)] at hmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sep] at hmem
  omega

private theorem toMPM_to_exactFourBin (p B : ℕ) (as : List ℕ)
    (hp : 1 ≤ p) (hlen : as.length = 4 * p)
    (hpos : ∀ a ∈ as, 1 ≤ a) (hsum : as.sum = p * B)
    (hf : MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (toMPM p B as)) :
    ExactFourBin p B as := by
  classical
  obtain ⟨a, σ, ⟨helig, hnoov, _⟩, hprec, hobj⟩ := hf
  set G := B + 8; set T := p * G
  have hjlen := length_allJobs p B as hlen hsum
  let aIdx (j : Fin (allJobs p B as).length) : ℕ := a (opOfFin p B as j)
  let σIdx (j : Fin (allJobs p B as).length) : ℕ := σ (opOfFin p B as j)
  have ha_eq (j : Fin (allJobs p B as).length) :
      aIdx j = if (allJobs p B as).get j = job1 then 1 else 2 := by
    have h := helig (opOfFin p B as j)
    rw [toMPM_eligible_eq p B as (opOfFin p B as j)] at h
    change aIdx j ∈ if (allJobs p B as).get j = job1 then [1] else [2] at h
    split_ifs at h ⊢ <;> simpa using h
  have hσ_inj (j₁ j₂ : Fin (allJobs p B as).length) (ha : aIdx j₁ = aIdx j₂)
      (hs : σIdx j₁ = σIdx j₂) : j₁ = j₂ := by
    by_contra hne
    have ho := hnoov (opOfFin p B as j₁) (opOfFin p B as j₂)
      (fun h => hne (congrArg Sigma.fst h)) ha
      (by rw [toMPM_opLength]; omega) (by rw [toMPM_opLength]; omega)
    rw [toMPM_opLength, toMPM_opLength] at ho
    change σIdx j₁ + 1 ≤ σIdx j₂ ∨ σIdx j₂ + 1 ≤ σIdx j₁ at ho; omega
  rw [toMPM_obj_split p B as hlen hsum σ] at hobj
  obtain ⟨hlt_T, hclose_le⟩ := bwd_zero_idle p B as hp hlen hsum aIdx σIdx ha_eq hσ_inj hobj
  have hstep : ∀ (k : ℕ) (hk : k + 1 < (allJobs p B as).length),
      (arcMask p B as)[k]'(by rw [length_arcMask p B as hp hlen hsum, ← hjlen]; omega) = true →
      σIdx ⟨k, by omega⟩ + 1 ≤ σIdx ⟨k + 1, hk⟩ := fun k hk hb => by
    have hmem : (k, k + 1) ∈ allArcs p B as := by
      rw [allArcs, mem_arcsFrom_iff]
      exact ⟨k, by rw [length_arcMask p B as hp hlen hsum, ← hjlen]; omega, by simp, hb⟩
    have hp' := hprec (opOfFin p B as ⟨k, by omega⟩) (opOfFin p B as ⟨k + 1, hk⟩) hmem
    rw [toMPM_opLength] at hp'; exact hp'
  have hpin := bwd_skel_pin p B as hp hlen hsum σIdx hlt_T hstep
  have hslot1 : ∀ j : Fin (allJobs p B as).length, T ≤ j.1 → aIdx j = 1 →
      (σIdx j) % G < 4 ∨ 4 + B ≤ (σIdx j) % G := fun j hj ha1 => by
    by_contra hmid
    have hlt := hlt_T j
    have hlt2 : σIdx j < (allJobs p B as).length := by rw [hjlen]; omega
    have hsk_a : aIdx ⟨σIdx j, hlt2⟩ = 1 := by
      rw [ha_eq, fwd_aIdx_skel p B as ⟨σIdx j, hlt2⟩ hlt]
      have hcond : 4 ≤ σIdx j % (B + 8) ∧ σIdx j % (B + 8) < 4 + B := by
        change ¬ (σIdx j % (B + 8) < 4 ∨ 4 + B ≤ σIdx j % (B + 8)) at hmid; omega
      simp [hcond]
    have heq := hσ_inj j ⟨σIdx j, hlt2⟩ (ha1.trans hsk_a.symm) (hpin (σIdx j) hlt).symm
    have : j.1 = σIdx j := congrArg Fin.val heq
    change σIdx j < T at hlt; omega
  have hslot2 : ∀ j : Fin (allJobs p B as).length, T ≤ j.1 → aIdx j = 2 →
      4 ≤ (σIdx j) % G ∧ (σIdx j) % G < 4 + B := fun j hj ha2 => by
    by_contra hsep
    have hlt := hlt_T j
    have hlt2 : σIdx j < (allJobs p B as).length := by rw [hjlen]; omega
    have hsk_a : aIdx ⟨σIdx j, hlt2⟩ = 2 := by
      rw [ha_eq, fwd_aIdx_skel p B as ⟨σIdx j, hlt2⟩ hlt]
      have hcond : ¬ (4 ≤ σIdx j % (B + 8) ∧ σIdx j % (B + 8) < 4 + B) := hsep
      simp [hcond]
    have heq := hσ_inj j ⟨σIdx j, hlt2⟩ (ha2.trans hsk_a.symm) (hpin (σIdx j) hlt).symm
    have : j.1 = σIdx j := congrArg Fin.val heq
    change σIdx j < T at hlt; omega
  let uJob (i : Fin as.length) : Fin (allJobs p B as).length :=
    ⟨itemBase p B as i, by have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩
  let vJob (i : Fin as.length) : Fin (allJobs p B as).length :=
    ⟨itemBase p B as i + as[i.1] + 1, by have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩
  have hu_a (i : Fin as.length) : aIdx (uJob i) = 1 := by
    rw [ha_eq]; have : (allJobs p B as).get (uJob i) = job1 :=
      itemJobs_getElem_open p B as i.isLt hlen hsum
    rw [this]; rfl
  have hv_a (i : Fin as.length) : aIdx (vJob i) = 1 := by
    rw [ha_eq]; have : (allJobs p B as).get (vJob i) = job1 :=
      itemJobs_getElem_close p B as i.isLt hlen hsum
    rw [this]; rfl
  have hm_a (i : Fin as.length) (r : ℕ) (hr : r < as[i.1]) :
      aIdx ⟨itemBase p B as i + 1 + r, by
        have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ = 2 := by
    rw [ha_eq]
    have : (allJobs p B as).get ⟨itemBase p B as i + 1 + r, by
        have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ = job2 :=
      itemJobs_getElem_mid p B as i.isLt hr hlen hsum
    rw [this]; decide
  have hchain : ∀ (i : Fin as.length) (k₁ d : ℕ) (hd : k₁ + d ≤ as[i.1] + 1),
      σIdx ⟨itemBase p B as i + k₁, by
        rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ + d ≤
      σIdx ⟨itemBase p B as i + (k₁ + d), by
        rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ := by
    intro i k₁ d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hih := ih (by omega)
      have hmk := arcMask_getElem_item p B as i.isLt
        (show k₁ + d < as[i.1] + 2 by omega) hp hlen hsum
      have htr : decide (k₁ + d < as[i.1] + 1) = true := decide_eq_true (by omega)
      have hs := hstep (itemBase p B as i + (k₁ + d))
        (by rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega) (hmk.trans htr)
      have hs' : σIdx ⟨itemBase p B as i + (k₁ + d), by
            rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ + 1 ≤
          σIdx ⟨itemBase p B as i + (k₁ + (d + 1)), by
            rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ := by
        simpa only [Nat.add_assoc] using hs
      omega
  have hu_inj : Function.Injective (fun i => σIdx (uJob i)) := fun i₁ i₂ h => by
    have hj := hσ_inj (uJob i₁) (uJob i₂) ((hu_a i₁).trans (hu_a i₂).symm) h
    have hv : itemBase p B as i₁ = itemBase p B as i₂ := congrArg Fin.val hj
    exact item_index_unique p B as (j := itemBase p B as i₁)
      ⟨le_rfl, by rw [itemBase_succ p B as i₁.isLt]; omega⟩
      ⟨by omega, by rw [itemBase_succ p B as i₂.isLt]; omega⟩
  have hv_inj : Function.Injective (fun i => σIdx (vJob i)) := fun i₁ i₂ h => by
    have hj := hσ_inj (vJob i₁) (vJob i₂) ((hv_a i₁).trans (hv_a i₂).symm) h
    have hv : itemBase p B as i₁ + as[i₁.1] + 1 = itemBase p B as i₂ + as[i₂.1] + 1 :=
      congrArg Fin.val hj
    exact item_index_unique p B as (j := itemBase p B as i₁ + as[i₁.1] + 1)
      ⟨by omega, by rw [itemBase_succ p B as i₁.isLt]; omega⟩
      ⟨by omega, by rw [itemBase_succ p B as i₂.isLt]; omega⟩
  have huv_disj : ∀ i₁ i₂, σIdx (uJob i₁) ≠ σIdx (vJob i₂) := fun i₁ i₂ h => by
    have hj := hσ_inj (uJob i₁) (vJob i₂) ((hu_a i₁).trans (hv_a i₂).symm) h
    have hv : itemBase p B as i₁ = itemBase p B as i₂ + as[i₂.1] + 1 := congrArg Fin.val hj
    have hi : i₁ = i₂ := item_index_unique p B as (i₁ := i₁) (i₂ := i₂) (j := itemBase p B as i₁)
      ⟨le_rfl, by rw [itemBase_succ p B as i₁.isLt]; omega⟩
      ⟨by rw [hv]; omega, by rw [hv, itemBase_succ p B as i₂.isLt]; omega⟩
    rw [hi] at hv; omega
  have hsep_lt : ∀ i : Fin as.length,
      (σIdx (uJob i) + 4) / G < (σIdx (vJob i) + 4) / G := fun i => by
    have hpos_i : 1 ≤ as[i.1] := hpos as[i.1] (List.getElem_mem i.isLt)
    let m0 : Fin (allJobs p B as).length :=
      ⟨itemBase p B as i + 1 + 0, by
        rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩
    have h1m : σIdx (uJob i) < σIdx m0 := by
      have hc := hchain i 0 1 (by omega)
      have e1 : (⟨itemBase p B as i + 0, by
          rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ :
          Fin (allJobs p B as).length) = uJob i := Fin.ext (by simp [uJob])
      have e2 : (⟨itemBase p B as i + (0 + 1), by
          rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ :
          Fin (allJobs p B as).length) = m0 := Fin.ext (by simp [m0])
      rw [e1, e2] at hc; omega
    have hm2 : σIdx m0 < σIdx (vJob i) := by
      have hc := hchain i 1 as[i.1] (by omega)
      have e1 : (⟨itemBase p B as i + 1, by
          rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ :
          Fin (allJobs p B as).length) = m0 := Fin.ext (by simp [m0])
      have e2 : (⟨itemBase p B as i + (1 + as[i.1]), by
          rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ :
          Fin (allJobs p B as).length) = vJob i := Fin.ext (by dsimp [vJob]; omega)
      rw [e1, e2] at hc; omega
    have hpair := sep_lt_of_mid B h1m hm2
      (hslot1 _ (by simp [uJob, itemBase, T, G]) (hu_a i))
      (hslot2 _ (by simp [m0, itemBase, T, G]; omega) (hm_a i 0 (by omega)))
      (hslot1 _ (by simp [vJob, itemBase, T, G]; omega) (hv_a i))
    change (σIdx (uJob i) + 4) / (B + 8) < (σIdx (vJob i) + 4) / (B + 8)
    omega
  have hv_sum : (∑ i : Fin as.length, (σIdx (vJob i) + 1)) ≤ mpmKstar p B := by
    have hv_job_inj : Function.Injective vJob := fun i₁ i₂ h => by
      have hv : itemBase p B as i₁ + as[i₁.1] + 1 = itemBase p B as i₂ + as[i₂.1] + 1 :=
        congrArg Fin.val h
      exact item_index_unique p B as (j := itemBase p B as i₁ + as[i₁.1] + 1)
        ⟨by omega, by rw [itemBase_succ p B as i₁.isLt]; omega⟩
        ⟨by omega, by rw [itemBase_succ p B as i₂.isLt]; omega⟩
    have hfilt : (Finset.univ.filter fun j : Fin (allJobs p B as).length =>
        ∃ i : Fin as.length, j.1 = itemBase p B as i + as[i.1] + 1) = Finset.univ.image vJob := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, Fin.ext hi.symm⟩, fun ⟨i, h⟩ => ⟨i, congrArg Fin.val h.symm⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_image (fun _ _ _ _ h => hv_job_inj h)] at hclose_le
    exact hclose_le
  obtain ⟨ho_eq_4, hsep_succ⟩ := bwd_sep_counts p B as hp hlen (fun i => σIdx (uJob i))
    (fun i => σIdx (vJob i)) (fun i => hlt_T _) (fun i => hlt_T _)
    (fun i => hslot1 _ (by simp [uJob, itemBase, T, G]) (hu_a i))
    (fun i => hslot1 _ (by simp [vJob, itemBase, T, G]; omega) (hv_a i))
    hu_inj hv_inj huv_disj hsep_lt hv_sum
  have hGpos : 0 < G := by omega
  let bin (i : Fin as.length) : Fin p :=
    ⟨(σIdx (uJob i) + 4) / G, by
      have h1 := hsep_lt i
      have hmul : (p + 1) * G = p * G + G := by ring
      have hvlt : σIdx (vJob i) < p * G := hlt_T (vJob i)
      have hlt2 : σIdx (vJob i) + 4 < (p + 1) * G := by omega
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2)
      omega⟩
  have hbin_card (q : Fin p) : (Finset.univ.filter fun i => bin i = q).card = 4 := by
    have : (Finset.univ.filter fun i : Fin as.length => bin i = q) =
        Finset.univ.filter fun i : Fin as.length => (σIdx (uJob i) + 4) / G = q.1 := by
      ext i; simp [bin, Fin.ext_iff]
    rw [this]; exact ho_eq_4 q.1 (Finset.mem_range.2 q.isLt)
  have hbin_le (q : Fin p) : (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) ≤ B := by
    let Q := Finset.univ.filter fun i : Fin as.length => bin i = q
    let Mset := Q.biUnion fun i => (Finset.univ : Finset (Fin as[i.1])).image fun r =>
      σIdx ⟨itemBase p B as i + 1 + r.1, by
        rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; have := r.isLt; omega⟩
    have hM_sub : Mset ⊆ Finset.Ico (q.1 * G + 4) (q.1 * G + 4 + B) := by
      intro t ht
      obtain ⟨i, hi, ht'⟩ := Finset.mem_biUnion.1 ht
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 ht'
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, bin, Fin.ext_iff] at hi
      let mj : Fin (allJobs p B as).length :=
        ⟨itemBase p B as i + 1 + r.1, by
          rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; have := r.isLt; omega⟩
      have h1m : σIdx (uJob i) < σIdx mj := by
        have hc := hchain i 0 (1 + r.1) (by have := r.isLt; omega)
        have e1 : (⟨itemBase p B as i + 0, by
            rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; omega⟩ :
            Fin (allJobs p B as).length) = uJob i := Fin.ext (by simp [uJob])
        have e2 : (⟨itemBase p B as i + (0 + (1 + r.1)), by
            rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; have := r.isLt; omega⟩ :
            Fin (allJobs p B as).length) = mj := Fin.ext (by dsimp [mj]; omega)
        rw [e1, e2] at hc; omega
      have hm2 : σIdx mj < σIdx (vJob i) := by
        have hc := hchain i (1 + r.1) (as[i.1] - r.1) (by have := r.isLt; omega)
        have e1 : (⟨itemBase p B as i + (1 + r.1), by
            rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; have := r.isLt; omega⟩ :
            Fin (allJobs p B as).length) = mj := Fin.ext (by dsimp [mj]; omega)
        have e2 : (⟨itemBase p B as i + (1 + r.1 + (as[i.1] - r.1)), by
            rw [hjlen]; have := itemBase_lt_two_T p B as i.isLt hlen hsum; have := r.isLt; omega⟩ :
            Fin (allJobs p B as).length) = vJob i :=
          Fin.ext (by dsimp [vJob]; have := r.isLt; omega)
        rw [e1, e2] at hc; have := r.isLt; omega
      have hmslot := hslot2 mj (by simp [mj, itemBase, T, G]; omega) (hm_a i r.1 r.isLt)
      have hpair := sep_lt_of_mid B h1m hm2
        (hslot1 _ (by simp [uJob, itemBase, T, G]) (hu_a i)) hmslot
        (hslot1 _ (by simp [vJob, itemBase, T, G]; omega) (hv_a i))
      have hv_eq := hsep_succ i
      have hq_eq : σIdx mj / G = q.1 := by
        change (σIdx (uJob i) + 4) / (B + 8) = q.1 at hi
        change (σIdx (vJob i) + 4) / (B + 8) = (σIdx (uJob i) + 4) / (B + 8) + 1 at hv_eq
        change σIdx mj / (B + 8) = q.1; omega
      have hdiv : G * (σIdx mj / G) + σIdx mj % G = σIdx mj := Nat.div_add_mod (σIdx mj) G
      rw [Finset.mem_Ico]
      change q.1 * G + 4 ≤ σIdx mj ∧ σIdx mj < q.1 * G + 4 + B
      have hcomm : G * q.1 = q.1 * G := Nat.mul_comm G q.1
      rw [hq_eq, hcomm] at hdiv; omega
    have hM_card : Mset.card = ∑ i ∈ Q, as.get i := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injOn]
        · exact Fintype.card_fin _
        · intro r₁ _ r₂ _ h
          have hj := hσ_inj _ _ ((hm_a i r₁.1 r₁.isLt).trans (hm_a i r₂.1 r₂.isLt).symm) h
          have hv := congrArg Fin.val hj; dsimp only at hv; exact Fin.ext (by omega)
      · intro i₁ _ i₂ _ hne; exact Finset.disjoint_left.2 fun t ht₁ ht₂ => by
          obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 ht₁
          obtain ⟨r₂, _, heq⟩ := Finset.mem_image.1 ht₂
          have hj := hσ_inj _ _ ((hm_a i₁ r₁.1 r₁.isLt).trans (hm_a i₂ r₂.1 r₂.isLt).symm) heq.symm
          have hv : itemBase p B as i₁ + 1 + r₁.1 = itemBase p B as i₂ + 1 + r₂.1 :=
            congrArg Fin.val hj
          exact hne (item_index_unique p B as (j := itemBase p B as i₁ + 1 + r₁.1)
            ⟨by omega, by rw [itemBase_succ p B as i₁.isLt]; have := r₁.isLt; omega⟩
            ⟨by omega, by rw [itemBase_succ p B as i₂.isLt]; have := r₂.isLt; omega⟩)
    have hle := Finset.card_le_card hM_sub
    rw [hM_card, Nat.card_Ico] at hle
    change (∑ i ∈ Q, as.get i) ≤ B; omega
  have hsum_as : ∑ i : Fin as.length, as.get i = as.sum := by
    clear * -
    induction as with
    | nil => simp
    | cons x xs ih =>
      change (∑ i : Fin (xs.length + 1), (x :: xs).get i) = (x :: xs).sum
      rw [Fin.sum_univ_succ, List.sum_cons]
      exact congrArg (x + ·) ih
  have hbin_eq (q : Fin p) : (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) = B := by
    by_contra hne
    have hlt : (∑ i ∈ Finset.univ.filter (fun i => bin i = q), as.get i) < B := by
      have := hbin_le q; omega
    have hsum_lt := Finset.sum_lt_sum (fun q' _ => hbin_le q') ⟨q, Finset.mem_univ q, hlt⟩
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
      hsum_as, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_lt
    omega
  exact ⟨bin, hbin_card, hbin_eq⟩

-- Exact 4-bin packing with `p ≥ 1` bins of capacity `B` and `4 * p` positive items summing to
-- `p * B` is equivalent to feasibility of `toMPM p B as`.
theorem toMPM_feasible_iff (p B : ℕ) (as : List ℕ)
    (hp : 1 ≤ p) (hlen : as.length = 4 * p)
    (hpos : ∀ a ∈ as, 1 ≤ a) (hsum : as.sum = p * B) :
    MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (toMPM p B as) ↔
      ExactFourBin p B as :=
  ⟨toMPM_to_exactFourBin p B as hp hlen hpos hsum,
    exactFourBin_to_toMPM p B as hp hlen hpos hsum⟩

end Internal
end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
