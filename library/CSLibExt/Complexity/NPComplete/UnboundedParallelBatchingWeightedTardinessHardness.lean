/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Hardness of unbounded parallel batching with weighted tardiness
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardiness

open BoundedParallelBatchingReleaseCompletion (batchLength)
open UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance
    UnboundedParallelBatchingReleaseWeightedTardinessFeasible Job proc)
open Partition BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Instance := UnboundedParallelBatchingReleaseWeightedTardinessInstance
private abbrev Feasible := UnboundedParallelBatchingReleaseWeightedTardinessFeasible

-- The input has sum `t` and length `n`. Block `i` contains an anchor and an item job.
private def gap (t i : ℕ) := (2 * i + 1) * (t + 1)
private def unitCost (t n : ℕ) := t * gap t n + 1
private def price (t n : ℕ) := unitCost t n + gap t n
private def budget (t n : ℕ) := t * price t n
private def duration (t n i : ℕ) := unitCost t n + gap t i
private def elapsed (t n i : ℕ) := i * unitCost t n + i * i * (t + 1)
private def deadline (t n i : ℕ) := elapsed t n (i + 1) + t

private def block (t n : ℕ) (a : ℕ × ℕ) : List Row :=
  [(duration t n a.2, 0, deadline t n a.2, budget t n + 1),
   (duration t n a.2 + 2 * a.1, 0, deadline t n a.2, 2 * a.1)]

private def jobs (t n i : ℕ) (xs : List ℕ) := (xs.zipIdx i).flatMap (block t n)

private def target (xs : List ℕ) : Instance :=
  (jobs xs.sum xs.length 0 xs, budget xs.sum xs.length)

private theorem duration_lower (t n i : ℕ) : unitCost t n + t < duration t n i := by
  unfold duration gap
  have := Nat.mul_le_mul_right (t + 1) (show 1 ≤ 2 * i + 1 by omega)
  omega

private theorem duration_step (t n i : ℕ) :
    duration t n (i + 1) = duration t n i + 2 * t + 2 := by
  unfold duration gap
  ring

private theorem elapsed_step (t n i : ℕ) :
    elapsed t n (i + 1) = elapsed t n i + duration t n i := by
  unfold elapsed duration gap
  ring

private theorem duration_upper {t n i : ℕ} (h : i ≤ n) : duration t n i ≤ price t n := by
  unfold duration price gap
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

private theorem target_wf (xs : List ℕ) : WellFormed (target xs) := by
  constructor <;> intro j hj <;> obtain ⟨⟨a, i⟩, _, h⟩ := List.mem_flatMap.mp hj <;>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl <;> simp only <;> have := duration_lower xs.sum xs.length i <;> omega

-- `P s l` allows a slot starting at `s` of length `l`, possibly longer than all its jobs.
private abbrev Slots := ℕ → ℕ → Prop

private def DisjointSlots (P : Slots) : Prop :=
  ∀ {s l u m}, P s l → P u m → s + l ≤ u ∨ u + m ≤ s ∨ (s = u ∧ l = m)

private def Fits (P : Slots) (js : List Row) (k : ℕ) : Prop :=
  ∃ s l : Fin js.length → ℕ,
    (∀ j, P (s j) (l j) ∧ (js.get j).1 ≤ l j) ∧
    ∑ j, (js.get j).2.2.2 * (s j + l j - (js.get j).2.2.1) ≤ k

private theorem fits_cons {P : Slots} {j : Row} {js : List Row} {k : ℕ} :
    Fits P (j :: js) k ↔ ∃ s l r, P s l ∧ j.1 ≤ l ∧ Fits P js r ∧
      j.2.2.2 * (s + l - j.2.2.1) + r ≤ k := by
  constructor
  · rintro ⟨s, l, hp, hk⟩
    erw [Fin.sum_univ_succ (n := js.length)] at hk
    exact ⟨s 0, l 0, _, (hp 0).1, (hp 0).2,
      ⟨fun i => s i.succ, fun i => l i.succ, fun i => hp i.succ, le_rfl⟩, hk⟩
  · rintro ⟨s, l, r, hp, hl, ⟨u, m, hu, hr⟩, hk⟩
    refine ⟨Fin.cons s u, Fin.cons l m, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨hp, hl⟩
      · simp only [Fin.cons_succ]
        exact hu i
    · erw [Fin.sum_univ_succ (n := js.length)]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (Nat.add_le_add_left hr _).trans hk

private theorem Fits.weaken {P Q : Slots} {js : List Row} {k : ℕ} (h : Fits P js k)
    (hPQ : ∀ s l, P s l → Q s l) : Fits Q js k := by
  obtain ⟨s, l, hp, hk⟩ := h
  exact ⟨s, l, fun j => ⟨hPQ _ _ (hp j).1, (hp j).2⟩, hk⟩

private theorem slots_of_feasible {I : Instance} (h : Feasible I) :
    ∃ P, DisjointSlots P ∧ Fits P I.1 I.2 := by
  obtain ⟨B, S, hseq, _, hk⟩ := h
  let L := batchLength (proc I) B
  refine ⟨fun s l => ∃ j, s = S (B j) ∧ l = L (B j), ?_,
    S ∘ B, L ∘ B, fun j => ⟨⟨j, rfl, rfl⟩, ?_⟩, hk⟩
  · rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    rcases lt_trichotomy (B i) (B j) with h | h | h
    · exact .inl (hseq i j h)
    · exact .inr (.inr ⟨congrArg S h, congrArg L h⟩)
    · exact .inr (.inl (hseq j i h))
  · exact Finset.le_sup (f := proc I) (b := j) (s := Finset.univ.filter fun i => B i = B j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private theorem feasible_of_slots {I : Instance} (hw : WellFormed I) {P : Slots}
    (hP : DisjointSlots P) (h : Fits P I.1 I.2) : Feasible I := by
  obtain ⟨s, l, hp, hk⟩ := h
  have pos (j : Job I) : 0 < l j := (hw.1 _ (List.get_mem _ _)).trans_le (hp j).2
  have hlen (j : Job I) : batchLength (proc I) s (s j) ≤ l j := by
    apply Finset.sup_le
    intro i hi
    have hij := (Finset.mem_filter.mp hi).2
    have h := hP (hp i).1 (hp j).1
    have : l i = l j := by have := pos i; have := pos j; omega
    exact (hp i).2.trans this.le
  refine ⟨s, id, ?_, ?_, ?_⟩
  · intro i j hij
    have h := hP (hp i).1 (hp j).1
    exact (Nat.add_le_add_left (hlen i) _).trans (by simp only [id]; omega)
  · intro j
    exact (hw.2 _ (List.get_mem _ _)).le.trans (Nat.zero_le _)
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) hk
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.add_le_add_left (hlen j) _) _)

-- The suffix at index `i`, with delay `z` and a first slot even for the empty suffix.
private def Plan (t n i z : ℕ) (xs : List ℕ) (k : ℕ) : Prop :=
  ∃ P, DisjointSlots P ∧ Fits P (jobs t n i xs) k ∧
    (∀ s l, P s l → elapsed t n i + z ≤ s) ∧
    ∃ l, P (elapsed t n i + z) l ∧ duration t n i ≤ l ∧
      elapsed t n i + z + l ≤ deadline t n i

private theorem prepend {t n i z a e k : ℕ} {xs : List ℕ} (hi : i < n) (ha : a ≤ t)
    (he : e = 0 ∨ e = 2 * a) (hz : z + e ≤ t)
    (h : Plan t n (i + 1) (z + e) xs k) :
    Plan t n i z (a :: xs) ((2 * a - e) * price t n + k) := by
  obtain ⟨P, hp, hf, hs, m, hm, hml, hmd⟩ := h
  let s := elapsed t n i + z
  let l := duration t n i + e
  let Q : Slots := fun u d => (u = s ∧ d = l) ∨ P u d
  have hnext : elapsed t n (i + 1) + (z + e) = s + l := by
    rw [elapsed_step]; unfold s l; omega
  have hl : s + l ≤ deadline t n i := by rw [← hnext]; exact Nat.add_le_add_left hz _
  have hafter (u d : ℕ) (hu : P u d) : s + l ≤ u := hnext ▸ hs u d hu
  have hd : DisjointSlots Q := by
    rintro u d v b (⟨rfl, rfl⟩ | hu) (⟨rfl, rfl⟩ | hv)
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inl (hafter _ _ hv)
    · exact .inr (.inl (hafter _ _ hu))
    · exact hp hu hv
  have hq : Q s l := .inl ⟨rfl, rfl⟩
  have hlong : duration t n i ≤ l := Nat.le_add_right _ _
  refine ⟨Q, hd, ?_, ?_, l, hq, hlong, hl⟩
  · simp only [jobs, List.zipIdx_cons, List.flatMap_cons, block, List.cons_append,
      List.nil_append, fits_cons]
    refine ⟨s, l, (2 * a - e) * price t n + k, hq, hlong, ?_, by simp [Nat.sub_eq_zero_of_le hl]⟩
    have ht := hf.weaken (Q := Q) (fun _ _ h => .inr h)
    rcases he with he | he
    · refine ⟨_, m, k, .inr hm, ?_, ht, ?_⟩
      · rw [duration_step] at hml; omega
      · rw [he, Nat.sub_zero]
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul_left
        unfold deadline at hmd ⊢
        rw [elapsed_step t n (i + 1)] at hmd
        have := duration_upper (t := t) (i := i + 1) hi
        omega
    · exact ⟨s, l, k, hq, by unfold l; omega, ht, by simp [he, Nat.sub_eq_zero_of_le hl]⟩
  · rintro u d (⟨rfl, rfl⟩ | hu)
    · exact le_rfl
    · exact (Nat.le_add_right s l).trans (hafter _ _ hu)

private theorem build_plan {t n i z : ℕ} {xs ys : List ℕ} (hy : ys.Sublist xs)
    (hi : i + xs.length ≤ n) (ht : xs.sum ≤ t) (hz : z + 2 * ys.sum ≤ t) :
    Plan t n i z xs (2 * (xs.sum - ys.sum) * price t n) := by
  induction hy generalizing i z with
  | slnil =>
    refine ⟨fun s l => s = elapsed t n i + z ∧ l = duration t n i, ?_, ?_,
      fun _ _ h => h.1.ge, duration t n i, ⟨rfl, rfl⟩, le_rfl, ?_⟩
    · rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact .inr (.inr ⟨rfl, rfl⟩)
    · simp [Fits, jobs]
    · rw [deadline, elapsed_step]; omega
  | @cons ys xs a hy ih =>
    simp only [List.length_cons, List.sum_cons] at hi ht ⊢
    have hle := hy.sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [show 2 * (a + xs.sum - ys.sum) = 2 * a + 2 * (xs.sum - ys.sum) by omega,
      Nat.add_mul]
    exact prepend (e := 0) (by omega) (by omega) (.inl rfl) (by omega)
      (ih (by omega) (by omega) (by omega))
  | @cons_cons ys xs a hy ih =>
    simp only [List.length_cons, List.sum_cons] at hi ht hz ⊢
    have h := prepend (i := i) (a := a) (e := 2 * a) (z := z) (by omega) (by omega)
      (.inr rfl) (by omega) (ih (i := i + 1) (z := z + 2 * a) (by omega) (by omega) (by omega))
    simpa only [Nat.add_sub_add_left, Nat.sub_self, Nat.zero_mul, Nat.zero_add] using h

private theorem schedule {xs : List ℕ} (h : PartitionFeasible xs) : Feasible (target xs) := by
  obtain ⟨ys, hy, hsum⟩ := h
  obtain ⟨P, hp, hf, _⟩ := build_plan (t := xs.sum) (n := xs.length) (i := 0) (z := 0)
    hy (by omega) le_rfl (by omega)
  rw [show 2 * (xs.sum - ys.sum) = xs.sum by omega] at hf
  exact feasible_of_slots (target_wf xs) hp hf

private theorem read_plan {P : Slots} {t n i z k : ℕ} {xs : List ℕ} (hp : DisjointSlots P)
    (hk : k ≤ budget t n) (hz : z ≤ t)
    (hstart : ∀ s l, P s l → duration t n i ≤ l → elapsed t n i + z ≤ s)
    (hf : Fits P (jobs t n i xs) k) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ z + 2 * ys.sum ≤ t ∧
      2 * (xs.sum - ys.sum) * unitCost t n ≤ k := by
  induction xs generalizing i z k with
  | nil => exact ⟨[], .slnil, by simpa, by simp⟩
  | cons a xs ih =>
    simp only [jobs, List.zipIdx_cons, List.flatMap_cons, block, List.cons_append,
      List.nil_append, fits_cons] at hf
    obtain ⟨s, l, r, hs, hl, ⟨u, m, b, hu, hm, ht, hr⟩, hc⟩ := hf
    have hs0 := hstart _ _ hs hl
    have hon : s + l ≤ deadline t n i := by
      by_contra! h
      have := Nat.le_mul_of_pos_right (budget t n + 1) (Nat.sub_pos_of_lt h)
      omega
    unfold deadline at hon hr
    have ht0 := elapsed_step t n i
    have hmin := duration_lower t n i
    have hnext (v d : ℕ) (hv : P v d) (hd : duration t n (i + 1) ≤ d) : s + l ≤ v := by
      rw [duration_step] at hd
      have := hstart v d hv (by omega)
      have := hp hs hv
      omega
    obtain ⟨ys, hy, hyz, hyk⟩ := ih (i := i + 1) (z := s + l - elapsed t n (i + 1))
      (k := b) (by omega) (by omega) (fun v d hv hd => by have := hnext v d hv hd; omega) ht
    by_cases h : duration t n i + 2 * a ≤ l
    · refine ⟨a :: ys, hy.cons_cons a, ?_, ?_⟩
      · rw [List.sum_cons]; omega
      · rw [List.sum_cons, List.sum_cons, Nat.add_sub_add_left]; omega
    · have hu0 := hstart _ _ hu (by omega)
      have hsep := hp hs hu
      have hlate : unitCost t n ≤ u + m - (elapsed t n (i + 1) + t) := by omega
      have hcost := Nat.mul_le_mul_left (2 * a) hlate
      have hle := hy.sum_le_sum (fun _ _ => Nat.zero_le _)
      refine ⟨ys, hy.cons a, by omega, ?_⟩
      rw [List.sum_cons, show 2 * (a + xs.sum - ys.sum) = 2 * a + 2 * (xs.sum - ys.sum) by
        omega, Nat.add_mul]
      omega

private theorem extract {xs : List ℕ} (h : Feasible (target xs)) : PartitionFeasible xs := by
  obtain ⟨P, hp, hf⟩ := slots_of_feasible h
  obtain ⟨ys, hy, hys, hk⟩ := read_plan (xs := xs) (t := xs.sum) (n := xs.length)
    (i := 0) (z := 0) (k := budget xs.sum xs.length) hp le_rfl (Nat.zero_le _)
    (fun _ _ _ _ => by simp [elapsed]) hf
  refine ⟨ys, hy, ?_⟩
  by_contra hne
  have hlarge := Nat.mul_le_mul_right (unitCost xs.sum xs.length)
    (show xs.sum + 1 ≤ 2 * (xs.sum - ys.sum) by omega)
  have hsmall : budget xs.sum xs.length < (xs.sum + 1) * unitCost xs.sum xs.length := by
    rw [budget, price, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (by unfold unitCost; omega) _
  exact (hlarge.trans hk).not_gt hsmall

private theorem poly_sum : PolyRaw (fun xs : List ℕ => xs.sum) := by
  refine ⟨fun x => firstFrame (reduceToSubsetSum x),
    MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame, fun xs => ?_⟩
  simp [reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]

private theorem poly_target : PolyRaw target := by
  have hn : PolyRaw (fun xs : List ℕ => xs.length) := PolyRaw.length
  have hg : PolyRaw (fun xs : List ℕ => gap xs.sum xs.length) :=
    (((PolyRaw.const 2).natMul hn).natAdd (PolyRaw.const 1)).natMul
      (poly_sum.natAdd (PolyRaw.const 1))
  have hu : PolyRaw (fun xs : List ℕ => unitCost xs.sum xs.length) :=
    (poly_sum.natMul hg).natAdd (PolyRaw.const 1)
  have hk : PolyRaw (fun xs : List ℕ => budget xs.sum xs.length) :=
    poly_sum.natMul (hu.natAdd hg)
  refine PolyRaw.pair (PolyRaw.listFlatMapIdx (h := fun xs : List ℕ => xs)
    (f := fun xs => block xs.sum xs.length) PolyRaw.id ?_) hk
  have ht : PolyRaw (fun p : List ℕ × ℕ × ℕ => p.1.sum) := PolyRaw.fst.comp poly_sum
  have hi : PolyRaw (fun p : List ℕ × ℕ × ℕ => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have ha : PolyRaw (fun p : List ℕ × ℕ × ℕ => 2 * p.2.1) :=
    (PolyRaw.const 2).natMul (PolyRaw.snd.comp PolyRaw.fst)
  have hc := hi.natAdd (PolyRaw.const 1)
  have hs := ht.natAdd (PolyRaw.const 1)
  have hbase := (PolyRaw.fst (β := ℕ × ℕ)).comp hu
  have hd := ((hc.natMul hbase).natAdd ((hc.natMul hc).natMul hs)).natAdd ht
  have hp := hbase.natAdd ((((PolyRaw.const 2).natMul hi).natAdd (PolyRaw.const 1)).natMul hs)
  exact (hp.pair ((PolyRaw.const 0).pair (hd.pair
    ((PolyRaw.fst.comp hk).natAdd (PolyRaw.const 1))))).cons
      (((hp.natAdd ha).pair ((PolyRaw.const 0).pair (hd.pair ha))).singleton)

private def bad : Instance := ([(0, 0, 0, 0)], 0)

private theorem partition_reduces :
    Cslib.Complexity.PolyManyOneRed partitionDec unboundedParallelBatchingWeightedTardinessDec := by
  classical
  refine ⟨fun x => bitEncode ((bitDecode (α := List ℕ) x).elim bad target), ?_, ?_⟩
  · exact (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (polyDecodable_list polyDecodable_nat) poly_target bad).comp KeyTheorems.PHCollapse.polyEncode
  · intro x
    unfold partitionDec unboundedParallelBatchingWeightedTardinessDec
    rw [bitDecode_bitEncode]
    cases hd : bitDecode (α := List ℕ) x with
    | none => simp [bad, WellFormed, UnboundedParallelBatchingReleaseWeightedTardiness.WellFormed]
    | some xs =>
      have he : PartitionFeasible xs ↔ Feasible (target xs) := ⟨schedule, extract⟩
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => decide_eq_true ⟨target_wf xs, he.mp (of_decide_eq_true h)⟩,
        fun h => decide_eq_true (he.mpr (of_decide_eq_true h).2)⟩

/-- **SAT reduces to UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS (`1|p-batch|Σw_iT_i`).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker et al. (1998); Brucker and Knust, class bat_p. -/
public theorem satDec_polyManyOneRed_unboundedParallelBatchingWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unboundedParallelBatchingWeightedTardinessDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1)
    partition_reduces

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardiness
