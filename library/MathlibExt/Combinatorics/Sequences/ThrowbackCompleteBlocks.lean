/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Sequences.ThrowbackSequences
import all MathlibExt.Combinatorics.Sequences.ThrowbackFrequency
import all MathlibExt.Combinatorics.Sequences.ThrowbackPeriodicity
import all MathlibExt.Combinatorics.Sequences.ThrowbackUniformRecurrence

/-!
# Reading throwback configurations from minimal complete blocks

Count the leader times not already occupied by smaller terms. In this clock the rank of a
tracked term runs backwards cyclically, starting at zero. This identifies the nonnegative
part of each partial placement with the corresponding filtered leader sequence. A complete
block reveals every tracked position: follow each term up to its first turn as leader,
then undo the position updates. Periodicity handles blocks starting at negative indices.
-/

namespace MetaMathlibExt
namespace ThrowbackBlocks

open throwbackSequence_limiting_frequency_ne_zero

private noncomputable abbrev pos (X : ℕ → ℕ) (i k : ℕ) :=
  position (Set.mem_range_self i : X i ∈ Set.range X) k
private noncomputable abbrev rank (X : ℕ → ℕ) (i k : ℕ) :=
  rankAt (Set.mem_range_self i : X i ∈ Set.range X) k
private abbrev head (X : ℕ → ℕ) (t : ℕ) := row X t 0
private abbrev clock (X : ℕ → ℕ) (i t : ℕ) := Nat.count (fun k => X i ≤ head X k) t
private abbrev period (X : ℕ → ℕ) (i : ℕ) := X i - i + 1

private lemma index_bound {X : ℕ → ℕ} (hX : StrictMono X) (t p : ℕ) : p ≤ row X t p := by
  induction t generalizing p with
  | zero => exact hX.id_le p
  | succ t ih =>
    rw [row, Function.iterate_succ_apply']
    exact throwbackSequence_uniformly_recurrent.index_le_throwback ih p

private lemma pos_le {X : ℕ → ℕ} (hX : StrictMono X) (i k : ℕ) : pos X i k ≤ X i :=
  (index_bound hX k _).trans_eq (position_value ..)

private lemma smaller_count {X : ℕ → ℕ} (hX : StrictMono X) (i : ℕ) :
    (smaller X (X i)).card = i := by
  rw [smaller_ncard X hX.injective]
  have eqn : {j | X j < X i} = (Finset.range i : Set ℕ) := by ext; simp [hX.lt_iff_lt]
  rw [eqn, Set.ncard_coe_finset, Finset.card_range]

private lemma rank_zero {X : ℕ → ℕ} (hX : StrictMono X) (i : ℕ) : rank X i 0 = 0 := by
  rw [rank, rankAt, position_eq hX.injective _ (show row X 0 i = X i from rfl)]
  apply Nat.eq_zero_of_le_zero
  calc Nat.count (fun j => X i ≤ row X 0 j) i ≤ Nat.count (fun _ => False) i :=
         Nat.count_mono_left fun j hj h => (not_le_of_gt (hX hj)) h
       _ = 0 := by simp [Nat.count_eq_card_filter_range]

private lemma balance {X : ℕ → ℕ} (hX : StrictMono X) (i t : ℕ) :
    rank X i (t + 1) + (if X i ≤ head X t then 1 else 0) = rank X i t +
      period X i * (if head X t = X i then 1 else 0) := by
  have h := rankAt_balance hX.injective (Set.mem_range_self i) (pos_le hX i t)
    (fun p hp => hp.trans (index_bound hX (t + 1) p))
  simpa only [smaller_count hX] using h

private lemma rank_leader {X : ℕ → ℕ} (hX : StrictMono X) (i t : ℕ) (h : X i ≤ head X t) :
    rank X i t = 0 ↔ head X t = X i := by
  constructor
  · intro z; by_contra ne
    have hp : 0 < pos X i t := Nat.pos_of_ne_zero fun e => ne (by
      change row X t 0 = _; rw [← e]; exact position_value ..)
    have one := Nat.count_monotone (fun j => X i ≤ row X t j) hp
    rw [rank, rankAt] at z
    simp [Nat.count_succ, h, z] at one
  · intro hh; rw [rank, rankAt, position_eq hX.injective _ hh, Nat.count_zero]

-- The rank plus the number of eligible leaders is a multiple of the reinsertion period.
private lemma rank_clock {X : ℕ → ℕ} (hX : StrictMono X) (i t : ℕ) :
    rank X i t < period X i ∧ period X i ∣ clock X i t + rank X i t := by
  induction t with
  | zero => simp [rank_zero hX, clock, period]
  | succ t ih =>
    have b := balance hX i t
    have d : 0 < period X i := Nat.succ_pos _
    rw [clock, Nat.count_succ]; change _ ∧ period X i ∣
      clock X i t + (if X i ≤ head X t then 1 else 0) + rank X i (t + 1)
    constructor
    · by_cases e : head X t = X i
      · have hz := (rank_leader hX i t e.ge).mpr e
        simp only [e, le_refl, ite_true, mul_one, hz, zero_add] at b; omega
      · simp only [e, ite_false, mul_zero, add_zero] at b; split_ifs at b <;> omega
    · rw [show clock X i t + (if X i ≤ head X t then 1 else 0) + rank X i (t + 1) =
          (clock X i t + rank X i t) + period X i * (if head X t = X i then 1 else 0) by omega]
      exact dvd_add ih.2 (dvd_mul_right ..)

private lemma hit {X : ℕ → ℕ} (hX : StrictMono X) (i t : ℕ) (h : X i ≤ head X t) :
    period X i ∣ clock X i t ↔ head X t = X i := by
  rw [← rank_leader hX i t h]
  obtain ⟨lt, div⟩ := rank_clock hX i t
  constructor
  · intro c; exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_right c).mpr div) lt
  · intro e; simpa only [e, add_zero] using div

private def project (b x : ℕ) : Option ℕ := if x ≤ b then some x else none

private lemma openCount_nat (P : ℤ → Option ℕ) (t : ℕ) :
    partialPlacement_periodic.openCount P (sInf {p : ℕ | P p = none} : ℕ) t =
      (Nat.count (fun j : ℕ => P j = none) t : ℤ) := by
  let s := sInf {p : ℕ | P p = none}
  induction t with
  | zero =>
    have empty : (Finset.Ico (0 : ℤ) s).filter (fun j => P j = none) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro j hj
      obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj0, hjlt⟩ := Finset.mem_Ico.mp hj
      have hjn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      have le : s ≤ j.toNat := Nat.sInf_le (show P (j.toNat : ℤ) = none by rwa [hjn])
      omega
    change partialPlacement_periodic.openCount P (s : ℤ) 0 = 0
    simp [partialPlacement_periodic.openCount, empty]
  | succ t ih =>
    rw [Nat.cast_succ, partialPlacement_periodic.openCount_succ, ih, Nat.count_succ]
    split_ifs <;> simp

private lemma head_mem (X : ℕ → ℕ) (t : ℕ) : head X t ∈ Set.range X := by
  rw [← row_range X t]; exact Set.mem_range_self 0

-- Open slots in stage n are exactly the leader times of values at least X (n + 1).
private lemma placed {X : ℕ → ℕ} (hX : StrictMono X) (n t : ℕ) :
    partialPlacement X n t = project (X n) (head X t) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨a, ha⟩ := head_mem X t
    have small : X 0 ≤ head X t := ha ▸ hX.monotone (Nat.zero_le a)
    have eqClock : clock X 0 t = t := by
      rw [clock, Nat.count_eq_card_filter_range]; suffices ∀ j, X 0 ≤ head X j by simp [this]
      intro j; obtain ⟨b, hb⟩ := head_mem X j
      exact hb ▸ hX.monotone (Nat.zero_le b)
    have H := hit hX 0 t small
    simp only [eqClock, period, Nat.sub_zero] at H
    simp only [partialPlacement, project, ← Nat.cast_one (R := ℤ), ← Nat.cast_add,
      Int.natCast_dvd_natCast, H]
    split_ifs <;> simp_all; omega
  | succ n ih =>
    let P := partialPlacement X n
    let s : ℤ := (sInf {p : ℕ | P p = none} : ℕ)
    change (if P t = none ∧
        ((X (n + 1) : ℤ) - (n + 1) + 1) ∣ partialPlacement_periodic.openCount P s t
      then some (X (n + 1)) else P t) = _
    have gap (j : ℕ) : X n < head X j ↔ X (n + 1) ≤ head X j := by
      obtain ⟨b, hb⟩ := head_mem X j
      rw [← hb, hX.lt_iff_lt, hX.le_iff_le]; omega
    have opens (j : ℕ) : P j = none ↔ X (n + 1) ≤ head X j := by
      rw [show P (j : ℤ) = project (X n) (head X j) from ih j, project]
      split_ifs <;> simp_all [← gap]
    have cnt := count_congr_below t (fun j _ => opens j)
    rw [show partialPlacement_periodic.openCount P s t = (clock X (n + 1) t : ℤ) from
      (openCount_nat P t).trans (congrArg Nat.cast cnt)]
    have index : n + 1 ≤ X (n + 1) := hX.id_le (n + 1)
    have hd : (X (n + 1) : ℤ) - (n + 1) + 1 = (period X (n + 1) : ℤ) := by
      simp only [period, Nat.cast_sub index, Nat.cast_succ]
    simp only [hd, Int.natCast_dvd_natCast, opens t]
    by_cases h : X (n + 1) ≤ head X t
    · have old := (opens t).mpr h
      simp only [h, true_and, hit hX _ _ h, project]; split_ifs <;> simp_all; omega
    · have hle : head X t ≤ X n := by simpa only [← gap, not_lt] using h
      simp [P, ih t, project, hle, hle.trans (hX.monotone (Nat.le_succ _)), h]

private abbrev sameConfig (X : ℕ → ℕ) (n k l : ℕ) := ∀ i ≤ n, pos X i k = pos X i l

private lemma head_eq_iff {X : ℕ → ℕ} (hX : StrictMono X) (i k : ℕ) :
    pos X i k = 0 ↔ head X k = X i := by
  constructor
  · intro h; change row X k 0 = _; rw [← h]; exact position_value ..
  · exact position_eq hX.injective _

private lemma project_eq {x y b} (h : ∀ z ≤ b, x = z ↔ y = z) : project b x = project b y := by
  by_cases hx : x ≤ b
  · rw [← (h x hx).mp rfl]
  · have hy : ¬ y ≤ b := fun hy => hx (((h y hy).mpr rfl) ▸ hy)
    simp [project, hx, hy]

private lemma observe {X : ℕ → ℕ} (hX : StrictMono X) {n k l} (h : sameConfig X n k l) :
    project (X n) (head X k) = project (X n) (head X l) := by
  apply project_eq; intro z hz
  by_cases occ : z ∈ Set.range X
  · obtain ⟨i, rfl⟩ := occ
    rw [← head_eq_iff hX, ← head_eq_iff hX, h i (hX.le_iff_le.mp hz)]
  · exact iff_of_false (fun e => occ (e ▸ head_mem X k)) (fun e => occ (e ▸ head_mem X l))

private def move (b q : ℕ) := if q = 0 then b else if q ≤ b then q - 1 else q

private lemma move_injective (b : ℕ) : Function.Injective (move b) := by
  intro p q e; simp only [move] at e; split_ifs at e <;> omega

private lemma move_pos {X : ℕ → ℕ} (hX : StrictMono X) {i n} (hi : i ≤ n) (t : ℕ) :
    pos X i (t + 1) = move (min (head X t) (X n + 1)) (pos X i t) := by
  apply position_eq hX.injective _
  let p := pos X i t
  have hp : row X t p = X i := position_value ..
  have le : p ≤ X n := (pos_le hX i t).trans (hX.monotone hi)
  by_cases zero : p = 0
  · have hur : head X t = X i := (head_eq_iff hX i t).mp zero
    have hm : min (head X t) (X n + 1) = head X t :=
      min_eq_left (hur ▸ (hX.monotone hi).trans (Nat.le_succ _))
    change row X (t + 1) (move _ p) = _
    simp only [move, zero, ite_true, hm, step, head, lt_irrefl, ite_false, ite_true]; exact hur
  · change row X (t + 1) (move _ p) = _
    by_cases before : p ≤ head X t
    · have hb : p ≤ min (head X t) (X n + 1) := le_min before (by omega)
      rw [move, ite_eq_right zero, ite_eq_left hb, step,
        ite_eq_left (by change p - 1 < head X t; omega),
        Nat.sub_add_cancel (by omega)]; exact hp
    · have hn : ¬ p ≤ min (head X t) (X n + 1) := fun h => before (h.trans (min_le_left ..))
      simp only [move, ite_eq_right zero, ite_eq_right hn, step,
        ite_eq_right (by omega : ¬ p < head X t),
        ite_eq_right (by change p ≠ head X t; omega)]; exact hp

private lemma match_step {X : ℕ → ℕ} (hX : StrictMono X) {i n k l : ℕ} (hi : i ≤ n)
    (hh : project (X n) (head X k) = project (X n) (head X l)) :
    pos X i (k + 1) = pos X i (l + 1) ↔ pos X i k = pos X i l := by
  have e : min (head X k) (X n + 1) = min (head X l) (X n + 1) := by
    unfold project at hh; split_ifs at hh <;> simp_all
  rw [move_pos hX hi, move_pos hX hi, e]; exact (move_injective _).eq_iff

private lemma observations {X : ℕ → ℕ} (hX : StrictMono X) {n k l} (h : sameConfig X n k l)
    (a : ℕ) : partialPlacement X n ((k + a : ℕ) : ℤ) = partialPlacement X n ((l + a : ℕ) : ℤ) := by
  have cfg : sameConfig X n (k + a) (l + a) := by
    induction a with
    | zero => exact h
    | succ a ih => exact fun i hi => (match_step hX hi (observe hX ih)).mpr (ih i hi)
  rw [placed hX, placed hX]; exact observe hX cfg

private abbrev complete (X : ℕ → ℕ) (n : ℕ) (z : ℤ) (L : ℕ) :=
  ∀ i ≤ n, ∃ t < L, partialPlacement X n (z + t) = some (X i)
private noncomputable abbrev lengthAt (X : ℕ → ℕ) (n : ℕ) (z : ℤ) := sInf {L | complete X n z L}
private noncomputable abbrev blockAt (X : ℕ → ℕ) (n : ℕ) (z : ℤ) :=
  (List.range (lengthAt X n z)).map fun t => partialPlacement X n (z + t)

private lemma complete_at {X : ℕ → ℕ} (hX : StrictMono X) (hX0 : 0 < X 0) (n k : ℕ) :
    complete X n k (lengthAt X n k) := by
  apply Nat.sInf_mem (s := {L | complete X n k L})
  have hitTime (i : Fin (n + 1)) :
      ∃ t : ℕ, partialPlacement X n ((k + t : ℕ) : ℤ) = some (X i) := by
    obtain ⟨j, hj, he⟩ := reaches (fun b => hX0.trans_le (hX.monotone (Nat.zero_le b)))
      hX.injective (pos X i k) k
    refine ⟨j - k, ?_⟩
    rw [Nat.add_sub_of_le hj, placed hX]
    have hv : head X j = X i := he.trans (position_value ..)
    simp [project, hv, hX.monotone (Nat.le_of_lt_succ i.isLt)]
  choose time ht using hitTime
  refine ⟨Finset.univ.sup time + 1, fun i hi => ?_⟩
  let j : Fin (n + 1) := ⟨i, by omega⟩
  exact ⟨time j, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)), by simpa using ht j⟩

private lemma map_cast (s : List ℕ) : (s : List ℤ) = s.map Nat.cast := by
  induction s <;> simp_all

private lemma block_congr {X : ℕ → ℕ} {n : ℕ} {z w : ℤ}
    (h : ∀ t : ℕ, partialPlacement X n (z + t) = partialPlacement X n (w + t)) :
    blockAt X n z = blockAt X n w := by
  have eqn : {L | complete X n z L} = {L | complete X n w L} := by ext L; simp only [complete, h]
  have e : lengthAt X n z = lengthAt X n w := congrArg sInf eqn
  simp only [blockAt, map_cast, List.map_map, Function.comp_def, e, h]

private lemma config_of_block {X : ℕ → ℕ} (hX : StrictMono X) (hX0 : 0 < X 0) {n k l : ℕ}
    (eqn : blockAt X n k = blockAt X n l) : sameConfig X n k l := by
  let L := lengthAt X n k
  have H (t : ℕ) (ht : t < L) :
      project (X n) (head X (k + t)) = project (X n) (head X (l + t)) := by
    rw [← placed hX, ← placed hX]
    have normeq := eqn
    simp only [blockAt, map_cast, List.map_map, Function.comp_def] at normeq
    have e := List.getElem_of_eq normeq (i := t) (by
      simpa only [List.length_map, List.length_range] using ht)
    simpa only [List.getElem_map, List.getElem_range, Nat.cast_add] using e
  intro i hi
  obtain ⟨t, ht, hit⟩ := complete_at hX hX0 n k i hi
  have back : ∀ a ≤ t, pos X i (k + a) = pos X i (l + a) ↔ pos X i k = pos X i l := by
    intro a ha; induction a with
    | zero => simp
    | succ a ih => exact (match_step hX hi (H a (by omega))).trans (ih (by omega))
  apply (back t le_rfl).mp
  have first : project (X n) (head X (k + t)) = some (X i) := by
    simpa only [← placed hX, Nat.cast_add] using hit
  have other := (H t ht).symm.trans first
  have extract {v : ℕ} (h : project (X n) v = some (X i)) : v = X i := by
    unfold project at h; split_ifs at h; simp_all
  rw [(head_eq_iff hX _ _).mpr (extract first), (head_eq_iff hX _ _).mpr (extract other)]

end ThrowbackBlocks

open ThrowbackBlocks throwbackSequence_limiting_frequency_ne_zero in
/-- **Minimal complete blocks of partial placements match configurations.** Let
$X = (x_0, x_1, \dots)$ be a strictly increasing sequence of positive integers, let $\tau$ be
the throwback, let $n \ge 0$, and write $P_n(X)_z$ for the entry, possibly empty, of the
partial placement sequence $P_n(X)$ at position $z \in \mathbb{Z}$. The minimal complete block
at $z$ is the word $P_n(X)_z, P_n(X)_{z+1}, \dots, P_n(X)_{z+L-1}$, empty positions included,
where $L$ is the least length for which these positions contain every $x_i$ with $i \le n$
($L = 0$ if there is no such length). Then for all natural numbers $k$ and $l$, the minimal
complete blocks at $k$ and at $l$ are equal if and only if each of $x_0, \dots, x_n$ occupies
the same positions in $\tau^k(X)$ as in $\tau^l(X)$. Moreover, for every $z \in \mathbb{Z}$ the
minimal complete block at $z$ equals the minimal complete block at some natural number $k$.
So minimal complete blocks of $P_n(X)$ correspond bijectively to the configurations of
$x_0, \dots, x_n$ in the sequences $\tau^k(X)$ with $k \ge 0$.

Source: Jesiah Darnell and Benjamin F. Dribus, *Throwback Sequences of Positive Integers*,
Journal of Integer Sequences 28 (2025), Article 25.5.1, Lemma 8 (`jis-2025-25.5.1-lem-8`). -/
public theorem partialPlacement_minimal_complete_blocks_iff_configurations
    (X : ℕ → ℕ) (hX : StrictMono X) (hX0 : 0 < X 0) (n : ℕ) :
    let len : ℤ → ℕ := fun z =>
      sInf {L | ∀ i ≤ n, ∃ t < L, partialPlacement X n (z + t) = some (X i)}
    let block : ℤ → List (Option ℕ) := fun z =>
      (List.range (len z)).map fun t => partialPlacement X n (z + t)
    (∀ k l : ℕ, block k = block l ↔
      ∀ i ≤ n, ∀ p, (((throwback id)^[k] X) p = X i ↔ ((throwback id)^[l] X) p = X i)) ∧
      ∀ z : ℤ, ∃ k : ℕ, block z = block k := by
  constructor
  · intro k l
    change blockAt X n k = blockAt X n l ↔ _
    constructor
    · intro eqn i hi p
      have e := config_of_block hX hX0 eqn i hi
      have atPos (t) : row X t p = X i ↔ pos X i t = p :=
        ⟨position_eq hX.injective _, fun hp => hp ▸ position_value ..⟩
      rw [atPos, atPos, e]
    · intro h
      apply block_congr; intro t
      have cfg : sameConfig X n k l := fun i hi =>
        (position_eq hX.injective _ ((h i hi _).mp (position_value ..))).symm
      simpa only [Nat.cast_add] using observations hX cfg t
  · intro z
    obtain ⟨p, hp, hper⟩ := partialPlacement_periodic X hX hX0 n
    let k := (z % p).toNat
    refine ⟨k, block_congr ?_⟩; intro t
    have hk : (k : ℤ) = z % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
    have per : Function.Periodic (partialPlacement X n) p := hper
    have sh := per.int_mul (z / p) (z % p + t)
    rw [hk]; convert sh using 2
    simp only [Int.cast_id]; linarith [Int.emod_add_ediv_mul z p]

end MetaMathlibExt
