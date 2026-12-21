/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# NP membership for uniform multipurpose machines with unit jobs and chains

A two-machine instance with the original arcs and enough time to run every job in series
checks the chain condition. A separate certificate lists intervals in integer ticks, with a
common positive number of ticks per time unit. Taking the product of the speed numerators
as that number makes all durations integral in ticks. Rounding both ends of each interval
down to ticks therefore preserves its duration and every required separation.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MultiPurposeJobShopThreeJobs (Operation opLength eligible MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultipurposeParallelTwoMachinesUnitChainsMakespan
  (IsChains MultipurposeParallelTwoMachinesUnitChainsMakespanInstance
    MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible
    multipurposeParallelTwoMachinesUnitChainsMakespanDec
    multipurposeParallelTwoMachinesUnitChainsMakespan_mem_NP)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)

private abbrev Input := MultipurposeUniformMachinesUnitChainsMakespanInstance
private abbrev Word := List Bool
private abbrev JobData := List (ℕ × List ℕ)
private abbrev Network := List (ℕ × ℕ)
private abbrev joinBits (x y : Word) := delimit x ++ y

/-! ### Reducing the chain condition to the two-machine language -/

private theorem serialRank {n : ℕ} {E : Network} (h : PrecWellFormed n E) :
    ∃ t : Fin n → ℕ, Function.Injective t ∧ (∀ j, t j < n) ∧
      ∀ j k, Prec E j k → t j < t k := by
  classical
  let R (a b : Fin n) := a = b ∨ Relation.TransGen (Prec E) a b
  have : IsPartialOrder (Fin n) R := {
    refl := fun _ => .inl rfl
    trans := by
      rintro a b c (rfl | ab) (rfl | bc)
      · exact .inl rfl
      · exact .inr bc
      · exact .inr ab
      · exact .inr (ab.trans bc)
    antisymm := by
      rintro a b (rfl | ab) (ba | ba)
      · rfl
      · rfl
      · exact ba.symm
      · exact (h.2 a (ab.trans ba)).elim }
  obtain ⟨s, hs, he⟩ := extend_partialOrder R
  let before (a : Fin n) := Finset.univ.filter (fun b => ¬s a b)
  have lt (a b : Fin n) (hab : s a b) (hne : a ≠ b) : (before a).card < (before b).card := by
    apply Finset.card_lt_card
    constructor
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbc =>
        (Finset.mem_filter.mp hc).2 (hs.trans _ _ _ hab hbc)⟩
    · intro sub
      have hb : a ∈ before b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hba =>
        hne (hs.antisymm _ _ hab hba)⟩
      exact (Finset.mem_filter.mp (sub hb)).2 (hs.refl a)
  refine ⟨fun a => (before a).card, ?_, ?_, ?_⟩
  · intro a b eq
    by_contra ne
    rcases hs.total a b with hab | hba
    · exact (lt a b hab ne).ne eq
    · exact (lt b a hba (Ne.symm ne)).ne eq.symm
  · intro a
    refine lt_of_lt_of_eq ?_ ((Finset.card_univ (α := Fin n)).trans (Fintype.card_fin n))
    exact Finset.card_lt_card ⟨Finset.subset_univ _, fun sub =>
      (Finset.mem_filter.mp (sub (Finset.mem_univ a))).2 (hs.refl a)⟩
  · intro a b hab
    apply lt a b (he a b (.inr (.single hab)))
    rintro rfl
    exact h.2 a (.single hab)

private def dummy (n K : ℕ) (E : Network) :
    MultipurposeParallelTwoMachinesUnitChainsMakespanInstance :=
  ((2, List.replicate n [(1, [1])], K), E)

private theorem dummy_iff (i : Input) {K : ℕ} (hk : i.1.1.2.1.length ≤ K) :
    let d := dummy i.1.1.2.1.length K i.1.2
    (MultipurposeParallelTwoMachinesUnitChainsMakespan.WellFormed d ∧
      MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible d) ↔
      PrecWellFormed i.1.1.2.1.length i.1.2 ∧ IsChains i.1 := by
  let d := dummy i.1.1.2.1.length K i.1.2
  have len : d.1.2.1.length = i.1.1.2.1.length := List.length_replicate
  have job (J : JobData) (hj : J ∈ d.1.2.1) : J = [(1, [1])] :=
    (List.mem_replicate.mp hj).2
  have wf : MPMWellFormed 2 d.1 ∧ ∀ J ∈ d.1.2.1, J.length = 1 ∧ ∀ o ∈ J, o.1 = 1 := by
    refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩ <;> intro J hj <;> rw [job J hj] <;> simp [d, dummy]
  have frame : PrecWellFormed d.1.2.1.length d.2 ∧ IsChains d ↔
      PrecWellFormed i.1.1.2.1.length i.1.2 ∧ IsChains i.1 := by
    unfold IsChains
    rw [len]
    rfl
  constructor
  · exact fun h => frame.mp h.1.2.2
  intro h
  have hd := frame.mpr h
  refine ⟨⟨wf.1, wf.2, hd⟩, ?_⟩
  change MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible d
  obtain ⟨t, inj, bound, mono⟩ := serialRank hd.1
  have op (a : Operation d.1) : opLength d.1 a = 1 ∧ 1 ∈ eligible d.1 a := by
    have only (J : JobData) (hj : J ∈ d.1.2.1) : ∀ o ∈ J, o.1 = 1 ∧ 1 ∈ o.2 := by
      rw [job J hj]
      simp
    exact only _ (List.get_mem _ a.1) _ (List.get_mem _ a.2)
  have single (j : Fin d.1.2.1.length) : (d.1.2.1.get j).length = 1 :=
    (wf.2 _ (List.get_mem _ j)).1
  refine ⟨fun _ => 1, fun a => t a.1, ⟨fun a => (op a).2, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ ne _ _ _
    rw [(op _).1, (op _).1]
    rcases lt_trichotomy (t j) (t j') with lt | eq | gt
    · exact .inl lt
    · obtain rfl := inj eq
      have : k = k' := Fin.ext (by have := single j; omega)
      exact (ne (by rw [this])).elim
    · exact .inr gt
  · intro j k k' eq
    have := single j
    omega
  · intro a b edge
    rw [(op _).1]
    exact mono _ _ edge
  · intro a
    rw [(op _).1]
    exact (bound a.1).trans_le (len.le.trans hk)

private def jobBits (x : Word) := firstFrame (afterFrame (firstFrame (firstFrame x)))

-- Mark each job frame once, ignoring its payload. Appending a high bit to the input
-- gives a binary deadline of width |x| + 1, hence at least the number of job frames.
private def probe (x : Word) : Word :=
  let unit := delimit (bitEncode ([(1, [1])] : JobData))
  joinBits (joinBits (bitEncode 2) (joinBits (marks unit (jobBits x)) (x ++ [true])))
    (afterFrame (firstFrame x))

private theorem polyProbe : IsPolyTime probe := by
  have h : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have jobs := ((polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame).comp polyFirstFrame
  exact polyPack (polyPack (polyConst _) (polyPack (jobs.comp (polyBlocks _ _ _))
    (polyAppend h (polyConst [true])))) (polyFirstFrame.comp polyAfterFrame)

private theorem join_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {x y : Word} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (joinBits x y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (l, r) => match bitDecode (α := α) l, bitDecode (α := β) r with
      | some v, some w => some (v, w)
      | _, _ => none) = some (a, b)
  simp [undelimit_delimit, hx, hy]

private theorem probe_spec {x : Word} {i : Input} (hx : bitDecode x = some i) :
    multipurposeParallelTwoMachinesUnitChainsMakespanDec (probe x) = true ↔
      PrecWellFormed i.1.1.2.1.length i.1.2 ∧ IsChains i.1 := by
  obtain ⟨ha, -⟩ := decode_pair_fields hx
  obtain ⟨hb, he⟩ := decode_pair_fields ha
  have hj : bitDecode (jobBits x) = some i.1.1.2.1 :=
    (decode_pair_fields (decode_pair_fields hb).2).1
  have hn := decoded_list_length_le hj
  have hk : i.1.1.2.1.length ≤ decodeNat (x ++ [true]) := by
    have width : (decodeNat (x ++ [true])).size = x.length + 1 := by
      rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
      simp [normalizeNat]
    have small : ∀ n : ℕ, n.size ≤ n := fun n => Nat.size_le.mpr Nat.lt_two_pow_self
    have h₁ := length_frames x
    have h₂ := length_frames (firstFrame x)
    have h₃ := length_frames (firstFrame (firstFrame x))
    have h₄ := length_frames (afterFrame (firstFrame (firstFrame x)))
    unfold jobBits at hn
    have := small (decodeNat (x ++ [true]))
    omega
  let u : JobData := [(1, [1])]
  have hj' : marks (delimit (bitEncode u)) (jobBits x) =
      bitEncode (List.replicate i.1.1.2.1.length u) := by
    change (undelimitBlocks (jobBits x)).bind (List.mapM bitDecode) = _ at hj
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hj
    rw [blocks_decode_sound hbs, marks_frames, (List.mapM_eq_some_iff_forall₂.mp hm).length_eq]
    generalize i.1.1.2.1.length = n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]; rfl
  have hd : bitDecode (probe x) =
      some (dummy i.1.1.2.1.length (decodeNat (x ++ [true])) i.1.2) := by
    unfold probe
    dsimp only
    rw [hj']
    exact join_decode (join_decode (bitDecode_bitEncode 2)
      (join_decode (bitDecode_bitEncode _) rfl)) he
  simp only [multipurposeParallelTwoMachinesUnitChainsMakespanDec, hd, decide_eq_true_eq]
  exact dummy_iff i hk

/-! ### A covering list of labelled intervals

Each row gives the zero-based job and machine indices and the start and finish ticks.
Closure under successor ensures coverage, even if an untrusted list duplicates a job.
The checks apply to every pair of rows, so we may select any row for each job.
-/

private abbrev Interval := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Sheet := List Interval

private def fits (m k : ℕ) (J : JobData) : Prop :=
  J.length = 1 ∧ ∀ o ∈ J, o.1 = 1 ∧ k + 1 ∈ o.2 ∧ ∀ v ∈ o.2, 0 < v ∧ v ≤ m

private def timed (D K : ℕ) (s z : ℕ × ℕ) : Prop :=
  z.1 * s.1 + D * s.2 ≤ z.2 * s.1 ∧ z.2 ≤ K * D

private def valid (i : Input) (D : ℕ) (r : Interval) : Prop :=
  r.1.1 < i.1.1.2.1.length ∧ r.1.2 < i.2.length ∧
    fits i.1.1.1 r.1.2 (i.1.1.2.1.getD r.1.1 []) ∧
    timed D i.1.1.2.2 (i.2.getD r.1.2 (1, 1)) r.2

private def compatible (E : Network) (r q : Interval) : Prop :=
  (r.1.1 = q.1.1 ∨ r.1.2 ≠ q.1.2 ∨ r.2.2 ≤ q.2.1 ∨ q.2.2 ≤ r.2.1) ∧
    ((r.1.1, q.1.1) ∈ E → r.2.2 ≤ q.2.1)

private def covered (n : ℕ) (L : Sheet) (j : ℕ) : Prop :=
  j = n ∨ ∃ r ∈ L, r.1.1 = j

private def checks (i : Input) (D : ℕ) (L : Sheet) : Prop :=
  0 < D ∧ 0 < i.1.1.1 ∧ i.1.1.1 = i.2.length ∧
    (∀ s ∈ i.2, 0 < s.1 ∧ 0 < s.2) ∧ covered i.1.1.2.1.length L 0 ∧
    ∀ r ∈ L, valid i D r ∧ covered i.1.1.2.1.length L (r.1.1 + 1) ∧
      ∀ q ∈ L, compatible i.1.2 r q

private theorem ticks_sound {s z : ℕ × ℕ} {D K : ℕ} (hd : 0 < D)
    (hs : 0 < s.1 ∧ 0 < s.2) (h : timed D K s z) :
    (z.1 : ℚ) / D + 1 / ((s.1 : ℚ) / s.2) ≤ (z.2 : ℚ) / D ∧ (z.2 : ℚ) / D ≤ K := by
  have hp : (0 : ℚ) < D := by exact_mod_cast hd
  have ha : (0 : ℚ) < s.1 := by exact_mod_cast hs.1
  constructor
  · rw [one_div, inv_div]
    field_simp
    have h' : (z.1 : ℚ) * s.1 + D * s.2 ≤ z.2 * (s.1 : ℚ) := by exact_mod_cast h.1
    linarith
  · exact (div_le_iff₀ hp).mpr (by exact_mod_cast h.2)

private theorem reconstruct {i : Input} {D : ℕ} {L : Sheet} (h : checks i D L)
    (hg : PrecWellFormed i.1.1.2.1.length i.1.2 ∧ IsChains i.1) :
    WellFormed i ∧ MultipurposeUniformMachinesUnitChainsMakespanFeasible i := by
  obtain ⟨hd, hm, hl, hs, start, rows⟩ := h
  have all (j : ℕ) (hj : j < i.1.1.2.1.length) : ∃ r ∈ L, r.1.1 = j := by
    induction j with
    | zero => exact start.resolve_left hj.ne
    | succ j ih =>
      obtain ⟨r, hr, rfl⟩ := ih (by omega)
      exact (rows r hr).2.1.resolve_left hj.ne
  choose R mem idx using fun j : Fin i.1.1.2.1.length => all j j.isLt
  have row (j : Fin i.1.1.2.1.length) := (rows _ (mem j)).1
  have job (j : Fin i.1.1.2.1.length) : fits i.1.1.1 (R j).1.2 (i.1.1.2.1.get j) := by
    have := (row j).2.2.1
    rw [idx j, List.getD_eq_getElem _ _ j.isLt] at this
    exact this
  have jobs (J : JobData) (hJ : J ∈ i.1.1.2.1) : ∃ k, fits i.1.1.1 k J := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hJ
    exact ⟨_, job j⟩
  refine ⟨⟨⟨hm, ⟨rfl, ?_, ?_, ?_⟩, ?_, hg.1⟩, hg.2, hl.symm, hs⟩, ?_⟩
  · intro J hJ
    exact List.ne_nil_of_length_pos (by rw [(jobs J hJ).choose_spec.1]; decide)
  · intro J hJ o ho
    exact List.ne_nil_of_mem ((jobs J hJ).choose_spec.2 o ho).2.1
  · intro J hJ o ho v hv
    exact ((jobs J hJ).choose_spec.2 o ho).2.2 v hv
  · intro J hJ
    exact ⟨(jobs J hJ).choose_spec.1, fun o ho => ((jobs J hJ).choose_spec.2 o ho).1⟩
  let a (u : Operation i.1.1) := (R u.1).1.2 + 1
  let σ (u : Operation i.1.1) := ((R u.1).2.1 : ℚ) / D
  have op (u : Operation i.1.1) := (job u.1).2 _ (List.get_mem _ u.2)
  have done (u : Operation i.1.1) :
      completion i a σ u ≤ ((R u.1).2.2 : ℚ) / D ∧ ((R u.1).2.2 : ℚ) / D ≤ i.1.1.2.2 := by
    have hk := (row u.1).2.1
    have memS : i.2.getD (R u.1).1.2 (1, 1) ∈ i.2 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem _
    have len : opLength i.1.1 u = 1 := (op u).1
    simp only [completion, len, Nat.cast_one, speed, a, Nat.add_sub_cancel]
    exact ticks_sound hd (hs _ memS) (row u.1).2.2.2
  have pair (u v : Operation i.1.1) := (rows _ (mem u.1)).2.2 _ (mem v.1)
  have before (u v : Operation i.1.1) (ht : (R u.1).2.2 ≤ (R v.1).2.1) :
      completion i a σ u ≤ σ v :=
    (done u).1.trans (div_le_div_of_nonneg_right (by exact_mod_cast ht) (Nat.cast_nonneg _))
  refine ⟨a, σ, fun u => (op u).2.1, fun u => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), ?_, ?_, fun u => (done u).1.trans (done u).2⟩
  · intro u v ne eq
    rcases (pair u v).1 with same | diff | uv | vu
    · rw [idx, idx] at same
      obtain ⟨j, k⟩ := u
      obtain ⟨j', k'⟩ := v
      obtain rfl : j = j' := Fin.ext same
      have hk := (job j).1
      have : k = k' := Fin.ext (by omega)
      exact (ne (by rw [this])).elim
    · exact (diff (Nat.succ.inj eq)).elim
    · exact .inl (before u v uv)
    · exact .inr (before v u vu)
  · intro u v edge
    apply before u v ((pair u v).2 _)
    rw [idx, idx]
    exact edge

private def scale (i : Input) := (i.2.map Prod.fst).prod

private theorem ticks_complete {D K : ℕ} {s : ℕ × ℕ} {t u : ℚ}
    (ha : 0 < s.1) (div : s.1 ∣ D) (ht : 0 ≤ t)
    (eq : u = t + 1 / ((s.1 : ℚ) / s.2)) (hu : u ≤ K) :
    timed D K s (⌊t * D⌋₊, ⌊u * D⌋₊) := by
  constructor
  · obtain ⟨p, rfl⟩ := div
    have pos : (0 : ℚ) < s.1 := by exact_mod_cast ha
    have he : u * ↑(s.1 * p) = t * ↑(s.1 * p) + ↑(p * s.2) := by
      rw [eq, one_div, inv_div, add_mul]
      push_cast
      field_simp
    dsimp only
    rw [he, Nat.floor_add_natCast (mul_nonneg ht (Nat.cast_nonneg _))]
    exact le_of_eq (by ring)
  · apply Nat.floor_le_of_le
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

private theorem produce {i : Input} (hw : WellFormed i)
    (hf : MultipurposeUniformMachinesUnitChainsMakespanFeasible i) :
    ∃ L, L.length = i.1.1.2.1.length ∧ checks i (scale i) L := by
  obtain ⟨⟨hm, hshop, units, -⟩, -, hl, speeds⟩ := hw
  obtain ⟨a, σ, allowed, pos, disj, prec, last⟩ := hf
  let J := i.1.1.2.1
  let task (j : Fin J.length) : Operation i.1.1 :=
    ⟨j, 0, by rw [(units _ (List.get_mem _ j)).1]; decide⟩
  let D := scale i
  have hd : 0 < D := by
    apply List.prod_pos
    intro m hm'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm'
    exact (speeds s hs).1
  let tick (t : ℚ) := ⌊t * D⌋₊
  have mono : Monotone tick := fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  let r (j : Fin J.length) : Interval :=
    ((j, a (task j) - 1), tick (σ (task j)), tick (completion i a σ (task j)))
  have range (j : Fin J.length) := hshop.2.2.2 _ (List.get_mem _ j) _
    (List.get_mem _ (task j).2) _ (allowed (task j))
  have machine (j : Fin J.length) : (r j).1.2 + 1 = a (task j) :=
    Nat.sub_add_cancel (range j).1
  have good (j : Fin J.length) : valid i D (r j) := by
    have hk : (r j).1.2 < i.2.length := by
      rw [hl]
      exact Nat.lt_of_succ_le ((machine j).le.trans (range j).2)
    refine ⟨j.isLt, hk, ?_, ?_⟩
    · change fits _ _ (J.getD j.val [])
      rw [List.getD_eq_getElem _ _ j.isLt]
      obtain ⟨len, one⟩ := units _ (List.get_mem _ j)
      refine ⟨len, fun o ho => ⟨one o ho, ?_, hshop.2.2.2 _ (List.get_mem _ j) o ho⟩⟩
      obtain ⟨k, eq⟩ := List.mem_iff_get.mp ho
      have eqk : k = (task j).2 := by
        apply Fin.ext
        change k.val = 0
        have : J[j.val].length = 1 := len
        omega
      rw [← eq, eqk, machine]
      exact allowed (task j)
    · have mem : i.2.getD (r j).1.2 (1, 1) ∈ i.2 := by
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_mem _
      have one : opLength i.1.1 (task j) = 1 :=
        (units _ (List.get_mem _ j)).2 _ (List.get_mem _ (task j).2)
      exact ticks_complete (speeds _ mem).1 (List.dvd_prod (List.mem_map_of_mem mem))
        (pos (task j)) (by rw [completion, one, Nat.cast_one]; rfl) (last (task j))
  have cover (k : ℕ) (hk : k ≤ J.length) : covered J.length (List.ofFn r) k := by
    rcases hk.eq_or_lt with he | lt
    · exact .inl he
    · exact .inr ⟨r ⟨k, lt⟩, List.mem_ofFn.mpr ⟨⟨k, lt⟩, rfl⟩, rfl⟩
  refine ⟨List.ofFn r, List.length_ofFn, hd, hm, hl.symm, speeds, cover 0 (Nat.zero_le _), ?_⟩
  intro u hu
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
  refine ⟨good j, cover _ j.isLt, ?_⟩
  intro v hv
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
  refine ⟨?_, fun e => mono (prec (task j) (task k) e)⟩
  by_cases eq : (r j).1.1 = (r k).1.1
  · exact .inl eq
  by_cases same : (r j).1.2 = (r k).1.2
  · have ne : task j ≠ task k := fun he => eq (congrArg (fun t : Operation i.1.1 => t.1.val) he)
    have ha : a (task j) = a (task k) := by rw [← machine, ← machine, same]
    exact .inr (.inr ((disj _ _ ne ha).imp (fun h => mono h) (fun h => mono h)))
  exact .inr (.inl same)

/-! ### Binary length of the certificate -/

private theorem mul_width (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)

private theorem width {w : Word} {a : ℕ} (h : bitDecode w = some a) : a.size ≤ w.length + 1 := by
  have ha : decodeNat w = a := Option.some.inj h
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, ha] using
    length_normalizeNat_le w

private theorem scale_width {x : Word} {i : Input} (hx : bitDecode x = some i) :
    (scale i).size ≤ x.length + 1 := by
  have aux (S : Network) : (S.map Prod.fst).prod.size ≤ (S.map (fun s => s.1.size)).sum + 1 := by
    induction S with
    | nil => decide
    | cons s S ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      exact (mul_width _ _).trans (by omega)
  have size (b : Word) (s : ℕ × ℕ) (h : bitDecode b = some s) : s.1.size ≤ b.length := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts h
    rw [List.length_append, length_delimit]
    exact (width hp).trans (by omega)
  have h := sum_le_of_decode (fun s : ℕ × ℕ => s.1.size) size (decode_pair_fields hx).2
  exact (aux i.2).trans (Nat.add_le_add_right (h.trans (length_afterFrame_le x)) 1)

private noncomputable def tickBudget : Polynomial ℕ :=
  let B := Polynomial.X + Polynomial.C 2
  Polynomial.C 2 * B + 1 + B * (Polynomial.C 24 * B + Polynomial.C 9)

private theorem short_sheet {x : Word} {i : Input} {L : Sheet} (hx : bitDecode x = some i)
    (hlen : L.length = i.1.1.2.1.length) (hc : checks i (scale i) L) :
    (bitEncode (scale i, L)).length ≤ tickBudget.eval x.length := by
  let B := x.length + 2
  have nd : (scale i).size ≤ B := (scale_width hx).trans (Nat.le_succ _)
  have nm : i.2.length ≤ B := (decoded_snd_list_length_le hx).trans (by unfold B; omega)
  have data : i.1.1.2.1.length ≤ B ∧ i.1.1.2.2.size ≤ B := by
    unfold B
    obtain ⟨_, _, rfl, h, -⟩ := decoded_pair_parts hx
    obtain ⟨_, _, rfl, h', -⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, -, h''⟩ := decoded_pair_parts h'
    obtain ⟨j, k, rfl, hj, hk⟩ := decoded_pair_parts h''
    simp only [List.length_append, length_delimit]
    exact ⟨(decoded_list_length_le hj).trans (by omega), (width hk).trans (by omega)⟩
  have small (n : ℕ) (hn : n ≤ B) : n.size ≤ B :=
    (show n.size ≤ n from Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have bound (r : Interval) (hr : r ∈ L) : (bitEncode r).length ≤ 12 * B + 4 := by
    obtain ⟨hj, hk, -, ht, hu⟩ := (hc.2.2.2.2.2 r hr).1
    have j := small _ (hj.le.trans data.1)
    have k := small _ (hk.le.trans nm)
    have pos : 0 < (i.2.getD r.1.2 (1, 1)).1 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact (hc.2.2.2.1 _ (List.getElem_mem _)).1
    have le : r.2.1 ≤ r.2.2 := Nat.le_of_mul_le_mul_right
      ((Nat.le_add_right _ _).trans ht) pos
    have f := (Nat.size_le_size hu).trans ((mul_width _ _).trans (Nat.add_le_add data.2 nd))
    have s := (Nat.size_le_size le).trans f
    change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have cost (S : Sheet) (sub : S ⊆ L) :
      (bitEncode S).length ≤ S.length * (24 * B + 9) := by
    induction S with
    | nil => exact Nat.zero_le _
    | cons r S ih =>
      have := bound r (sub List.mem_cons_self)
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      change (delimit (bitEncode r) ++ bitEncode S).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul S.length]
      omega
  have list := (cost L (fun _ h => h)).trans (Nat.mul_le_mul_right _ (hlen.le.trans data.1))
  change (delimit (bitEncode (scale i)) ++ bitEncode L).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  simp only [tickBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_X]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 nd) 1) list

/-! ### Checks on raw frames, including noncanonical binary fields -/

private def numbers (p : Word) := (decodeNat (firstFrame p), decodeNat (afterFrame p))
private def entry (p : Word) := (numbers (firstFrame p), numbers (afterFrame p))
private def plusOne (p : Word) := encodeNat (decodeNat p + 1)
private def lessEq (p q : Word) := !decide (decodeNat q < decodeNat p)
private def positive (p : Word) := decide (decodeNat [] < decodeNat p)
private def machineBits (x : Word) := firstFrame (firstFrame (firstFrame x))
private def deadline (x : Word) := afterFrame (afterFrame (firstFrame (firstFrame x)))

private def containsNumber (v u : Word) := decide (decodeNat u = decodeNat v)
private def inRange (m u : Word) := positive u && lessEq u m
private def opCheck (c o : Word) :=
  decide (decodeNat (firstFrame o) = decodeNat [true]) &&
    anyF containsNumber (afterFrame c) (afterFrame o) && allF inRange (firstFrame c) (afterFrame o)

private def jobCheck (m k J : Word) :=
  frameCountEq [true] J && allF opCheck (joinBits m (plusOne k)) J

private def timesCheck (d k s z : Word) :=
  let mul (x y : Word) := encodeNat (decodeNat x * decodeNat y)
  let x := mul (firstFrame z) (firstFrame s)
  let y := mul d (afterFrame s)
  lessEq (encodeNat (decodeNat x + decodeNat y)) (mul (afterFrame z) (firstFrame s)) &&
    lessEq (afterFrame z) (mul k d)

private def localCheck (x d r : Word) :=
  let j := firstFrame (firstFrame r)
  let k := afterFrame (firstFrame r)
  frameLt j (jobBits x) && frameLt k (afterFrame x) &&
    jobCheck (machineBits x) k (frameAt j (jobBits x)) &&
    timesCheck d (deadline x) (frameAt k (afterFrame x)) (afterFrame r)

private def edgeMatch (c e : Word) :=
  decide ((numbers e).1 = (numbers c).1) && decide ((numbers e).2 = (numbers c).2)

private def pairCheck (c q : Word) :=
  let r := afterFrame c
  let E := firstFrame c
  let ids := joinBits (firstFrame (firstFrame r)) (firstFrame (firstFrame q))
  let before := lessEq (afterFrame (afterFrame r)) (firstFrame (afterFrame q))
  (decide ((entry r).1.1 = (entry q).1.1) || !decide ((entry r).1.2 = (entry q).1.2) ||
    before || lessEq (afterFrame (afterFrame q)) (firstFrame (afterFrame r))) &&
    (!anyF edgeMatch ids E || before)

private def hasIndex (j r : Word) := decide ((entry r).1.1 = decodeNat j)
private def coverCheck (J L j : Word) := frameCountEq j J || anyF hasIndex j L
private def speedCheck (_ s : Word) := positive (firstFrame s) && positive (afterFrame s)

private def intervalCheck (c r : Word) :=
  let x := firstFrame c
  let w := afterFrame c
  localCheck x (firstFrame w) r &&
    coverCheck (jobBits x) (afterFrame w) (plusOne (firstFrame (firstFrame r))) &&
    allF pairCheck (joinBits (afterFrame (firstFrame x)) r) (afterFrame w)

private def scheduleCheck (x w : Word) :=
  positive (firstFrame w) && positive (machineBits x) &&
    frameCountEq (machineBits x) (afterFrame x) && allF speedCheck [] (afterFrame x) &&
    coverCheck (jobBits x) (afterFrame w) [] && allF intervalCheck (joinBits x w) (afterFrame w)

private theorem all_rows {α : Type} [BitstringEncoding α] {x c : Word} {L : List α}
    {f : Word → Word → Bool} (h : bitDecode x = some L) (P : α → Prop)
    (spec : ∀ b a, bitDecode b = some a → (f c b = true ↔ P a)) :
    allF f c x = true ↔ ∀ a ∈ L, P a := by
  classical
  have eq := allF_decode (P := f) (c := c) (Q := fun a => decide (P a)) h
    (fun b a hb => Bool.eq_iff_iff.mpr ((spec b a hb).trans (by rw [decide_eq_true_eq])))
  simp only [eq, List.all_eq_true, decide_eq_true_eq]

private theorem any_row {α : Type} [BitstringEncoding α] {x c : Word} {L : List α}
    {f : Word → Word → Bool} (h : bitDecode x = some L) (P : α → Prop)
    (spec : ∀ b a, bitDecode b = some a → (f c b = true ↔ P a)) :
    anyF f c x = true ↔ ∃ a ∈ L, P a := by
  classical
  have eq := anyF_decode (P := f) (c := c) (Q := fun a => decide (P a)) h
    (fun b a hb => Bool.eq_iff_iff.mpr ((spec b a hb).trans (by rw [decide_eq_true_eq])))
  simp only [eq, List.any_eq_true, decide_eq_true_eq]

private theorem number_spec {p : Word} {n : ℕ} (h : bitDecode p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem numbers_spec {p : Word} {e : ℕ × ℕ} (h : bitDecode p = some e) : numbers p = e := by
  obtain ⟨l, r⟩ := decode_pair_fields h
  simp only [numbers, number_spec l, number_spec r]

private theorem entry_spec {p : Word} {r : Interval} (h : bitDecode p = some r) : entry p = r := by
  obtain ⟨l, b⟩ := decode_pair_fields h
  simp only [entry, numbers_spec l, numbers_spec b]

private theorem pos_spec (p : Word) : positive p = true ↔ 0 < decodeNat p := by
  rw [positive, decide_eq_true_eq]
  rfl

private theorem le_spec (p q : Word) : lessEq p q = true ↔ decodeNat p ≤ decodeNat q := by
  simp [lessEq]

private theorem job_spec {b : Word} {J : JobData} (h : bitDecode b = some J) (m k : Word) :
    jobCheck m k b = true ↔ fits (decodeNat m) (decodeNat k) J := by
  have one : decodeNat [true] = 1 := rfl
  simp only [jobCheck, Bool.and_eq_true, frameCountEq_decode h, decide_eq_true_eq, one, fits]
  refine and_congr Iff.rfl (all_rows h _ ?_)
  intro p o hp
  obtain ⟨len, elig⟩ := decode_pair_fields hp
  simp only [opCheck, joinBits, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    and_assoc, decide_eq_true_eq, number_spec len, one]
  refine and_congr Iff.rfl (and_congr ?_ (all_rows elig _ ?_))
  · rw [any_row elig (fun u => u = decodeNat k + 1) (fun q v hq => by
      simp only [containsNumber, decide_eq_true_eq, number_spec hq, plusOne, decode_encodeNat])]
    simp
  · intro q v hq
    simp only [inRange, Bool.and_eq_true, pos_spec, le_spec, number_spec hq]

private theorem local_spec {x p : Word} {i : Input} {r : Interval}
    (hx : bitDecode x = some i) (hp : bitDecode p = some r) (d : Word) :
    localCheck x d p = true ↔ valid i (decodeNat d) r := by
  obtain ⟨base, speeds⟩ := decode_pair_fields hx
  obtain ⟨m, data⟩ := decode_pair_fields (decode_pair_fields base).1
  obtain ⟨jobs, bound⟩ := decode_pair_fields data
  obtain ⟨ids, times⟩ := decode_pair_fields hp
  obtain ⟨j, k⟩ := decode_pair_fields ids
  simp only [localCheck, valid, Bool.and_eq_true, jobBits, frameLt_decode jobs,
    frameLt_decode speeds, decide_eq_true_eq, number_spec j, number_spec k, and_assoc]
  refine and_congr_right fun hj => and_congr_right fun hk => ?_
  have J := frameAt_decode jobs (j := firstFrame (firstFrame p)) (by rwa [number_spec j])
  have S := frameAt_decode speeds (j := afterFrame (firstFrame p)) (by rwa [number_spec k])
  obtain ⟨a, b⟩ := decode_pair_fields S
  obtain ⟨t, u⟩ := decode_pair_fields times
  simp only [job_spec J, machineBits, number_spec m, number_spec k, number_spec j,
    List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk, timesCheck, timed, Bool.and_eq_true,
    le_spec, decode_encodeNat, deadline, number_spec bound, number_spec a, number_spec b,
    number_spec t, number_spec u, List.get_eq_getElem]

private theorem pair_spec {b p u : Word} {E : Network} {r q : Interval}
    (hb : bitDecode b = some E) (hp : bitDecode p = some r) (hu : bitDecode u = some q) :
    pairCheck (joinBits b p) u = true ↔ compatible E r q := by
  have edge (c : Word) : anyF edgeMatch c b = true ↔ numbers c ∈ E := by
    rw [any_row hb (fun e => e = numbers c) (fun v e hv => by
      simp only [edgeMatch, Bool.and_eq_true, decide_eq_true_eq, numbers_spec hv, Prod.ext_iff])]
    simp
  have left := entry_spec hp
  have right := entry_spec hu
  subst r q
  simp only [pairCheck, joinBits, afterFrame_delimit, firstFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, edge, decide_eq_true_eq,
    le_spec, compatible, entry, numbers, ne_eq, or_assoc, imp_iff_not_or]

private theorem cover_spec {b l : Word} {J : List JobData} {L : Sheet}
    (hb : bitDecode b = some J) (hl : bitDecode l = some L) (j : Word) :
    coverCheck b l j = true ↔ covered J.length L (decodeNat j) := by
  rw [coverCheck, Bool.or_eq_true, frameCountEq_decode hb, decide_eq_true_eq, eq_comm]
  exact or_congr Iff.rfl (any_row hl _ (fun p r hp => by
    simp only [hasIndex, decide_eq_true_eq, entry_spec hp]))

private theorem schedule_spec {x w : Word} {i : Input} {D : ℕ} {L : Sheet}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (D, L)) :
    scheduleCheck x w = true ↔ checks i D L := by
  obtain ⟨main, speeds⟩ := decode_pair_fields hx
  obtain ⟨shop, edges⟩ := decode_pair_fields main
  obtain ⟨m, data⟩ := decode_pair_fields shop
  have jobs : bitDecode (jobBits x) = some i.1.1.2.1 := (decode_pair_fields data).1
  obtain ⟨d, rows⟩ := decode_pair_fields hw
  have machines : decodeNat (machineBits x) = i.1.1.1 := number_spec m
  have tests : allF speedCheck [] (afterFrame x) = true ↔ ∀ s ∈ i.2, 0 < s.1 ∧ 0 < s.2 := by
    refine all_rows speeds _ ?_
    intro p s hp
    obtain ⟨a, b⟩ := decode_pair_fields hp
    simp only [speedCheck, Bool.and_eq_true, pos_spec, number_spec a, number_spec b]
  have size : frameCountEq (machineBits x) (afterFrame x) = true ↔ i.1.1.1 = i.2.length := by
    rw [frameCountEq_decode speeds, decide_eq_true_eq, machines, eq_comm]
  simp only [scheduleCheck, Bool.and_eq_true, pos_spec, number_spec d, machines, size, tests,
    cover_spec jobs rows, show decodeNat [] = 0 from rfl, and_assoc, checks]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (all_rows rows _ ?_)))))
  intro p r hp
  have j := (decode_pair_fields (decode_pair_fields hp).1).1
  simp only [intervalCheck, joinBits, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    local_spec hx hp, number_spec d, cover_spec jobs rows, plusOne, decode_encodeNat,
    number_spec j, and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl (all_rows rows _ (fun _ _ h => pair_spec edges hp h)))

/-! ### Polynomial time -/

private theorem polyLE {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => lessEq (a s) (b s) := polyNotB (polyNatLt hb ha)

private theorem polySucc {a : Word → Word} (ha : IsPolyTime a) :
    IsPolyTime fun s => plusOne (a s) := polyEncodeAdd ha (polyConst [true])

private theorem polyJobCheck {m k J : Word → Word} (hm : IsPolyTime m) (hk : IsPolyTime k)
    (hJ : IsPolyTime J) : IsPolyTime fun s => jobCheck (m s) (k s) (J s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have range : IsPolyTime fun s => inRange (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (polyConst []) A) (polyLE A F)
  have op : IsPolyTime fun s => opCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (A.comp F) (polyConst [true]))
      (polyAnyF (P := containsNumber) (polyNatEq A F) (F.comp A) (A.comp A)))
      (polyAllF range (F.comp F) (A.comp A))
  exact combine Bool.and (polyFrameCountEq (polyConst [true]) hJ)
    (polyAllF op (polyPack hm (polySucc hk)) hJ)

private theorem polyLocal {x d r : Word → Word} (hx : IsPolyTime x) (hd : IsPolyTime d)
    (hr : IsPolyTime r) : IsPolyTime fun s => localCheck (x s) (d s) (r s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have shop := (hx.comp F).comp F
  have jobs := (shop.comp A).comp F
  have j := (hr.comp F).comp F
  have k := (hr.comp F).comp A
  have speed := polyFrameAt k (hx.comp A)
  have t := (hr.comp A).comp F
  have u := (hr.comp A).comp A
  have cost := polyEncodeAdd (polyEncodeMul t (speed.comp F)) (polyEncodeMul hd (speed.comp A))
  have timing := combine Bool.and (polyLE cost (polyEncodeMul u (speed.comp F)))
    (polyLE u (polyEncodeMul ((shop.comp A).comp A) hd))
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt j jobs)
    (polyFrameLt k (hx.comp A))) (polyJobCheck (shop.comp F) k (polyFrameAt j jobs))) timing

private theorem polyPairCheck : IsPolyTime fun s => pairCheck (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have r := F.comp A
  have j := (r.comp F).comp F
  have k := (A.comp F).comp F
  have uv := polyLE ((r.comp A).comp A) ((A.comp A).comp F)
  have vu := polyLE ((A.comp A).comp A) ((r.comp A).comp F)
  have different := polyNotB (polyNatEq ((r.comp F).comp A) ((A.comp F).comp A))
  have arc : IsPolyTime fun s => edgeMatch (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A))
  have absent := polyNotB (polyAnyF arc (polyPack j k) (F.comp F))
  exact combine Bool.and (combine Bool.or (combine Bool.or (combine Bool.or
    (polyNatEq j k) different) uv) vu) (combine Bool.or absent uv)

private theorem polyCover {J L j : Word → Word} (hJ : IsPolyTime J) (hL : IsPolyTime L)
    (hj : IsPolyTime j) : IsPolyTime fun s => coverCheck (J s) (L s) (j s) :=
  combine Bool.or (polyFrameCountEq hj hJ) (polyAnyF (P := hasIndex)
    (polyNatEq ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame) polyFirstFrame) hj hL)

private theorem polyInterval : IsPolyTime fun s => intervalCheck (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have x := F.comp F
  have w := F.comp A
  have jobs := (((x.comp F).comp F).comp A).comp F
  have next := polySucc ((A.comp F).comp F)
  exact combine Bool.and (combine Bool.and (polyLocal x (w.comp F) A)
    (polyCover jobs (w.comp A) next))
    (polyAllF polyPairCheck (polyPack ((x.comp F).comp A) A) (w.comp A))

private theorem polySchedule {x w : Word → Word} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => scheduleCheck (x s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have shop := (hx.comp F).comp F
  have z := polyConst []
  have speeds : IsPolyTime fun s => speedCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt z (A.comp F)) (polyNatLt z (A.comp A))
  have positive := combine Bool.and (polyNatLt z (hw.comp F)) (polyNatLt z (shop.comp F))
  have dims := combine Bool.and positive (polyFrameCountEq (shop.comp F) (hx.comp A))
  have data := combine Bool.and dims (polyAllF speeds z (hx.comp A))
  exact combine Bool.and (combine Bool.and data (polyCover ((shop.comp A).comp F) (hw.comp A) z))
    (polyAllF polyInterval (polyPack hx hw) (hw.comp A))

/-! ### Combining the certificates

The first frame holds a witness for the polynomial preimage of the two-machine
language. Its own length bound is checked inside the combined verifier: NP soundness
for this subproblem need only hold up to that bound. The rest encodes the tick schedule.
-/

private abbrev Checker := Word × Word → Bool

private noncomputable def verifyBoth (p : Polynomial ℕ) (V : Checker) (q : Word × Word) :=
  let y := firstFrame q.2
  let w := afterFrame q.2
  decide (y.length ≤ p.eval q.1.length) && V (q.1, y) &&
    (bitDecode (α := Input) q.1).isSome && (bitDecode (α := ℕ × Sheet) w).isSome &&
    scheduleCheck q.1 w

private theorem polyBoth (p : Polynomial ℕ) {V : Checker} (hV : IsPolyTime V) :
    IsPolyTime (verifyBoth p V) := by
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have cert := polyAfterFrame.comp un
  have y := cert.comp polyFirstFrame
  have w := cert.comp polyAfterFrame
  have limit := (polyPair (x.comp (polySize p)) y).comp polyLengthLe
  have sub := combine Bool.and limit ((polyPair x y).comp hV)
  have n := polyDecodable_nat
  have pair := polyDecodable_prod n n
  have network := polyDecodable_list pair
  have jobs := polyDecodable_list (polyDecodable_list (polyDecodable_prod n (polyDecodable_list n)))
  have input : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_prod n (polyDecodable_prod jobs n)) network) network
  have sheet : PolyDecodable (ℕ × Sheet) :=
    polyDecodable_prod n (polyDecodable_list (polyDecodable_prod pair pair))
  have dec := combine Bool.and (combine Bool.and sub (input _ x)) (sheet _ w)
  refine polyFromRaw (combine Bool.and dec (polySchedule x w)) ?_
  rintro ⟨b, c⟩
  have pairBits : bitEncode (b, c) = delimit (bitEncode b) ++ bitEncode c := rfl
  simp only [verifyBoth, Function.comp_apply, pairBits, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, List.length_replicate]

/-- **`QMPM|chains;p_i=1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeUniformMachinesUnitChainsMakespan_mem_NP :
    multipurposeUniformMachinesUnitChainsMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hV, spec⟩ := comp_mem_NP
    multipurposeParallelTwoMachinesUnitChainsMakespan_mem_NP polyProbe
  refine ⟨Polynomial.C 2 * p + 1 + tickBudget, verifyBoth p V, polyBoth p hV, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [multipurposeUniformMachinesUnitChainsMakespanDec, hx, verifyBoth]
  | some i =>
    simp only [multipurposeUniformMachinesUnitChainsMakespanDec, hx, decide_eq_true_eq]
    have graph := (probe_spec hx).symm.trans (spec x)
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨y, hy, hv⟩ := graph.mp ⟨hw.1.2.2.2, hw.2.1⟩
      obtain ⟨L, len, hc⟩ := produce hw hf
      refine ⟨joinBits y (bitEncode (scale i, L)), ?_, ?_⟩
      · simp only [joinBits, List.length_append, length_delimit, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hy) 1)
          (short_sheet hx len hc)
      · simp only [verifyBoth, joinBits, firstFrame_delimit, afterFrame_delimit, hx,
          bitDecode_bitEncode, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hy, hv⟩, trivial⟩, trivial⟩, (schedule_spec hx (bitDecode_bitEncode _)).mpr hc⟩
    · rintro ⟨c, -, h⟩
      simp only [verifyBoth, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨hy, hv⟩, -⟩, ⟨⟨D, L⟩, hd⟩⟩, hc⟩ := h
      exact reconstruct ((schedule_spec hx hd).mp hc) (graph.mpr ⟨firstFrame c, hy, hv⟩)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan
