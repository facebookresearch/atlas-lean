/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup

/-!
# Two-processor MPT open shop with total completion time belongs to NP

A certificate gives start and finish times, a completion bound per job and the prefix sums of
those bounds. The verifier compares pairs of operations, treating empty intervals separately.
Before encoding a witness, `compact` deletes idle slots so starts never exceed total work.
As in `ResourceConstrainedSchedulingMemNP`, a two-element SUBSET-SUM test checks addition.
It never loops up to a time: even the prefix sums need only as many bits as the input bound.

To address the rows and columns by number, the certificate also lists indices. `everyIndex`
checks coverage by requiring zero and a successor for every index below the relevant length.
The other certificate fields are just lookup tables: even on malformed tables `frameAt` gives
a definite value, so soundness needs no shape assumptions on them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Input := MultipurposeFlowShopThreeJobsInstance
private abbrev pack (a b : Bits) := delimit a ++ b
private abbrev fst := firstFrame
private abbrev snd := afterFrame

/-! ### Polynomial-time loops over positions of a decoded list -/

-- Specialise the SUBSET-SUM verifier to a full mask on two normalised summands.
private theorem polyPlus {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have ht := polyPack (hc.comp norm) (polyPack (ha.comp norm) ((hb.comp norm).comp polyDelimit))
  have h := (polyPair ht (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext s
  have he : pack (normalizeNat (c s)) (pack (normalizeNat (a s)) (delimit (normalizeNat (b s)))) =
      Cslib.Complexity.Karp.encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simp [pack, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  simp only [pack] at he
  simp only [Function.comp_apply, he]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private def contains (xs j : Bits) :=
  anyF (fun i k => decide (decodeNat i = decodeNat k)) j xs

private theorem contains_iff {xs : Bits} {l : List ℕ} (h : bitDecode xs = some l) (j : Bits) :
    contains xs j = true ↔ decodeNat j ∈ l := by
  unfold contains
  rw [anyF_decode (Q := fun n => decide (decodeNat j = n)) h (by
    intro b n hb
    rw [show decodeNat b = n from Option.some.inj hb])]
  simp

private theorem polyContains {xs j : Bits → Bits} (hx : IsPolyTime xs) (hj : IsPolyTime j) :
    IsPolyTime fun s => contains (xs s) (j s) :=
  polyAnyF (P := fun i k => decide (decodeNat i = decodeNat k))
    (polyNatEq polyFirstFrame polyAfterFrame) hj hx

private def nextOk (P : Bits → Bits → Bits → Bool) (c k : Bits) :=
  decide (decodeNat (snd c) + decodeNat [true] = decodeNat k) &&
    P (fst c) (normalizeNat (snd c)) (normalizeNat k)

private def visit (P : Bits → Bits → Bits → Bool) (c j : Bits) :=
  !frameLt j (snd (snd c)) || anyF (nextOk P) (pack (fst c) j) (fst (snd c))

/-- Visit each position and its successor, passing the context `c` unchanged. -/
private def everyIndex (P : Bits → Bits → Bits → Bool) (c ids xs : Bits) :=
  contains ids [] && allF (visit P) (pack c (pack ids xs)) ids

private def Covers (I : List ℕ) (n : ℕ) := ∀ j ≤ n, j ∈ I

private theorem everyIndex_iff {α : Type} [BitstringEncoding α] {ids xs : Bits} {I : List ℕ}
    {l : List α} (hi : bitDecode ids = some I) (hx : bitDecode xs = some l)
    (P : Bits → Bits → Bits → Bool) (c : Bits) :
    everyIndex P c ids xs = true ↔ Covers I l.length ∧
      ∀ j : Fin l.length, P c (encodeNat j) (encodeNat (j.val + 1)) = true := by
  let Q (j : ℕ) := !decide (j < l.length) || I.any fun k =>
    decide (j + 1 = k) && P c (encodeNat j) (encodeNat k)
  have hv (b : Bits) (j : ℕ) (hb : bitDecode b = some j) :
      visit P (pack c (pack ids xs)) b = Q j := by
    have eb : decodeNat b = j := Option.some.inj hb
    simp only [visit, pack, fst, snd, firstFrame_delimit, afterFrame_delimit, frameLt_decode hx, eb]
    unfold Q
    congr 1
    refine anyF_decode hi fun d k hd => ?_
    have ed : decodeNat d = k := Option.some.inj hd
    simp only [nextOk, fst, snd, afterFrame_delimit, firstFrame_delimit,
      normalizeNat_eq_encode_decode, eb, ed, show decodeNat [true] = 1 by rfl]
  rw [everyIndex, Bool.and_eq_true, contains_iff hi, allF_decode hi hv, List.all_eq_true]
  have hQ (j : ℕ) : Q j = true ↔ (j < l.length →
      j + 1 ∈ I ∧ P c (encodeNat j) (encodeNat (j + 1)) = true) := by
    by_cases hj : j < l.length <;> simp [Q, hj]
  simp only [hQ, show decodeNat [] = 0 by rfl]
  constructor
  · rintro ⟨h0, h⟩
    have hc : Covers I l.length := by
      intro j hj
      induction j with
      | zero => exact h0
      | succ j ih => exact (h j (ih (by omega)) hj).1
    exact ⟨hc, fun j => (h j (hc j j.isLt.le) j.isLt).2⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc 0 (Nat.zero_le _), fun j _ hj => ⟨hc _ hj, h ⟨j, hj⟩⟩⟩

private theorem polyEveryIndex {P : Bits → Bits → Bits → Bool}
    (hp : ∀ {c j k : Bits → Bits}, IsPolyTime c → IsPolyTime j → IsPolyTime k →
      IsPolyTime fun s => P (c s) (j s) (k s))
    {c ids xs : Bits → Bits} (hc : IsPolyTime c) (hi : IsPolyTime ids) (hx : IsPolyTime xs) :
    IsPolyTime fun s => everyIndex P (c s) (ids s) (xs s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have n := NormalizeMachine.isPolyTime_normalizeNat
  have hn : IsPolyTime fun s => nextOk P (fst s) (snd s) :=
    combine Bool.and (polyPlus (f.comp g) (polyConst [true]) g)
      (hp (f.comp f) ((f.comp g).comp n) (g.comp n))
  have hv : IsPolyTime fun s => visit P (fst s) (snd s) :=
    combine Bool.or (polyNotB (polyFrameLt g ((f.comp g).comp g)))
      (polyAnyF (P := nextOk P) hn (polyPack (f.comp f) g) ((f.comp g).comp f))
  exact combine Bool.and (polyContains hi (polyConst []))
    (polyAllF (P := visit P) hv (polyPack hc (polyPack hi hx)) hi)

/-! ### Reading the shop -/

private abbrev stages (x : Bits) := fst (snd x)
private abbrev jobs (x : Bits) := fst (snd (snd x))
private abbrev budget (x : Bits) := snd (snd (snd x))

private def included (a b : Bits) := allF contains b a
private def share (a b : Bits) := anyF contains b a

private theorem included_iff {a b : Bits} {A B : List ℕ} (ha : bitDecode a = some A)
    (hb : bitDecode b = some B) : included a b = true ↔ A.toFinset ⊆ B.toFinset := by
  unfold included
  rw [allF_decode (Q := fun n => decide (n ∈ B)) ha (by
    intro p n h
    rw [Bool.eq_iff_iff, contains_iff hb, decide_eq_true_eq,
      show decodeNat p = n from Option.some.inj h])]
  simp [Finset.subset_iff]

private theorem share_iff {a b : Bits} {A B : List ℕ} (ha : bitDecode a = some A)
    (hb : bitDecode b = some B) : share a b = true ↔ ∃ k, k ∈ A ∧ k ∈ B := by
  unfold share
  rw [anyF_decode (Q := fun n => decide (n ∈ B)) ha (by
    intro p n h
    rw [Bool.eq_iff_iff, contains_iff hb, decide_eq_true_eq,
      show decodeNat p = n from Option.some.inj h])]
  simp

private theorem getFrame {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) (j : Fin l.length) :
    bitDecode (frameAt (encodeNat j) x) = some (l.get j) := by
  simpa only [decode_encodeNat, List.get_eq_getElem] using
    frameAt_decode h (j := encodeNat j) (by simp)

private def different (c t _ : Bits) :=
  let a := frameAt (fst c) (snd c)
  let b := frameAt t (snd c)
  decide (decodeNat (fst c) = decodeNat t) || !(included a b && included b a)

private def stageOk (c s _ : Bits) :=
  allF (fun _ k => decide (decodeNat k < decodeNat (encodeNat 2))) [] (frameAt s (snd c)) &&
    everyIndex different (pack s (snd c)) (fst c) (snd c)

private def widths (a b : Bits) := all2 (fun _ _ _ => true) [] a b

private theorem widths_iff {a b : Bits} {A : List ℕ} {B : List (List ℕ)}
    (ha : bitDecode a = some A) (hb : bitDecode b = some B) :
    widths a b = true ↔ A.length = B.length := by
  unfold widths
  rw [all2_decode (Q := fun _ _ => true) ha hb (by intros; rfl)]
  simp

private def shape (x ids : Bits) :=
  decide (decodeNat (fst x) = decodeNat (encodeNat 2)) && frameLt [] (stages x) &&
    frameLt [] (jobs x) && everyIndex stageOk (pack ids (stages x)) ids (stages x) &&
    everyIndex (fun a j _ => widths (frameAt j (jobs a)) (stages a)) x ids (jobs x)

private theorem nodup_sets (μ : List (List ℕ)) : (μ.map List.toFinset).Nodup ↔
    ∀ s t : Fin μ.length, s = t ∨ ¬ ((μ.get s).toFinset ⊆ (μ.get t).toFinset ∧
      (μ.get t).toFinset ⊆ (μ.get s).toFinset) := by
  rw [List.nodup_iff_injective_getElem]
  simp only [List.getElem_map]
  have len : (μ.map List.toFinset).length = μ.length := List.length_map _
  constructor
  · intro h s t
    apply or_iff_not_imp_left.mpr
    intro hne hsub
    have eq := h (a₁ := s.cast len.symm) (a₂ := t.cast len.symm)
      (Finset.Subset.antisymm hsub.1 hsub.2)
    exact hne (Fin.cast_injective _ eq)
  · intro h i j he
    rcases h (i.cast len) (j.cast len) with e | ne
    · exact Fin.cast_injective _ e
    · exact (ne ⟨he.le, he.ge⟩).elim

private theorem shape_iff {x ids : Bits} {i : Input} {I : List ℕ} (hx : bitDecode x = some i)
    (hi : bitDecode ids = some I) : shape x ids = true ↔
      WellFormed i ∧ Covers I i.2.1.length ∧ Covers I i.2.2.1.length := by
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hr'⟩ := decode_pair_fields hr
  have hj := (decode_pair_fields hr').1
  have hstage (s : Stage i) : stageOk (pack ids (stages x)) (encodeNat s)
      (encodeNat (s.val + 1)) = true ↔
      (∀ k ∈ i.2.1.get s, k < 2) ∧ Covers I i.2.1.length ∧
        ∀ t : Stage i, s = t ∨ ¬ ((i.2.1.get s).toFinset ⊆ (i.2.1.get t).toFinset ∧
          (i.2.1.get t).toFinset ⊆ (i.2.1.get s).toFinset) := by
    simp only [stageOk, fst, snd, pack, firstFrame_delimit, afterFrame_delimit, stages,
      Bool.and_eq_true, everyIndex_iff hi hs]
    rw [allF_decode (Q := fun n => decide (n < 2)) (getFrame hs s) (by
      intro b n hb
      rw [show decodeNat b = n from Option.some.inj hb, decode_encodeNat])]
    simp only [List.all_eq_true, decide_eq_true_eq, and_congr_right_iff]
    intro _ _
    refine forall_congr' fun t => ?_
    simp only [different, fst, snd, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      Bool.and_eq_true, included_iff (getFrame hs s) (getFrame hs t),
      included_iff (getFrame hs t) (getFrame hs s), Fin.ext_iff]
  have hw (j : Job i) := widths_iff (getFrame hj j) hs
  have hmem {α : Type} (l : List α) (P : α → Prop) :
      (∀ a ∈ l, P a) ↔ ∀ j : Fin l.length, P (l.get j) := by
    constructor
    · exact fun h j => h _ (List.get_mem _ _)
    · intro h a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact h j
  have hne : i.2.1 ≠ [] ↔ 0 < i.2.1.length := List.length_pos_iff.symm
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, show decodeNat (fst x) = i.1 from
    Option.some.inj hm, decode_encodeNat, stages, jobs, fst, snd, frameLt_decode hs,
    frameLt_decode hj, show decodeNat [] = 0 by rfl, everyIndex_iff hi hs, everyIndex_iff hi hj,
    hstage, hw, WellFormed, StagesWellFormed, hne, nodup_sets,
    hmem i.2.1 (fun a => ∀ k ∈ a, k < i.1), hmem i.2.2.1 (fun a => a.length = i.2.1.length)]
  by_cases he : i.1 = 2
  · simp only [he, true_and, forall_and]
    tauto
  · simp [he]

private theorem polyShape {x ids : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime ids) :
    IsPolyTime fun s => shape (x s) (ids s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have two := polyConst (encodeNat 2)
  have nil := polyConst []
  have hs := (hx.comp g).comp f
  have hj := ((hx.comp g).comp g).comp f
  have hinc {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => included (a s) (b s) :=
    polyAllF (P := contains) (polyContains f g) hb ha
  have hd {c t u : Bits → Bits} (hc : IsPolyTime c) (ht : IsPolyTime t) (_ : IsPolyTime u) :
      IsPolyTime fun s => different (c s) (t s) (u s) := by
    have a := polyFrameAt (hc.comp f) (hc.comp g)
    have b := polyFrameAt ht (hc.comp g)
    exact combine Bool.or (polyNatEq (hc.comp f) ht)
      (polyNotB (combine Bool.and (hinc a b) (hinc b a)))
  have ht {c j k : Bits → Bits} (hc : IsPolyTime c) (hj : IsPolyTime j) (_ : IsPolyTime k) :
      IsPolyTime fun s => stageOk (c s) (j s) (k s) :=
    combine Bool.and (polyAllF (P := fun _ b => decide (decodeNat b < decodeNat (encodeNat 2)))
      (polyNatLt g two) nil (polyFrameAt hj (hc.comp g)))
      (polyEveryIndex (P := different) hd (polyPack hj (hc.comp g)) (hc.comp f) (hc.comp g))
  refine combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatEq (hx.comp f) two) (polyFrameLt nil hs)) (polyFrameLt nil hj))
    (polyEveryIndex (P := stageOk) ht (polyPack hi hs) hi hs))
    (polyEveryIndex (P := fun a j _ => widths (frameAt j (jobs a)) (stages a)) ?_ hx hi hj)
  intro a j k ha hidx _
  exact polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) nil
    (polyFrameAt hidx (((ha.comp g).comp g).comp f)) ((ha.comp g).comp f)

/-! ### The schedule and its cost -/

-- `z` packs the input followed by the certificate `(indices, prefix sums, bounds, table)`.
private abbrev indices (z : Bits) := fst (snd z)
private abbrev sums (z : Bits) := fst (snd (snd z))
private abbrev limits (z : Bits) := fst (snd (snd (snd z)))
private abbrev table (z : Bits) := snd (snd (snd (snd z)))
private abbrev cell (z j s : Bits) := frameAt s (frameAt j (table z))

private def eachOp (P : Bits → Bits → Bits → Bits → Bool) (z d : Bits) :=
  everyIndex (fun c j _ =>
    everyIndex (fun a s _ => P (fst (snd a)) (snd (snd a)) (fst a) s)
      (pack j c) (indices (fst c)) (stages (fst (fst c))))
    (pack z d) (indices z) (jobs (fst z))

private theorem eachOp_iff {x w : Bits} {i : Input} {I : List ℕ} (hx : bitDecode x = some i)
    (hi : bitDecode (fst w) = some I) (hs : Covers I i.2.1.length) (hj : Covers I i.2.2.1.length)
    (P : Bits → Bits → Bits → Bits → Bool) (d : Bits) :
    eachOp P (pack x w) d = true ↔ ∀ (j : Job i) (s : Stage i),
      P (pack x w) d (encodeNat j) (encodeNat s) = true := by
  have hr := (decode_pair_fields hx).2
  have hμ := (decode_pair_fields hr).1
  have hrows := (decode_pair_fields (decode_pair_fields hr).2).1
  simp only [eachOp, pack, indices, stages, jobs, fst, snd, firstFrame_delimit, afterFrame_delimit,
    everyIndex_iff hi hrows, everyIndex_iff hi hμ, hs, hj, true_and]

private def costOk (z j k : Bits) :=
  decide (decodeNat (frameAt j (sums z)) + decodeNat (frameAt j (limits z)) =
    decodeNat (frameAt k (sums z))) &&
    !decide (decodeNat (budget (fst z)) < decodeNat (frameAt k (sums z)))

private def timing (z _ j s : Bits) :=
  decide (decodeNat (fst (cell z j s)) + decodeNat (frameAt s (frameAt j (jobs (fst z)))) =
    decodeNat (snd (cell z j s))) &&
    !decide (decodeNat (frameAt j (limits z)) < decodeNat (snd (cell z j s)))

private def apart (a b : Bits) :=
  !decide (decodeNat (fst a) < decodeNat (snd a)) ||
    !decide (decodeNat (fst b) < decodeNat (snd b)) ||
    !decide (decodeNat (fst a) < decodeNat (snd b)) ||
    !decide (decodeNat (fst b) < decodeNat (snd a))

private def compatible (z u j s : Bits) :=
  let same := decide (decodeNat (fst u) = decodeNat j)
  (same && decide (decodeNat (snd u) = decodeNat s)) ||
    !(same || share (frameAt (snd u) (stages (fst z))) (frameAt s (stages (fst z)))) ||
    apart (cell z (fst u) (snd u)) (cell z j s)

private def pairwiseOk (z _ j s : Bits) := eachOp compatible z (pack j s)

private def check (z : Bits) :=
  everyIndex costOk z (indices z) (jobs (fst z)) && eachOp timing z [] && eachOp pairwiseOk z []

private theorem apart_iff (a b : Bits) : apart a b = true ↔
    Disjoint (Finset.Ico (decodeNat (fst a)) (decodeNat (snd a)))
      (Finset.Ico (decodeNat (fst b)) (decodeNat (snd b))) := by
  simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h x hx hy
    omega
  · intro h
    have h' := @h (max (decodeNat (fst a)) (decodeNat (fst b)))
    omega

private def start (i : Input) (z : Bits) (j : Job i) (s : Stage i) :=
  decodeNat (fst (cell z (encodeNat j) (encodeNat s)))

private def finish (i : Input) (z : Bits) (j : Job i) (s : Stage i) :=
  decodeNat (snd (cell z (encodeNat j) (encodeNat s)))

private def subtotal (z : Bits) (n : ℕ) := decodeNat (frameAt (encodeNat n) (sums z))
private def bound (z : Bits) (n : ℕ) := decodeNat (frameAt (encodeNat n) (limits z))

private theorem pairwise_iff {x w : Bits} {i : Input} {I : List ℕ} (hx : bitDecode x = some i)
    (hi : bitDecode (fst w) = some I) (hs : Covers I i.2.1.length) (hj : Covers I i.2.2.1.length)
    (ht : ∀ j s, start i (pack x w) j s + processingTime i j s = finish i (pack x w) j s) :
    eachOp pairwiseOk (pack x w) [] = true ↔
      IsMPTOpenShopSchedule i.2.1 (processingTime i) (start i (pack x w)) := by
  have hμ := (decode_pair_fields (decode_pair_fields hx).2).1
  let z := pack x w
  have he (j k : Job i) (s t : Stage i) :
      compatible z (pack (encodeNat j) (encodeNat s)) (encodeNat k) (encodeNat t) = true ↔
      (j = k ∧ s = t) ∨ ¬ (j = k ∨ ∃ m, m ∈ i.2.1.get s ∧ m ∈ i.2.1.get t) ∨
        Disjoint (Finset.Ico (start i z j s) (start i z j s + processingTime i j s))
          (Finset.Ico (start i z k t) (start i z k t + processingTime i k t)) := by
    rw [ht j s, ht k t]
    simp only [compatible, pack, z, stages, fst, snd, firstFrame_delimit, afterFrame_delimit,
      decode_encodeNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, share_iff (getFrame hμ s) (getFrame hμ t), apart_iff, Fin.ext_iff,
      start, finish, or_assoc]
  dsimp only [z] at he
  simp only [eachOp_iff hx hi hs hj, pairwiseOk, he, IsMPTOpenShopSchedule]
  constructor
  · intro h
    constructor
    · intro j s t hne
      simpa [hne] using h j s j t
    · intro j s k t hne hm
      exact (h j s k t).resolve_left (fun h => hne (Prod.ext h.1 h.2)) |>.resolve_left
        (fun hn => hn (Or.inr hm))
  · rintro ⟨h₁, h₂⟩ j s k t
    by_cases ej : j = k
    · subst k
      by_cases es : s = t
      · exact Or.inl ⟨rfl, es⟩
      · exact Or.inr (Or.inr (h₁ j s t es))
    · right
      apply or_iff_not_imp_left.mpr
      intro h
      exact h₂ j s k t (fun e => ej (congrArg Prod.fst e)) ((not_not.mp h).resolve_left ej)

private def Valid (i : Input) (z : Bits) : Prop :=
  (∀ j : Job i, subtotal z j + bound z j = subtotal z (j.val + 1) ∧
    subtotal z (j.val + 1) ≤ i.2.2.2) ∧
  (∀ j s, start i z j s + processingTime i j s = finish i z j s ∧ finish i z j s ≤ bound z j) ∧
  IsMPTOpenShopSchedule i.2.1 (processingTime i) (start i z)

private theorem check_iff {x w : Bits} {i : Input} {I : List ℕ} (hx : bitDecode x = some i)
    (hi : bitDecode (fst w) = some I) (hw : WellFormed i)
    (hs : Covers I i.2.1.length) (hj : Covers I i.2.2.1.length) :
    check (pack x w) = true ↔ Valid i (pack x w) := by
  have hr := (decode_pair_fields (decode_pair_fields hx).2).2
  obtain ⟨hrows, hK⟩ := decode_pair_fields hr
  have hval : decodeNat (budget x) = i.2.2.2 := Option.some.inj hK
  have ht (j : Job i) (s : Stage i) :
      decodeNat (frameAt (encodeNat s) (frameAt (encodeNat j) (jobs x))) =
        processingTime i j s := by
    have hlen := hw.2.2.1 _ (List.get_mem i.2.2.1 j)
    have hlt : s.val < (i.2.2.1.get j).length := by rw [hlen]; exact s.isLt
    rw [processingTime, List.getD_eq_getElem _ _ hlt]
    exact Option.some.inj (getFrame (getFrame hrows j) ⟨s, hlt⟩)
  have hc : everyIndex costOk (pack x w) (indices (pack x w)) (jobs (fst (pack x w))) = true ↔
      ∀ j : Job i, subtotal (pack x w) j + bound (pack x w) j = subtotal (pack x w) (j.val + 1) ∧
        subtotal (pack x w) (j.val + 1) ≤ i.2.2.2 := by
    rw [show indices (pack x w) = fst w by simp [indices, fst, snd, pack],
      show fst (pack x w) = x by simp [fst, pack], everyIndex_iff hi hrows, and_iff_right hj]
    simp only [costOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, show fst (pack x w) = x by simp [fst, pack],
      hval, subtotal, bound]
  rw [check, Bool.and_eq_true, Bool.and_eq_true, hc, eachOp_iff hx hi hs hj, and_assoc, Valid]
  simp only [timing, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, show fst (pack x w) = x by simp [fst, pack], ht]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  exact pairwise_iff hx hi hs hj (fun j s => (h j s).1)

private theorem sound {i : Input} {z : Bits} (h : Valid i z) :
    MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible i := by
  obtain ⟨hc, ht, hs⟩ := h
  refine ⟨start i z, hs, ?_⟩
  have hsum (k : ℕ) (hk : k ≤ i.2.2.1.length) :
      ∑ j ∈ Finset.range k, bound z j ≤ subtotal z k ∧
      ∑ j ∈ Finset.range k, bound z j ≤ i.2.2.2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := hc ⟨k, hk⟩
      have hl := (ih (by omega)).1
      simp only [Finset.sum_range_succ]
      dsimp only at he
      omega
  calc
    _ ≤ ∑ j : Job i, bound z j := by
      refine Finset.sum_le_sum fun j _ => Finset.sup_le fun s _ => ?_
      exact (ht j s).1.trans_le (ht j s).2
    _ = ∑ j ∈ Finset.range i.2.2.1.length, bound z j := Fin.sum_univ_eq_sum_range (bound z) _
    _ ≤ i.2.2.2 := (hsum _ le_rfl).2

/-! ### Running time on arbitrary bit strings -/

private theorem polyEachOp {P : Bits → Bits → Bits → Bits → Bool}
    (hp : ∀ {z d j s : Bits → Bits}, IsPolyTime z → IsPolyTime d → IsPolyTime j →
      IsPolyTime s → IsPolyTime fun b => P (z b) (d b) (j b) (s b))
    {z d : Bits → Bits} (hz : IsPolyTime z) (hd : IsPolyTime d) :
    IsPolyTime fun b => eachOp P (z b) (d b) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold eachOp
  refine polyEveryIndex ?_ (polyPack hz hd) ((hz.comp g).comp f)
    ((((hz.comp f).comp g).comp g).comp f)
  intro c j k hc hj _
  refine polyEveryIndex ?_ (polyPack hj hc) (((hc.comp f).comp g).comp f)
    ((((hc.comp f).comp f).comp g).comp f)
  intro a s t ha hs _
  exact hp ((ha.comp g).comp f) ((ha.comp g).comp g) (ha.comp f) hs

private theorem polyCell {z j s : Bits → Bits} (hz : IsPolyTime z) (hj : IsPolyTime j)
    (hs : IsPolyTime s) : IsPolyTime fun b => cell (z b) (j b) (s b) := by
  have g := polyAfterFrame
  exact polyFrameAt hs (polyFrameAt hj ((((hz.comp g).comp g).comp g).comp g))

private theorem polyCheck {z : Bits → Bits} (hz : IsPolyTime z) :
    IsPolyTime fun b => check (z b) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hcost {a j k : Bits → Bits} (ha : IsPolyTime a) (hj : IsPolyTime j) (hk : IsPolyTime k) :
      IsPolyTime fun b => costOk (a b) (j b) (k b) := by
    have hsum := ((ha.comp g).comp g).comp f
    have hlim := (((ha.comp g).comp g).comp g).comp f
    have hbud := (((ha.comp f).comp g).comp g).comp g
    exact combine Bool.and (polyPlus (polyFrameAt hj hsum) (polyFrameAt hj hlim)
      (polyFrameAt hk hsum)) (polyNotB (polyNatLt hbud (polyFrameAt hk hsum)))
  have htime {a d j s : Bits → Bits} (ha : IsPolyTime a) (_ : IsPolyTime d) (hj : IsPolyTime j)
      (hs : IsPolyTime s) : IsPolyTime fun b => timing (a b) (d b) (j b) (s b) := by
    have hr := (((ha.comp f).comp g).comp g).comp f
    have hlim := (((ha.comp g).comp g).comp g).comp f
    have h := polyCell ha hj hs
    exact combine Bool.and (polyPlus (h.comp f) (polyFrameAt hs (polyFrameAt hj hr)) (h.comp g))
      (polyNotB (polyNatLt (polyFrameAt hj hlim) (h.comp g)))
  have hp {a u j s : Bits → Bits} (ha : IsPolyTime a) (hu : IsPolyTime u) (hj : IsPolyTime j)
      (hs : IsPolyTime s) : IsPolyTime fun b => compatible (a b) (u b) (j b) (s b) := by
    have hμ := ((ha.comp f).comp g).comp f
    have hm := polyAnyF (P := contains) (polyContains f g) (polyFrameAt hs hμ)
      (polyFrameAt (hu.comp g) hμ)
    have h := polyNatEq (hu.comp f) hj
    have A := polyCell ha (hu.comp f) (hu.comp g)
    have B := polyCell ha hj hs
    exact combine Bool.or (combine Bool.or (combine Bool.and h (polyNatEq (hu.comp g) hs))
      (polyNotB (combine Bool.or h hm))) (combine Bool.or (combine Bool.or (combine Bool.or
        (polyNotB (polyNatLt (A.comp f) (A.comp g))) (polyNotB (polyNatLt (B.comp f) (B.comp g))))
        (polyNotB (polyNatLt (A.comp f) (B.comp g)))) (polyNotB (polyNatLt (B.comp f) (A.comp g))))
  refine combine Bool.and (combine Bool.and (polyEveryIndex (P := costOk) hcost hz
    ((hz.comp g).comp f) ((((hz.comp f).comp g).comp g).comp f))
    (polyEachOp (P := timing) htime hz (polyConst [])))
    (polyEachOp (P := pairwiseOk) ?_ hz (polyConst []))
  intro a d j s ha _ hj hs
  exact polyEachOp (P := compatible) hp ha (polyPack hj hs)

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := List ℕ) (fst q.2)).isSome &&
    shape q.1 (fst q.2) && check (pack q.1 q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi := hw.comp polyFirstFrame
  have hl := polyDecodable_list polyDecodable_nat
  have hm := polyDecodable_list hl
  have input : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hm (polyDecodable_prod hm polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (input _ hx) (hl _ hi))
    (polyShape hx hi)) (polyCheck (polyPack hx hw))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = pack (bitEncode x) (bitEncode w) by rfl,
    pack, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify, fst]

/-! ### Short witnesses -/

-- Delete globally idle slots. The count of occupied slots before an operation cannot increase
-- its start, and increases by at least its duration before any disjoint later operation.
private theorem compact {i : Input}
    (h : MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible i) :
    ∃ σ : Job i → Stage i → ℕ, IsMPTOpenShopSchedule i.2.1 (processingTime i) σ ∧
      (∑ j, completionTime (processingTime i) σ j) ≤ i.2.2.2 ∧
      ∀ j s, σ j s ≤ ∑ k, ∑ t, processingTime i k t := by
  obtain ⟨σ, hs, hc⟩ := h
  let p := processingTime i
  let occ (j : Job i) (s : Stage i) := Finset.Ico (σ j s) (σ j s + p j s)
  let busy := Finset.univ.biUnion fun j => Finset.univ.biUnion (occ j)
  let shift (a : ℕ) := (Finset.range a ∩ busy).card
  have hgap (j s) (b : ℕ) (h : σ j s + p j s ≤ b) : shift (σ j s) + p j s ≤ shift b := by
    have hd : Disjoint (Finset.range (σ j s) ∩ busy) (occ j s) := by
      simp only [Finset.disjoint_left, occ, Finset.mem_Ico, Finset.mem_inter, Finset.mem_range]
      omega
    have hsub : (Finset.range (σ j s) ∩ busy) ∪ occ j s ⊆ Finset.range b ∩ busy := by
      intro a ha
      rcases Finset.mem_union.mp ha with h₁ | h₂
      · obtain ⟨ha, hb⟩ := Finset.mem_inter.mp h₁
        exact Finset.mem_inter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp ha).trans_le
          ((Nat.le_add_right _ _).trans h)), hb⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_Ico.mp h₂).2.trans_le h),
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
            ⟨s, Finset.mem_univ _, h₂⟩⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, show (occ j s).card = p j s by simp [occ]] at this
    exact this
  have dis (j s k t) (hd : Disjoint (occ j s) (occ k t)) :
      Disjoint (Finset.Ico (shift (σ j s)) (shift (σ j s) + p j s))
        (Finset.Ico (shift (σ k t)) (shift (σ k t) + p k t)) := by
    simp only [occ, Finset.disjoint_left, Finset.mem_Ico] at hd ⊢
    have := @hd (max (σ j s) (σ k t))
    have := hgap j s (σ k t)
    have := hgap k t (σ j s)
    intro a ha hb
    omega
  refine ⟨fun j s => shift (σ j s), ⟨fun j s t h => dis j s j t (hs.1 j s t h),
    fun j s k t h h' => dis j s k t (hs.2 j s k t h h')⟩, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun j _ => Finset.sup_le fun s _ => ?_) hc
    have hl : shift (σ j s) ≤ σ j s := (Finset.card_le_card Finset.inter_subset_left).trans
      (Finset.card_range _).le
    exact (Nat.add_le_add_right hl _).trans (Finset.le_sup (f := fun t => σ j t + p j t)
      (Finset.mem_univ s))
  · intro j s
    refine (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_))
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => by simp [occ, p])

private def costs (i : Input) (σ : Job i → Stage i → ℕ) (n : ℕ) :=
  if h : n < i.2.2.1.length then completionTime (processingTime i) σ ⟨n, h⟩ else 0

private def running (i : Input) (σ : Job i → Stage i → ℕ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, costs i σ j

private def operations (i : Input) (σ : Job i → Stage i → ℕ) (j : Job i) (s : Stage i) :=
  (σ j s, σ j s + processingTime i j s)

private def certificate (i : Input) (σ : Job i → Stage i → ℕ) (N : ℕ) :=
  pack (bitEncode (List.range (N + 1)))
    (pack (bitEncode (List.ofFn fun k : Fin (i.2.2.1.length + 1) => running i σ k))
      (pack (bitEncode (List.ofFn fun k : Job i => costs i σ k))
        (bitEncode (List.ofFn fun j => List.ofFn (operations i σ j)))))

private theorem readFn {α : Type} [BitstringEncoding α] {n : ℕ} (f : Fin n → α)
    {x : Bits} (h : bitDecode x = some (List.ofFn f)) (j : Fin n) :
    bitDecode (frameAt (encodeNat j) x) = some (f j) := by
  simpa using getFrame h (j.cast List.length_ofFn.symm)

private theorem readCell {i : Input} (σ : Job i → Stage i → ℕ) (x : Bits) (N : ℕ)
    (j : Job i) (s : Stage i) :
    bitDecode (cell (pack x (certificate i σ N)) (encodeNat j) (encodeNat s)) =
      some (operations i σ j s) := by
  simp only [cell, table, certificate, snd, pack, afterFrame_delimit]
  exact readFn _ (readFn _ (bitDecode_bitEncode _) j) s

private theorem running_le {i : Input} {σ : Job i → Stage i → ℕ}
    (hc : (∑ j, completionTime (processingTime i) σ j) ≤ i.2.2.2)
    (n : ℕ) (hn : n ≤ i.2.2.1.length) : running i σ n ≤ i.2.2.2 := by
  have h : running i σ i.2.2.1.length ≤ i.2.2.2 := by
    rw [running, ← Fin.sum_univ_eq_sum_range]
    simpa [costs] using hc
  exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hn)) h

private theorem complete {i : Input} {σ : Job i → Stage i → ℕ}
    (hs : IsMPTOpenShopSchedule i.2.1 (processingTime i) σ)
    (hc : (∑ j, completionTime (processingTime i) σ j) ≤ i.2.2.2) (x : Bits) (N : ℕ) :
    Valid i (pack x (certificate i σ N)) := by
  let z := pack x (certificate i σ N)
  have hstart : start i z = σ := by
    funext j s
    exact Option.some.inj (decode_pair_fields (readCell σ x N j s)).1
  have hend (j s) : finish i z j s = σ j s + processingTime i j s :=
    Option.some.inj (decode_pair_fields (readCell σ x N j s)).2
  have hsum (n : ℕ) (hn : n ≤ i.2.2.1.length) : subtotal z n = running i σ n := by
    simp only [subtotal, z, sums, pack, certificate, fst, snd,
      afterFrame_delimit, firstFrame_delimit]
    exact Option.some.inj (readFn (fun k : Fin (i.2.2.1.length + 1) => running i σ k)
      (bitDecode_bitEncode _) ⟨n, by omega⟩)
  have hbound (j : Job i) : bound z j = costs i σ j := by
    simp only [bound, z, limits, pack, certificate, fst, snd,
      afterFrame_delimit, firstFrame_delimit]
    exact Option.some.inj (readFn (fun k : Job i => costs i σ k) (bitDecode_bitEncode _) j)
  change Valid i z
  unfold Valid
  rw [hstart]
  refine ⟨fun j => ?_, fun j s => ?_, hs⟩
  · rw [hsum j j.isLt.le, hsum _ j.isLt, hbound]
    exact ⟨(Finset.sum_range_succ _ _).symm, running_le hc _ j.isLt⟩
  · rw [hend, hbound, costs, dite_eq_left j.isLt]
    exact ⟨rfl, Finset.le_sup (f := fun t => σ j t + processingTime i j t) (Finset.mem_univ s)⟩

private theorem length_ofFn {α : Type} [BitstringEncoding α] {n N B : ℕ} (f : Fin n → α)
    (hn : n ≤ N) (h : ∀ i, (bitEncode (f i)).length ≤ B) :
    (bitEncode (List.ofFn f)).length ≤ N * (2 * B + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (2 * B + 1) hn)
  clear hn
  induction n with
  | zero => rw [List.ofFn_zero]; exact Nat.zero_le _
  | succ n ih =>
    have ht := ih (fun j => f j.succ) (fun j => h j.succ)
    rw [List.ofFn_succ, Nat.succ_mul]
    change (delimit (bitEncode (f 0)) ++ bitEncode (List.ofFn fun j : Fin n => f j.succ)).length ≤ _
    rw [List.length_append, length_delimit]
    have := h 0
    omega

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧ i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨m, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨a, t, rfl, ha, ht⟩ := decoded_pair_parts hr
  obtain ⟨b, k, rfl, hb, hk⟩ := decoded_pair_parts ht
  have hs := decoded_list_length_le ha
  have hj := decoded_list_length_le hb
  have h := length_normalizeNat_le k
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    show decodeNat k = i.2.2.2 from Option.some.inj hk] at h
  simp only [List.length_append, length_delimit]
  refine ⟨hs.trans ?_, hj.trans ?_, h.trans ?_⟩ <;> omega

private theorem short {x : Bits} {i : Input} {σ : Job i → Stage i → ℕ} (hx : bitDecode x = some i)
    (hc : (∑ j, completionTime (processingTime i) σ j) ≤ i.2.2.2) :
    (certificate i σ x.length).length ≤ 40 * (x.length + 1) ^ 3 := by
  obtain ⟨hs, hj, hk⟩ := input_bounds hx
  let N := x.length + 1
  have hids := bounded_nat_list_encode_length_le (List.range N) N (by simp)
    (fun _ h => List.mem_range.mp h)
  have hsum := length_ofFn (N := N) (B := N)
    (fun k : Fin (i.2.2.1.length + 1) => running i σ k) (by unfold N; omega) (fun k => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (running_le hc _ (Nat.le_of_lt_succ k.isLt))).trans hk)
  have hcost (j : Job i) : completionTime (processingTime i) σ j ≤ i.2.2.2 :=
    (Finset.single_le_sum (f := completionTime (processingTime i) σ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hc
  have hlim := length_ofFn (N := N) (B := N) (fun j : Job i => costs i σ j) (by unfold N; omega)
    (fun j => by
      rw [BinaryNatEncoding.length_bitEncode, costs, dite_eq_left j.isLt]
      exact (Nat.size_le_size (hcost j)).trans hk)
  have ht := length_ofFn (N := N) (B := N * (2 * (2 * N + N + 1) + 1))
    (fun j : Job i => List.ofFn (operations i σ j)) (by unfold N; omega) (fun j => by
      refine length_ofFn _ (by unfold N; omega) fun s => ?_
      have he : σ j s + processingTime i j s ≤ i.2.2.2 :=
        (Finset.le_sup (f := fun t => σ j t + processingTime i j t) (Finset.mem_univ s)).trans
          (hcost j)
      have he' := (Nat.size_le_size he).trans hk
      have ha := (Nat.size_le_size ((Nat.le_add_right _ _).trans he)).trans hk
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      simp only [operations, N]
      omega)
  unfold certificate pack
  simp only [List.length_append, length_delimit]
  have hp : 6 * (N * (2 * N + 1)) + 3 + N * (2 * (N * (2 * (2 * N + N + 1) + 1)) + 1) ≤
      40 * N ^ 3 := by
    have h₁ : N ≤ N * N := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h₂ : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h₀ : 1 ≤ N := Nat.succ_pos _
    nlinarith
  refine le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hids) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlim) _) ht))) ?_
  apply le_trans _ hp
  omega

/-- **`OMPT2||ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTwoMachinesTotalCompletion_mem_NP :
    multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, hx, verify]
  | some i =>
    simp only [multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨σ, hs, hc, -⟩ := compact hf
      let w := certificate i σ x.length
      have hi : bitDecode (fst w) = some (List.range (x.length + 1)) := by
        simp only [w, certificate, fst, pack, firstFrame_delimit, bitDecode_bitEncode]
      obtain ⟨ha, hb, -⟩ := input_bounds hx
      have cover (n : ℕ) (hn : n ≤ x.length) : Covers (List.range (x.length + 1)) n :=
        fun j hj => List.mem_range.mpr (by omega)
      refine ⟨w, by simpa using short hx hc, ?_⟩
      simp only [verify, hx, hi, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
      exact ⟨(shape_iff hx hi).mpr ⟨hw, cover _ ha, cover _ hb⟩,
        (check_iff hx hi hw (cover _ ha) (cover _ hb)).mpr (complete hs hc _ _)⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hv
      obtain ⟨⟨⟨-, I, hi⟩, hshape⟩, hcheck⟩ := hv
      obtain ⟨hw, hs, hj⟩ := (shape_iff hx hi).mp hshape
      exact ⟨hw, sound ((check_iff hx hi hw hs hj).mp hcheck)⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion
