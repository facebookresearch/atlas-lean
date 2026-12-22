/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Order.Fin.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine MPM flow shop with unit chains

* `mpmFlowShopTwoMachinesUnitChainsLateJobs_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs

open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule completionTime)

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open ComplexityTheory.IsPolyTime (combine)

private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Bits := List Bool
private abbrev Op := ℕ × ℕ
private abbrev Row := Bool × List Op
private abbrev Certificate := List Row

private theorem nat_decoded {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem allFrames {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {as : List α}
    (h : bitDecode x = some as)
    (e : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode h (Q := fun a => decide (Q a)) (fun b a hb => by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using e b a hb), List.all_eq_true]
  simp only [decide_eq_true_eq]

private theorem anyFrame {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {as : List α}
    (h : bitDecode x = some as)
    (e : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ as, Q a := by
  classical
  rw [anyF_decode h (Q := fun a => decide (Q a)) (fun b a hb => by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using e b a hb), List.any_eq_true]
  simp only [decide_eq_true_eq]

private theorem zipFrames {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {Q : α → β → Prop}
    {c x y : Bits} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs)
    (e : ∀ p q a b, bitDecode p = some a → bitDecode q = some b → (P c p q = true ↔ Q a b)) :
    all2 P c x y = true ↔ List.Forall₂ Q as bs := by
  classical
  rw [all2_decode hx hy (Q := fun a b => decide (Q a b)) (fun p q a b hp hq => by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using e p q a b hp hq)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  clear hx hy
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
        List.forall_mem_cons, List.forall₂_cons]
      rw [← ih]
      tauto

-- A scan emits one empty frame for each selected head. The selection predicate may inspect
-- the unconsumed suffix, which also lets us check a relation on every pair of positions.
private def markStep (P : Bits → Bits → Bits → Bool) (s : Bits) : Bits :=
  let xs := firstFrame s
  delimit (afterFrame xs) ++
    ((if !xs.isEmpty && P (firstFrame xs) (afterFrame xs) [] then [false] else []) ++
      afterFrame s)

private def markFrames (P : Bits → Bits → Bits → Bool) (xs : Bits) : Bits :=
  let s := delimit xs
  afterFrame ((markStep P)^[(bitEncode s).length + 1] s)

private def markCount {α : Type} (Q : α → List α → Bool) : List α → ℕ
  | [] => 0
  | a :: as => (if Q a as then 1 else 0) + markCount Q as

private theorem markStep_run {α : Type} [BitstringEncoding α]
    (P : Bits → Bits → Bits → Bool) (Q : α → List α → Bool)
    (e : ∀ p r a as, bitDecode p = some a → bitDecode r = some as → P p r [] = Q a as)
    (k : ℕ) {as : List α} {xs : Bits} (h : bitDecode xs = some as) (hk : as.length ≤ k)
    (out : Bits) :
    (markStep P)^[k] (delimit xs ++ out) =
      delimit [] ++ List.replicate (markCount Q as) false ++ out := by
  induction k generalizing as xs out with
  | zero =>
    have ha : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst as
    have hx : xs = [] := by
      cases xs with
      | nil => rfl
      | cons b bs =>
        change (undelimitBlocks (b :: bs)).bind (List.mapM bitDecode) = some [] at h
        obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
        have hlen := length_eq_of_mapM_eq_some bitDecode hm
        have he := blocks_decode_sound hp
        have heps : ps = [] := List.eq_nil_of_length_eq_zero hlen.symm
        rw [heps] at he
        simp at he
    subst xs
    rfl
  | succ k ih =>
    cases xs with
    | nil =>
      have ha : as = [] := Option.some.inj h.symm
      subst as
      have hf : markStep P (delimit [] ++ out) = delimit [] ++ out := by
        simp [markStep]
      simp [Function.iterate_fixed hf, markCount]
    | cons b bs =>
      change (undelimitBlocks (b :: bs)).bind (List.mapM bitDecode) = some as at h
      obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
      have he := blocks_decode_sound hp
      cases ps with
      | nil => simp at he
      | cons p ps =>
        simp only [List.map_cons, List.flatten_cons] at he
        let r := (ps.map delimit).flatten
        have hh : bitDecode (α := List α) (delimit p ++ r) = some as := by
          rw [← he]
          exact Option.bind_eq_some_iff.mpr ⟨p :: ps, hp, hm⟩
        rw [decode_list_delimit] at hh
        obtain ⟨a, ha, hh⟩ := Option.bind_eq_some_iff.mp hh
        obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp hh
        have he' : b :: bs = delimit p ++ r := he
        rw [he', Function.iterate_succ_apply]
        have hn : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
        have hstep : markStep P (delimit (delimit p ++ r) ++ out) =
            delimit r ++ ((if Q a tail then [false] else []) ++ out) := by
          simp only [markStep, firstFrame_delimit, afterFrame_delimit, hn, Bool.not_false,
            Bool.true_and, e p r a tail ha ht]
        rw [hstep, ih ht (by simpa using hk)]
        cases hq : Q a tail
        · simp [markCount, hq]
        · simp only [markCount, hq, ite_true, List.append_assoc]
          rw [Nat.add_comm 1, List.replicate_succ']
          simp only [List.append_assoc, List.singleton_append]

private theorem markFrames_spec {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bits → Bool} (Q : α → List α → Bool)
    (e : ∀ p r a as, bitDecode p = some a → bitDecode r = some as → P p r [] = Q a as)
    {as : List α} {xs : Bits} (h : bitDecode xs = some as) :
    markFrames P xs = List.replicate (markCount Q as) false := by
  unfold markFrames
  have hk : as.length ≤ (bitEncode (delimit xs)).length + 1 := by
    have := decoded_list_length_le h
    simp only [length_bitEncode_bits, length_delimit]
    omega
  simpa [List.append_assoc] using congrArg afterFrame (markStep_run P Q e _ h hk [])

private def pairwiseFrames (P : Bits → Bits → Bool) (xs : Bits) : Bool :=
  (markFrames (fun p r _ => !allF P p r) xs).isEmpty

private theorem pairwiseFrames_spec {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bool} {R : α → α → Prop}
    {as : List α} {xs : Bits} (h : bitDecode xs = some as)
    (e : ∀ p q a b, bitDecode p = some a → bitDecode q = some b → (P p q = true ↔ R a b)) :
    pairwiseFrames P xs = true ↔ as.Pairwise R := by
  classical
  let Q (a : α) (as : List α) := !(as.all fun b => decide (R a b))
  have hm : markFrames (fun p r _ => !allF P p r) xs =
      List.replicate (markCount Q as) false := by
    apply markFrames_spec Q _ h
    intro p r a as hp hr
    rw [allF_decode hr (Q := fun b => decide (R a b))]
    intro q b hq
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using e p q a b hp hq
  rw [pairwiseFrames, hm, List.isEmpty_iff, List.replicate_eq_nil_iff]
  clear h hm
  induction as with
  | nil => simp [markCount]
  | cons a as ih =>
    have hv : (as.all fun b => decide (R a b)) = true ↔ ∀ b ∈ as, R a b := by
      simp only [List.all_eq_true, decide_eq_true_eq]
    have he : Q a as = true ↔ ¬ ∀ b ∈ as, R a b := by
      simp only [Q, Bool.not_eq_true', ← Bool.not_eq_true, hv]
    have ih' : markCount Q as = 0 ↔ List.Pairwise R as := ih
    rw [markCount, List.pairwise_cons, Nat.add_eq_zero_iff, ih']
    by_cases hq : Q a as = true
    · simp [hq, he.mp hq]
    · have hall : ∀ b ∈ as, R a b := not_not.mp (mt he.mpr hq)
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, Bool.not_eq_true, and_congr_left_iff]
      exact fun _ => iff_of_true (Bool.eq_false_iff.mpr hq) hall

private theorem polyF {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => firstFrame (f s)) := hf.comp polyFirstFrame

private theorem polyA {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => afterFrame (f s)) := hf.comp polyAfterFrame

private theorem polyEmpty {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => (f s).isEmpty) := hf.comp polyIsEmpty

private theorem polyDel {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => delimit (f s)) := hf.comp polyDelimit

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s && g s) := combine Bool.and hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s || g s) := combine Bool.or hf hg

private theorem polyIdentity : IsPolyTime (fun s : Bits => s) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private theorem polyMarkFrames {P : Bits → Bits → Bits → Bool}
    (hp : IsPolyTime (fun s => P (firstFrame s) (afterFrame s) []))
    {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (fun s => markFrames P (f s)) := by
  have hpred : IsPolyTime (fun s => P (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) []) :=
    polyFirstFrame.comp hp
  have hstep : IsPolyTime (markStep P) := by
    have hempty := polyEmpty polyFirstFrame
    have hb := polyAnd (polyNotB hempty) hpred
    exact polyAppend (polyDel (polyA polyFirstFrame))
      (polyAppend (polyIte hb (polyConst [false]) (polyConst [])) polyAfterFrame)
  have hi := IsPolyTime.iterate hstep 6 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_frames s
    have h₂ := length_afterFrame_le (firstFrame s)
    simp only [markStep, List.length_append, length_delimit]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega)
  exact ((polyDel hf).comp hi).comp polyAfterFrame

private theorem polyPairwise {P : Bits → Bits → Bool}
    (hp : IsPolyTime (fun s => P (firstFrame s) (afterFrame s)))
    {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (fun s => pairwiseFrames P (f s)) :=
  polyEmpty (polyMarkFrames (polyNotB (polyAllF hp polyFirstFrame polyAfterFrame)) hf)

private theorem length_markFrames_lt {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bits → Bool} (Q : α → List α → Bool)
    (e : ∀ p r a as, bitDecode p = some a → bitDecode r = some as → P p r [] = Q a as)
    {as : List α} {xs : Bits} (h : bitDecode xs = some as) (k : Bits) :
    frameLt k (markFrames P xs) = decide (decodeNat k < markCount Q as) := by
  rw [markFrames_spec Q e h]
  have hzero (n : ℕ) : bitEncode (List.replicate n (0 : ℕ)) = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change false :: bitEncode (List.replicate n (0 : ℕ)) = List.replicate (n + 1) false
      rw [ih, List.replicate_succ]
  have hd : bitDecode (α := List ℕ) (List.replicate (markCount Q as) false) =
      some (List.replicate (markCount Q as) 0) := by
    rw [← hzero, bitDecode_bitEncode]
  rw [frameLt_decode hd, List.length_replicate]

private def containsNat (n xs : Bits) : Bool :=
  anyF (fun n v => decide (decodeNat n = decodeNat v)) n xs

private def subsetRaw (xs ys : Bits) : Bool :=
  allF (fun ys n => containsNat n ys) ys xs

private def stageOk (xs : Bits) : Bool :=
  !xs.isEmpty && allF (fun _ m => decide (decodeNat m < decodeNat (bitEncode (2 : ℕ)))) [] xs

private def stagesOk (xs : Bits) : Bool :=
  !xs.isEmpty && allF (fun _ s => stageOk s) [] xs &&
    pairwiseFrames (fun p q => !(subsetRaw p q && subsetRaw q p)) xs

private def allowed (stage op : Bits) : Bool :=
  containsNat (afterFrame op) stage

private def earlier (p q : Bits) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat (firstFrame q))

private def rowOk (stages due row : Bits) : Bool :=
  let ops := afterFrame row
  all2 (fun _ s o => allowed s o) [] stages ops &&
    pairwiseFrames earlier ops &&
    ((firstFrame row).headD false ||
      allF (fun d o => decide (decodeNat (firstFrame o) < decodeNat d)) due ops)

private def rowsDisjoint (p q : Bits) : Bool :=
  allF (fun qs o => allF (fun o v =>
    !(decide (decodeNat (firstFrame o) = decodeNat (firstFrame v)) &&
      decide (decodeNat (afterFrame o) = decodeNat (afterFrame v)))) o qs)
    (afterFrame q) (afterFrame p)

private def before (p q : Bits) : Bool :=
  allF (fun qs o => allF earlier o qs) (afterFrame q) (afterFrame p)

private def arcOk (rows e : Bits) : Bool :=
  frameLt (firstFrame e) rows && frameLt (afterFrame e) rows &&
    before (frameAt (firstFrame e) rows) (frameAt (afterFrame e) rows)

private def arcDistinct (e f : Bits) : Bool :=
  !decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) &&
    !decide (decodeNat (afterFrame e) = decodeNat (afterFrame f))

private def lateMark (row : Bits) : Bool := (firstFrame row).headD false

private def rawCheck (x rows : Bits) : Bool :=
  let stages := firstFrame x
  let dues := firstFrame (afterFrame x)
  let arcs := firstFrame (afterFrame (afterFrame x))
  let budget := afterFrame (afterFrame (afterFrame x))
  stagesOk stages && all2 rowOk stages dues rows && pairwiseFrames rowsDisjoint rows &&
    pairwiseFrames arcDistinct arcs && allF arcOk rows arcs &&
    !frameLt budget (markFrames (fun row _ _ => lateMark row) rows)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && rawCheck q.1 q.2

local syntax "poly_check" : tactic

macro_rules
  | `(tactic| poly_check) =>
    `(tactic| first
      | assumption
      | exact polyIdentity
      | apply polyF <;> poly_check
      | apply polyA <;> poly_check
      | apply polyEmpty <;> poly_check
      | apply polyHead <;> poly_check
      | apply polyAnd <;> poly_check
      | apply polyOr <;> poly_check
      | apply polyNotB <;> poly_check
      | apply polyNatLt <;> poly_check
      | apply polyNatEq <;> poly_check
      | apply polyFrameAt <;> poly_check
      | apply polyFrameLt <;> poly_check
      | apply polyAllF <;> poly_check
      | apply polyAnyF <;> poly_check
      | apply polyAll2 <;> poly_check
      | apply polyPairwise <;> poly_check
      | apply polyMarkFrames <;> poly_check
      | exact polyConst _)

private theorem polyEarlier {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => earlier (f s) (g s)) := by
  unfold earlier
  poly_check

private theorem polyBefore {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => before (f s) (g s)) := by
  unfold before
  exact polyAllF (P := fun qs o => allF earlier o qs)
    (polyAllF (P := earlier) (polyEarlier polyFirstFrame polyAfterFrame) polyAfterFrame
      polyFirstFrame) (polyA hg) (polyA hf)

private theorem polyRowOk {f g h : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hh : IsPolyTime h) : IsPolyTime (fun s => rowOk (f s) (g s) (h s)) := by
  have he := polyPairwise (P := earlier) (polyEarlier polyFirstFrame polyAfterFrame) (polyA hh)
  simp only [rowOk, allowed, containsNat]
  poly_check

private theorem polyRowsDisjoint {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => rowsDisjoint (f s) (g s)) := by
  unfold rowsDisjoint
  poly_check

private theorem polyArcDistinct {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => arcDistinct (f s) (g s)) := by
  unfold arcDistinct
  poly_check

private theorem polyArcOk {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => arcOk (f s) (g s)) := by
  unfold arcOk
  have hb := polyBefore (polyFrameAt (polyF hg) hf) (polyFrameAt (polyA hg) hf)
  poly_check

private theorem polyRawCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime (fun s => rawCheck (X s) (W s)) := by
  have h₁ := polyAll2 (P := rowOk)
    (polyRowOk polyFirstFrame (polyF polyAfterFrame) (polyA polyAfterFrame)) (polyF hx)
    (polyF (polyA hx)) hw
  have h₂ := polyPairwise (P := rowsDisjoint) (polyRowsDisjoint polyFirstFrame polyAfterFrame) hw
  have h₃ := polyPairwise (P := arcDistinct) (polyArcDistinct polyFirstFrame polyAfterFrame)
    (polyF (polyA (polyA hx)))
  have h₄ := polyAllF (P := arcOk) (polyArcOk polyFirstFrame polyAfterFrame) hw
    (polyF (polyA (polyA hx)))
  simp only [rawCheck, stagesOk, stageOk, subsetRaw, containsNat, lateMark]
  poly_check

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
  have hc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := polyAnd (polyAnd (hi _ hx) (hc _ hw)) (polyRawCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem empty_decoded {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (h : bitDecode x = some as) : x.isEmpty = true ↔ as = [] := by
  rw [List.isEmpty_iff]
  constructor
  · rintro rfl
    exact Option.some.inj h.symm
  · intro he
    subst as
    have hd : (undelimitBlocks x).bind (List.mapM (bitDecode (α := α))) = some [] := h
    obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hd
    have hl := length_eq_of_mapM_eq_some bitDecode hm
    have hx := blocks_decode_sound hp
    have heps : ps = [] := List.eq_nil_of_length_eq_zero hl.symm
    rw [heps] at hx
    exact hx

private theorem contains_spec {n x : Bits} {as : List ℕ} (h : bitDecode x = some as) :
    containsNat n x = true ↔ decodeNat n ∈ as := by
  rw [containsNat, anyFrame (Q := fun a => decodeNat n = a) h]
  · simp
  · intro p a hp
    simp [nat_decoded hp]

private theorem subset_spec {x y : Bits} {as bs : List ℕ}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs) :
    subsetRaw x y = true ↔ as ⊆ bs := by
  apply allFrames hx
  intro p a hp
  rw [contains_spec hy, nat_decoded hp]

private theorem stage_spec {x : Bits} {as : List ℕ} (hx : bitDecode x = some as) :
    stageOk x = true ↔ as ≠ [] ∧ ∀ m ∈ as, m < 2 := by
  simp only [stageOk, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    empty_decoded hx]
  rw [allFrames (Q := fun m : ℕ => m < 2) hx]
  intro p a hp
  simp [nat_decoded hp]

private def StageValid (stages : List (List ℕ)) : Prop :=
  stages ≠ [] ∧ (∀ s ∈ stages, s ≠ [] ∧ ∀ m ∈ s, m < 2) ∧
    stages.Pairwise (fun p q => p.toFinset ≠ q.toFinset)

private theorem stages_spec {x : Bits} {stages : List (List ℕ)}
    (h : bitDecode x = some stages) : stagesOk x = true ↔ StageValid stages := by
  simp only [stagesOk, StageValid, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    empty_decoded h]
  rw [allFrames (Q := fun s : List ℕ => s ≠ [] ∧ ∀ m ∈ s, m < 2) h
    (fun _ _ hs => stage_spec hs)]
  rw [pairwiseFrames_spec (R := fun p q : List ℕ => p.toFinset ≠ q.toFinset) h]
  · tauto
  · intro p q a b hp hq
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, subset_spec hp hq,
      subset_spec hq hp]
    rw [ne_eq, Finset.ext_iff]
    simp only [List.mem_toFinset]
    constructor
    · exact fun h' he => h' ⟨fun _ ha => (he _).mp ha, fun _ hb => (he _).mpr hb⟩
    · exact fun h' ⟨hab, hba⟩ => h' (fun _ => ⟨fun ha => hab ha, fun hb => hba hb⟩)

private theorem allowed_spec {s o : Bits} {stage : List ℕ} {op : Op}
    (hs : bitDecode s = some stage) (ho : bitDecode o = some op) :
    allowed s o = true ↔ op.2 ∈ stage := by
  rw [allowed, contains_spec hs, nat_decoded (decode_pair_fields ho).2]

private theorem earlier_spec {p q : Bits} {a b : Op}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    earlier p q = true ↔ a.1 < b.1 := by
  simp [earlier, nat_decoded (decode_pair_fields hp).1, nat_decoded (decode_pair_fields hq).1]

private def RowValid (stages : List (List ℕ)) (due : ℕ) (row : Row) : Prop :=
  List.Forall₂ (fun (s : List ℕ) (o : Op) => o.2 ∈ s) stages row.2 ∧
    row.2.Pairwise (fun p q => p.1 < q.1) ∧
    (row.1 = true ∨ ∀ o ∈ row.2, o.1 < due)

private theorem row_spec {s d r : Bits} {ss : List (List ℕ)} {due : ℕ} {row : Row}
    (hs : bitDecode s = some ss) (hd : bitDecode d = some due)
    (hr : bitDecode r = some row) : rowOk s d r = true ↔ RowValid ss due row := by
  obtain ⟨hflag, hops⟩ := decode_pair_fields hr
  simp only [rowOk, RowValid, Bool.and_eq_true, Bool.or_eq_true, bool_eq_of_decode hflag,
    List.headD_cons]
  rw [zipFrames hs hops (fun _ _ _ _ hp hq => allowed_spec hp hq),
    pairwiseFrames_spec hops (fun _ _ _ _ hp hq => earlier_spec hp hq),
    allFrames (Q := fun o : Op => o.1 < due) hops]
  · tauto
  · intro p a hp
    simp [nat_decoded hd, nat_decoded (decode_pair_fields hp).1]

private def RowsDisjoint (p q : Row) : Prop :=
  ∀ o ∈ p.2, ∀ v ∈ q.2, o ≠ v

private theorem disjoint_spec {p q : Bits} {a b : Row} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : rowsDisjoint p q = true ↔ RowsDisjoint a b := by
  unfold rowsDisjoint RowsDisjoint
  apply allFrames (decode_pair_fields hp).2
  intro o v hv
  apply allFrames (decode_pair_fields hq).2
  intro o' v' hv'
  obtain ⟨he, hf⟩ := decode_pair_fields hv
  obtain ⟨he', hf'⟩ := decode_pair_fields hv'
  simp only [nat_decoded he, nat_decoded hf, nat_decoded he', nat_decoded hf',
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq, Prod.ext_iff]
  tauto

private def RowBefore (p q : Row) : Prop :=
  ∀ o ∈ p.2, ∀ v ∈ q.2, o.1 < v.1

private theorem before_spec {p q : Bits} {a b : Row} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : before p q = true ↔ RowBefore a b := by
  unfold before RowBefore
  apply allFrames (decode_pair_fields hp).2
  intro o v hv
  exact allFrames (decode_pair_fields hq).2 (fun _ _ hv' => earlier_spec hv hv')

private def ArcValid (rows : Certificate) (e : ℕ × ℕ) : Prop :=
  ∃ (hi : e.1 < rows.length) (hj : e.2 < rows.length), RowBefore rows[e.1] rows[e.2]

private theorem arc_spec {r e : Bits} {rows : Certificate} {p : ℕ × ℕ}
    (hr : bitDecode r = some rows) (he : bitDecode e = some p) :
    arcOk r e = true ↔ ArcValid rows p := by
  obtain ⟨hp, hq⟩ := decode_pair_fields he
  simp only [arcOk, frameLt_decode hr, nat_decoded hp, nat_decoded hq, Bool.and_eq_true,
    decide_eq_true_eq, ArcValid]
  by_cases hi : p.1 < rows.length
  · by_cases hj : p.2 < rows.length
    · have h₁ := frameAt_decode hr (j := firstFrame e) (by simpa only [nat_decoded hp] using hi)
      have h₂ := frameAt_decode hr (j := afterFrame e) (by simpa only [nat_decoded hq] using hj)
      simp only [nat_decoded hp] at h₁
      simp only [nat_decoded hq] at h₂
      simp [hi, hj, before_spec h₁ h₂]
    · simp [hj]
  · simp [hi]

private theorem distinct_spec {p q : Bits} {a b : ℕ × ℕ}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    arcDistinct p q = true ↔ a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  obtain ⟨hc, hd⟩ := decode_pair_fields hq
  simp [arcDistinct, nat_decoded ha, nat_decoded hb, nat_decoded hc, nat_decoded hd]

private def markedJobs (rows : Certificate) : ℕ := (rows.filter Prod.fst).length

private theorem markCount_late (rows : Certificate) :
    markCount (fun (r : Row) _ => r.1) rows = markedJobs rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    unfold markedJobs at ih ⊢
    cases hr : r.1 <;> simp [markCount, hr, ih, Nat.add_comm]

private structure Valid (i : Instance) (rows : Certificate) : Prop where
  stages : StageValid i.1
  jobs : List.Forall₂ (RowValid i.1) i.2.1 rows
  machines : rows.Pairwise RowsDisjoint
  chain : i.2.2.1.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2)
  precedes : ∀ e ∈ i.2.2.1, ArcValid rows e
  budget : markedJobs rows ≤ i.2.2.2

private theorem raw_spec {x w : Bits} {i : Instance} {rows : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rows) :
    rawCheck x w = true ↔ Valid i rows := by
  obtain ⟨hStages, hx⟩ := decode_pair_fields hx
  obtain ⟨hDue, hx⟩ := decode_pair_fields hx
  obtain ⟨hArcs, hBudget⟩ := decode_pair_fields hx
  have hl := length_markFrames_lt (P := fun row _ _ => lateMark row) (fun (r : Row) _ => r.1)
    (fun p _ a _ hp _ => by
      simp only [lateMark, bool_eq_of_decode (decode_pair_fields hp).1, List.headD_cons]) hw
    (afterFrame (afterFrame (afterFrame x)))
  simp only [rawCheck, Bool.and_eq_true, stages_spec hStages,
    zipFrames hDue hw (fun _ _ _ _ hd hr => row_spec hStages hd hr),
    pairwiseFrames_spec hw (fun _ _ _ _ hp hq => disjoint_spec hp hq),
    pairwiseFrames_spec hArcs (fun _ _ _ _ hp hq => distinct_spec hp hq),
    allFrames (Q := ArcValid rows) hArcs (fun _ _ he => arc_spec hw he),
    hl, markCount_late, nat_decoded hBudget, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt]
  exact ⟨fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩,
    fun h => ⟨⟨⟨⟨⟨h.stages, h.jobs⟩, h.machines⟩, h.chain⟩, h.precedes⟩, h.budget⟩⟩

open MultipurposeFlowShopPrecedenceMakespan (IsMPMFlowShopSchedule Prec StagesWellFormed)
open F3UnitChainsLateJobs (ChainsWellFormed)

private abbrev Job (i : Instance) := Fin i.2.1.length
private abbrev Stage (i : Instance) := Fin i.1.length
private abbrev Times (i : Instance) := Job i → Stage i → ℕ
private abbrev Machines (i : Instance) := Job i → Stage i → Fin 2

private theorem unit_disjoint (a b : ℕ) :
    Disjoint (Finset.Ico a (a + 1)) (Finset.Ico b (b + 1)) ↔ a ≠ b := by
  rw [Finset.disjoint_left]
  simp only [Finset.mem_Ico]
  constructor
  · intro h e
    subst b
    exact h (a := a) (by omega) (by omega)
  · intro h t ha hb
    exact h (by omega)

private theorem completion_le {i : Instance} {σ : Times i} {j : Job i} {t : ℕ} :
    completionTime (fun _ _ => 1) σ j ≤ t ↔ ∀ s, σ j s < t := by
  simp [completionTime, Finset.sup_le_iff]

private theorem stageValid_iff (ss : List (List ℕ)) :
    StageValid ss ↔ StagesWellFormed 2 ss ∧ ∀ s ∈ ss, s ≠ [] := by
  simp only [StageValid, StagesWellFormed, List.nodup_iff_pairwise_ne, List.pairwise_map]
  constructor
  · rintro ⟨hn, hv, hp⟩
    exact ⟨⟨hn, fun s hs => (hv s hs).2, hp⟩, fun s hs => (hv s hs).1⟩
  · rintro ⟨⟨hn, hv, hp⟩, he⟩
    exact ⟨hn, fun s hs => ⟨he s hs, hv s hs⟩, hp⟩

private theorem chain_pairwise {es : List (ℕ × ℕ)} {n : ℕ} (h : ChainsWellFormed n es) :
    es.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
  refine (List.nodup_iff_pairwise_ne.mp h.1).imp_of_mem ?_
  intro a b ha hb hab
  exact ⟨fun e => hab (h.2.2.1 a ha b hb e), fun e => hab (h.2.2.2.1 a ha b hb e)⟩

private theorem chain_of_rank {es : List (ℕ × ℕ)} {n : ℕ}
    (hp : es.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (rank : ℕ → ℕ)
    (hr : ∀ a b, (a, b) ∈ es → rank a < rank b) : ChainsWellFormed n es := by
  have hd : ∀ (π : ℕ × ℕ → ℕ), es.Pairwise (fun a b => π a ≠ π b) →
      ∀ a ∈ es, ∀ b ∈ es, π a = π b → a = b := by
    intro π hp' a ha b hb' he
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb'
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · exact False.elim ((List.pairwise_iff_getElem.mp hp' m k hm hk hlt) he)
    · rfl
    · exact False.elim ((List.pairwise_iff_getElem.mp hp' k m hk hm hgt) he.symm)
  refine ⟨List.nodup_iff_pairwise_ne.mpr (hp.imp fun h e => h.1 (congrArg Prod.fst e)),
    hb, hd Prod.fst (hp.imp And.left), hd Prod.snd (hp.imp And.right), ?_⟩
  have hs : ∀ {a b}, Relation.TransGen (fun a b => (a, b) ∈ es) a b → rank a < rank b := by
    intro a b h
    induction h with
    | single e => exact hr _ _ e
    | tail _ e ih => exact ih.trans (hr _ _ e)
  exact fun a h => (lt_irrefl (rank a)) (hs h)

private theorem count_ofFn {n : ℕ} (f : Fin n → Row) :
    markedJobs (List.ofFn f) =
      (Finset.univ.filter fun j : Fin n => (f j).1 = true).card := by
  induction n with
  | zero => simp [markedJobs]
  | succ n ih =>
    unfold markedJobs at ih ⊢
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ', ← ih]
    cases (f 0).1 <;> simp [Nat.add_comm]

private def scheduleRows (i : Instance) (σ : Times i) (a : Machines i)
    (late : Job i → Bool) : Certificate :=
  List.ofFn fun j => (late j, List.ofFn fun s => (σ j s, (a j s).val))

private theorem valid_of_schedule (i : Instance) (hw : WellFormed i)
    (σ : Times i) (a : Machines i) (hs : IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a)
    (hk : (Finset.univ.filter fun j : Job i =>
      i.2.1.get j < completionTime (fun _ _ => 1) σ j).card ≤ i.2.2.2) :
    Valid i (scheduleRows i σ a (fun j =>
      decide (i.2.1.get j < completionTime (fun _ _ => 1) σ j))) := by
  let late (j : Job i) := decide (i.2.1.get j < completionTime (fun _ _ => 1) σ j)
  have hmono (j : Job i) : StrictMono (σ j) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (List.length_pos_iff.mpr hw.1.1))
    let e : Fin (r + 1) → Stage i := Fin.cast hr.symm
    have h : StrictMono (σ j ∘ e) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro s
      have hnext : s.val + 1 < i.1.length := by have := s.isLt; omega
      exact hs.1.2.1 j ⟨s.val, by omega⟩ hnext
    intro s t hst
    simpa only [Function.comp_apply, e, Fin.cast_cast, Fin.cast_eq_self] using
      h (a := Fin.cast hr s) (b := Fin.cast hr t) hst
  have hsep (j k : Job i) (s t : Stage i) (hjk : j ≠ k) :
      (σ j s, (a j s).val) ≠ (σ k t, (a k t).val) := by
    intro h
    have he : (j, s) ≠ (k, t) := fun h' => hjk (congrArg Prod.fst h')
    have ha := Fin.ext (congrArg Prod.snd h)
    exact (unit_disjoint _ _).mp (hs.1.2.2 j s k t he ha) (congrArg Prod.fst h)
  change Valid i (scheduleRows i σ a late)
  refine ⟨(stageValid_iff _).mpr ⟨hw.1, hw.2.1⟩, ?_, ?_, chain_pairwise hw.2.2, ?_, ?_⟩
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [scheduleRows], ?_⟩
    intro j hj hj'
    simp only [scheduleRows, List.get_eq_getElem, List.getElem_ofFn, RowValid]
    refine ⟨List.forall₂_iff_get.mpr ⟨by simp, ?_⟩, ?_, ?_⟩
    · intro s h₁ h₂
      simpa only [List.get_eq_getElem, List.getElem_ofFn] using hs.1.1 ⟨j, hj⟩ ⟨s, h₁⟩
    · exact List.pairwise_ofFn.mpr fun _ _ hst => hmono ⟨j, hj⟩ hst
    · by_cases hl : late ⟨j, hj⟩ = true
      · exact Or.inl hl
      · refine Or.inr fun o ho => ?_
        obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ho
        exact (completion_le.mp (by simpa [late, not_lt] using hl)) s
  · apply List.pairwise_ofFn.mpr
    intro j k h
    unfold RowsDisjoint
    intro o ho v hv
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ho
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv
    exact hsep j k s t (ne_of_lt h)
  · intro e he
    obtain ⟨hi, hj⟩ := hw.2.2.2.1 e he
    refine ⟨by simpa [scheduleRows] using hi, by simpa [scheduleRows] using hj, ?_⟩
    simp only [scheduleRows, List.getElem_ofFn, RowBefore]
    intro o ho v hv
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ho
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv
    exact (completion_le.mp (hs.2 ⟨e.1, hi⟩ ⟨e.2, hj⟩ he t)) s
  · simpa [scheduleRows, count_ofFn, late] using hk

private theorem valid_sound (i : Instance) (rows : Certificate) (h : Valid i rows) :
    WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsLateJobsFeasible i := by
  have hlen : i.2.1.length = rows.length := h.jobs.length_eq
  let row (j : Job i) : Row := rows.get ⟨j.val, hlen ▸ j.isLt⟩
  have hv (j : Job i) : RowValid i.1 (i.2.1.get j) (row j) :=
    (List.forall₂_iff_get.mp h.jobs).2 j j.isLt (hlen ▸ j.isLt)
  let op (j : Job i) (s : Stage i) : Op :=
    (row j).2.get ⟨s.val, (hv j).1.length_eq ▸ s.isLt⟩
  have ha (j : Job i) (s : Stage i) : (op j s).2 ∈ i.1.get s :=
    (List.forall₂_iff_get.mp (hv j).1).2 s s.isLt ((hv j).1.length_eq ▸ s.isLt)
  let σ : Times i := fun j s => (op j s).1
  let a : Machines i := fun j s => ⟨(op j s).2,
    (h.stages.2.1 _ (List.get_mem _ s)).2 _ (ha j s)⟩
  have ho (j : Job i) (s : Stage i) : op j s ∈ (row j).2 := List.get_mem _ _
  have hm (j : Job i) {s t : Stage i} (hst : s < t) : σ j s < σ j t :=
    (List.pairwise_iff_get.mp (hv j).2.1) ⟨s, (hv j).1.length_eq ▸ s.isLt⟩
      ⟨t, (hv j).1.length_eq ▸ t.isLt⟩ hst
  have hd (j k : Job i) (hjk : j < k) : RowsDisjoint (row j) (row k) :=
    (List.pairwise_iff_get.mp h.machines) ⟨j, hlen ▸ j.isLt⟩ ⟨k, hlen ▸ k.isLt⟩ hjk
  have hp (j k : Job i) (he : Prec i.2.2.1 j k) (s t : Stage i) : σ j s < σ k t := by
    obtain ⟨_, _, hb⟩ := h.precedes (j.val, k.val) he
    exact hb _ (ho j s) _ (ho k t)
  have hs : IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a := by
    refine ⟨⟨ha, ?_, ?_⟩, ?_⟩
    · intro j s hnext
      exact Nat.succ_le_of_lt (hm j (t := ⟨s.val + 1, hnext⟩) (by exact Nat.lt_succ_self s.val))
    · intro j s k t hdiff he
      apply (unit_disjoint _ _).mpr
      intro ht
      have hop : op j s = op k t := Prod.ext ht (congrArg Fin.val he)
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact hd j k hjk _ (ho j s) _ (ho k t) hop
      · have hst : s ≠ t := fun e => hdiff (by subst t; rfl)
        rcases lt_or_gt_of_ne hst with hlt | hgt
        · exact (hm j hlt).ne ht
        · exact (hm j hgt).ne ht.symm
      · exact hd k j hkj _ (ho k t) _ (ho j s) hop.symm
    · exact fun j k he t => completion_le.mpr fun s => hp j k he s t
  have hstage : 0 < i.1.length := List.length_pos_iff.mpr h.stages.1
  let rank (j : ℕ) := if hj : j < i.2.1.length then σ ⟨j, hj⟩ ⟨0, hstage⟩ else 0
  have hbounds (e : ℕ × ℕ) (he : e ∈ i.2.2.1) : e.1 < i.2.1.length ∧ e.2 < i.2.1.length := by
    obtain ⟨ha, hb, _⟩ := h.precedes e he
    exact ⟨hlen ▸ ha, hlen ▸ hb⟩
  have hchains := chain_of_rank h.chain hbounds rank (fun j k he => by
    obtain ⟨hj, hk⟩ := hbounds (j, k) he
    simpa only [rank, dite_eq_left hj, dite_eq_left hk] using
      hp ⟨j, hj⟩ ⟨k, hk⟩ he ⟨0, hstage⟩ ⟨0, hstage⟩)
  refine ⟨⟨(stageValid_iff _).mp h.stages |>.1, (stageValid_iff _).mp h.stages |>.2, hchains⟩,
    ⟨σ, a, hs, ?_⟩⟩
  have he : List.ofFn row = rows := by
    apply List.ext_get
    · simpa using hlen
    · intro j hj hj'
      simp [row]
  have hcount := count_ofFn row
  rw [he] at hcount
  refine (Finset.card_le_card ?_).trans (hcount.symm.trans_le h.budget)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rcases (hv j).2.2 with hlate | hon
  · exact hlate
  · exact False.elim ((not_lt_of_ge (completion_le.mpr fun s => hon _ (ho j s))) hj)

-- Replace each occupied time by the number of occupied times strictly before it.
private theorem compress (i : Instance) (σ : Times i) (a : Machines i)
    (h : IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a) :
    ∃ τ : Times i, IsPrecedenceSchedule 2 i.1 i.2.2.1 τ a ∧
      (∀ j s, τ j s < i.2.1.length * i.1.length) ∧ (∀ j s, τ j s ≤ σ j s) := by
  let used := (Finset.univ : Finset (Job i × Stage i)).image (fun p => σ p.1 p.2)
  let rank (t : ℕ) := (used.filter fun u => u < t).card
  have hmem (j : Job i) (s : Stage i) : σ j s ∈ used :=
    Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  have hlt {u v : ℕ} (hu : u ∈ used) (h : u < v) : rank u < rank v := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.monotone_filter_right _ (fun _ _ hx => hx.trans h), ?_⟩
    intro e
    have hm : u ∈ used.filter (fun t => t < v) := Finset.mem_filter.mpr ⟨hu, h⟩
    rw [← e] at hm
    exact (lt_irrefl u) (Finset.mem_filter.mp hm).2
  have hne {u v : ℕ} (hu : u ∈ used) (hv : v ∈ used) (h : u ≠ v) : rank u ≠ rank v := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (hlt hu h).ne
    · exact (hlt hv h).ne.symm
  let τ : Times i := fun j s => rank (σ j s)
  refine ⟨τ, ⟨⟨h.1.1, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact fun j s hs => Nat.succ_le_of_lt (hlt (hmem j s) (h.1.2.1 j s hs))
  · intro j s k t hdiff he
    apply (unit_disjoint _ _).mpr
    exact hne (hmem j s) (hmem k t) ((unit_disjoint _ _).mp (h.1.2.2 j s k t hdiff he))
  · exact fun j k he t => completion_le.mpr fun s =>
      hlt (hmem j s) (completion_le.mp (h.2 j k he t) s)
  · intro j s
    have hs : (used.filter fun u => u < σ j s) ⊂ used := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro e
      have hm := hmem j s
      rw [← e] at hm
      exact (lt_irrefl _) (Finset.mem_filter.mp hm).2
    exact (Finset.card_lt_card hs).trans_le
      (by simpa [used] using (Finset.card_image_le (s := (Finset.univ :
        Finset (Job i × Stage i))) (f := fun p => σ p.1 p.2)))
  · intro j s
    have hc : (used.filter fun t => t < σ j s) ⊆ Finset.range (σ j s) :=
      fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    simpa using Finset.card_le_card hc

private theorem completion_mono {i : Instance} {σ τ : Times i} (h : ∀ j s, τ j s ≤ σ j s)
    (j : Job i) : completionTime (fun _ _ => 1) τ j ≤ completionTime (fun _ _ => 1) σ j := by
  unfold completionTime
  exact Finset.sup_mono_fun fun s _ => Nat.add_le_add_right (h j s) 1

private theorem encode_list_le {α : Type} [BitstringEncoding α] (xs : List α) (b : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ b) :
    (bitEncode xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil =>
    change 0 ≤ 0 * (2 * b + 1)
    simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private noncomputable def witnessBound : Polynomial ℕ :=
  Polynomial.C 64 * (Polynomial.X + 1) ^ 4

private theorem scheduleRows_bound {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (σ : Times i) (a : Machines i) (late : Job i → Bool)
    (hσ : ∀ j s, σ j s < i.2.1.length * i.1.length) :
    (bitEncode (scheduleRows i σ a late)).length ≤ witnessBound.eval x.length := by
  have hn := decoded_middle_list_length_le hx
  have hm := decoded_fst_list_length_le hx
  let n := x.length
  have hop (j : Job i) (s : Stage i) :
      (bitEncode (σ j s, (a j s).val)).length ≤ 2 * n ^ 2 + 2 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have ht := ((Nat.size_le (m := σ j s)).mpr Nat.lt_two_pow_self).trans (hσ j s).le
    have ha : (a j s).val.size ≤ 1 := Nat.size_le.mpr (a j s).isLt
    have hprod := Nat.mul_le_mul hn hm
    change i.2.1.length * i.1.length ≤ n * n at hprod
    nlinarith
  have hrow (j : Job i) : (bitEncode (late j, List.ofFn fun s => (σ j s, (a j s).val))).length
      ≤ 3 + n * (4 * n ^ 2 + 5) := by
    have h := encode_list_le (List.ofFn fun s => (σ j s, (a j s).val)) (2 * n ^ 2 + 2)
      (fun o ho => by obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ho; exact hop j s)
    change (delimit [late j] ++ bitEncode (List.ofFn fun s => (σ j s, (a j s).val))).length ≤ _
    simp only [List.length_ofFn, List.length_append, length_delimit, List.length_cons,
      List.length_nil] at h ⊢
    have hm' : i.1.length * (4 * n ^ 2 + 5) ≤ n * (4 * n ^ 2 + 5) :=
      Nat.mul_le_mul_right _ hm
    have eq : 2 * (2 * n ^ 2 + 2) + 1 = 4 * n ^ 2 + 5 := by omega
    rw [eq] at h
    omega
  have h := encode_list_le (scheduleRows i σ a late) (3 + n * (4 * n ^ 2 + 5))
    (fun r hr => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact hrow j)
  simp only [scheduleRows, List.length_ofFn] at h
  refine h.trans ((Nat.mul_le_mul_right _ hn).trans ?_)
  simp only [witnessBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change n * (2 * (3 + n * (4 * n ^ 2 + 5)) + 1) ≤ 64 * (n + 1) ^ 4
  nlinarith [Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]

end Helpers

/-- **MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣU_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopTwoMachinesUnitChainsLateJobs_mem_NP :
    mpmFlowShopTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨witnessBound, verify, polyVerify, fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := Instance) x with
  | none => simp [mpmFlowShopTwoMachinesUnitChainsLateJobsDec, verify, hx]
  | some i =>
    simp only [mpmFlowShopTwoMachinesUnitChainsLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, hs, hk⟩
      obtain ⟨τ, ht, hb, hle⟩ := compress i σ a hs
      have hk' : (Finset.univ.filter fun j : Job i =>
          i.2.1.get j < completionTime (fun _ _ => 1) τ j).card ≤ i.2.2.2 :=
        (Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj =>
          hj.trans_le (completion_mono hle j))).trans hk
      let late (j : Job i) := decide (i.2.1.get j < completionTime (fun _ _ => 1) τ j)
      let rows := scheduleRows i τ a late
      have hd := BitstringEncoding.bitDecode_bitEncode rows
      refine ⟨BitstringEncoding.bitEncode rows, scheduleRows_bound hx τ a late hb, ?_⟩
      simpa only [verify, hx, hd, Option.isSome_some, Bool.true_and] using
        (raw_spec hx hd).mpr (valid_of_schedule i hw τ a ht hk')
    · rintro ⟨w, -, hv⟩
      cases hd : BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hd] at hv
      | some rows =>
        have hraw : rawCheck x w = true := by simpa [verify, hx, hd] using hv
        exact valid_sound i rows ((raw_spec hx hd).mp hraw)

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs
