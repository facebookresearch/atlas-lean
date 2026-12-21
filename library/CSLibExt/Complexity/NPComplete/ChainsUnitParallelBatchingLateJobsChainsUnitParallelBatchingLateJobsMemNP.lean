/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Tauto

/-!
# NP membership for unit-time parallel batching with chains and late jobs

The theorem `chainsUnitParallelBatchingLateJobs_mem_NP` ranks occupied batches by start time.
A certificate records each job's batch rank and completion bound, using zero to mark late jobs.
A unary copy of the capacity lets the verifier check how often any batch rank occurs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs

open TardyTasksUnitChains (Task deadline Prec ImmediatePredecessor)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)

private abbrev Instance := ChainsUnitParallelBatchingLateJobsInstance

private def slot {i : Instance} (s : List ℕ) (t : Task i.1) : ℕ := s[t.val]?.getD 0

private def Fits (i : Instance) (s d : List ℕ) : Prop :=
  s.length = i.1.1.length ∧ d.length = i.1.1.length ∧
  (∀ u, s.count u ≤ i.2) ∧
  (∀ t t', Prec i.1 t t' → slot (i := i) s t < slot (i := i) s t') ∧
  (∀ t : Task i.1, let b := d[t.val]?.getD 0
    b ≤ deadline i.1 t ∧ (b = 0 ∨ slot (i := i) s t < b)) ∧
  d.count 0 ≤ i.1.2.2

private theorem count_slots {n : ℕ} (f : Fin n → ℕ) (v : ℕ) :
    (List.ofFn f).count v = (Finset.univ.filter fun t => f t = v).card := by
  rw [List.count_ofFn]

private theorem ofFn_slot {i : Instance} {s : List ℕ} (hs : s.length = i.1.1.length) :
    List.ofFn (slot (i := i) s) = s := by
  apply List.ext_getElem
  · simpa using hs.symm
  · intro j hj hj'
    simp [slot, hj']

private theorem fits_feasible {i : Instance} {s d : List ℕ} (h : Fits i s d) :
    ChainsUnitParallelBatchingLateJobsFeasible i := by
  obtain ⟨hs, hd, hcap, hp, htime, hlate⟩ := h
  refine ⟨slot (i := i) s, ?_, fun t t' he => hp t t' he, ?_⟩
  · intro u
    rw [← count_slots, ofFn_slot (i := i) hs]
    exact hcap u
  · have hsub : (Finset.univ.filter fun t : Task i.1 =>
        deadline i.1 t < slot (i := i) s t + 1) ⊆
        Finset.univ.filter (fun t : Task i.1 => slot (i := i) d t = 0) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨hb, hz | hlt⟩ := htime t
      · exact hz
      · exact False.elim (by omega)
    have hc := Finset.card_le_card hsub
    rw [← count_slots, ofFn_slot (i := i) hd] at hc
    exact hc.trans hlate

private theorem bounded_schedule {i : Instance} (h : ChainsUnitParallelBatchingLateJobsFeasible i) :
    ∃ σ : Task i.1 → ℕ, (∀ t, σ t < i.1.1.length) ∧
      (∀ u, (Finset.univ.filter fun t => σ t = u).card ≤ i.2) ∧
      (∀ t t', Prec i.1 t t' → σ t < σ t') ∧
      (Finset.univ.filter fun t => deadline i.1 t < σ t + 1).card ≤ i.1.2.2 := by
  obtain ⟨σ, hcap, hp, hl⟩ := h
  let times := Finset.univ.image σ
  let before := fun u => times.filter (· < u)
  let rank := fun t : Task i.1 => (before (σ t)).card
  have mem (t : Task i.1) : σ t ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have smaller (u v : ℕ) (hu : u ∈ times) (huv : u < v) : before u ⊂ before v := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun a ha => ?_, fun he => ?_⟩
    · obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha₁, ha₂.trans huv⟩
    · have hu' : u ∈ before v := Finset.mem_filter.mpr ⟨hu, huv⟩
      rw [← he] at hu'
      exact (lt_irrefl u) (Finset.mem_filter.mp hu').2
  have strict (a b : Task i.1) (hab : σ a < σ b) : rank a < rank b :=
    Finset.card_lt_card (smaller _ _ (mem a) hab)
  have le_start (t : Task i.1) : rank t ≤ σ t := by
    calc
      rank t ≤ (Finset.range (σ t)).card :=
        Finset.card_le_card fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ = σ t := Finset.card_range _
  refine ⟨rank, ?_, ?_, fun a b he => strict a b (hp a b he), ?_⟩
  · intro t
    have hproper : before (σ t) ⊂ times := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
      have ht : σ t ∈ before (σ t) := he.symm ▸ mem t
      exact (lt_irrefl (σ t)) (Finset.mem_filter.mp ht).2
    exact (Finset.card_lt_card hproper).trans_le
      (Finset.card_image_le.trans (by simp))
  · intro u
    by_cases hex : ∃ t, rank t = u
    · obtain ⟨t, ht⟩ := hex
      apply (Finset.card_le_card ?_).trans (hcap (σ t))
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2.trans ht.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases lt_trichotomy (σ a) (σ t) with hlt | he | hgt
      · exact False.elim ((strict a t hlt).ne ha')
      · exact he
      · exact False.elim ((strict t a hgt).ne ha'.symm)
    · rw [Finset.filter_false_of_mem fun t _ ht => hex ⟨t, ht⟩]
      simp
  · apply (Finset.card_le_card ?_).trans hl
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ht).2.trans_le (Nat.add_le_add_right (le_start t) 1)⟩

private theorem fits_certificate {i : Instance} (h : ChainsUnitParallelBatchingLateJobsFeasible i) :
    ∃ s d, Fits i s d ∧ (∀ v ∈ s, v < i.1.1.length + 1) ∧
      ∀ v ∈ d, v < i.1.1.length + 1 := by
  obtain ⟨σ, hσ, hc, hp, hl⟩ := bounded_schedule h
  let bound := fun t : Task i.1 =>
    if deadline i.1 t < σ t + 1 then 0 else σ t + 1
  have hbound (t : Task i.1) : bound t < i.1.1.length + 1 := by
    have ht := hσ t
    dsimp [bound]
    split <;> omega
  have hs (t : Task i.1) : slot (i := i) (List.ofFn σ) t = σ t := by simp [slot, t.isLt]
  have hd (t : Task i.1) : (List.ofFn bound)[t.val]?.getD 0 = bound t := by simp [t.isLt]
  refine ⟨List.ofFn σ, List.ofFn bound, ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [count_slots] using hc
  · simpa only [hs] using hp
  · intro t
    simp only [hs, hd, bound]
    split <;> omega
  · rw [count_slots]
    apply (Finset.card_le_card ?_).trans hl
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    by_contra hnot
    change (if deadline i.1 t < σ t + 1 then 0 else σ t + 1) = 0 at ht
    simp only [hnot, ↓reduceIte] at ht
    omega
  · simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using
      fun t => (hσ t).trans (Nat.lt_succ_self _)
  · simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using hbound

/-! ### Framed verifier -/

private abbrev pack (x y : Bits) : Bits := delimit x ++ y

private def natLt (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

private def equalJobs (left right : Bits → Bits) (e f : Bits) : Bool :=
  decide (decodeNat (left e) = decodeNat (right f))

private def edgePresent (edges key : Bits) : Bool :=
  anyF (fun k e => equalJobs firstFrame firstFrame k e && equalJobs afterFrame afterFrame k e)
    key edges

private def hasIntermediate (E edge : Bits) : Bool :=
  anyF (fun c next =>
    let e := firstFrame c
    equalJobs firstFrame firstFrame e next &&
      edgePresent (afterFrame c) (pack (afterFrame next) (afterFrame e))) (pack edge E) E

private def checkPair (E e f : Bits) : Bool :=
  let sameSource := equalJobs firstFrame firstFrame e f
  let sameTarget := equalJobs afterFrame afterFrame e f
  (!equalJobs afterFrame firstFrame e f || edgePresent E (pack (firstFrame e) (afterFrame f))) &&
    ((sameSource == sameTarget) || (hasIntermediate E e || hasIntermediate E f))

private def checkOrder (E : Bits) : Bool :=
  allF (fun E e => allF (fun c f => checkPair (afterFrame c) (firstFrame c) f)
    (pack e E) E) E E

private def scheduledEdges (starts edges : Bits) : Bool :=
  allF (fun s e =>
    let a := firstFrame e
    let b := afterFrame e
    frameLt a s && frameLt b s && natLt (frameAt a s) (frameAt b s)) starts edges

private def canonicalSlots : Bits → Bits :=
  blocks [] (fun b => [true, b])
    (fun last => if last = some false then delimit [true] else delimit [])

private def lateMarks : Bits → Bits :=
  blocks [] (fun _ => []) (fun last => if last.isNone then [false] else [])

private def unaryLength : Bits → Bits :=
  marks [true]

private def checkFields (D E K B S T U : Bits) : Bool :=
  (!B.isEmpty && frameLt B D && !K.isEmpty && (frameLt K D || frameCountEq K D)) &&
  (frameCountEq B U &&
    FrameCount.countCheck false (canonicalSlots S) (true :: unaryLength U)) &&
  (all2 (fun _ d t => !d.isEmpty && !natLt d t) [] D T &&
    all2 (fun _ t s => t.isEmpty || natLt s t) [] T S &&
    !frameLt K (lateMarks T)) &&
  (scheduledEdges S E && checkOrder E)

private def verifier (input : Bits × Bits) : Bool :=
  let (x, w) := input
  let jobs := firstFrame x
  let limits := afterFrame jobs
  let bounds := afterFrame w
  (bitDecode (α := Instance) x).isSome &&
    (bitDecode (α := List ℕ × List ℕ × List ℕ) w).isSome &&
    checkFields (firstFrame jobs) (firstFrame limits) (afterFrame limits) (afterFrame x)
      (firstFrame w) (firstFrame bounds) (afterFrame bounds)

private theorem polyPresent {edges key : Bits → Bits}
    (hes : IsPolyTime edges) (hk : IsPolyTime key) :
    IsPolyTime (fun x => edgePresent (edges x) (key x)) := by
  unfold edgePresent
  apply polyAnyF _ hk hes
  exact IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyIntermediate {E e : Bits → Bits} (hE : IsPolyTime E) (he : IsPolyTime e) :
    IsPolyTime (fun x => hasIntermediate (E x) (e x)) := by
  unfold hasIntermediate
  apply polyAnyF _ (polyPack he hE) hE
  have left := polyFirstFrame.comp polyFirstFrame
  exact IsPolyTime.combine Bool.and (polyNatEq (left.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame))
    (polyPresent (polyFirstFrame.comp polyAfterFrame)
      (polyPack (polyAfterFrame.comp polyAfterFrame) (left.comp polyAfterFrame)))

private theorem polyCheckPair {E e f : Bits → Bits}
    (hE : IsPolyTime E) (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime (fun x => checkPair (E x) (e x) (f x)) := by
  have ha := he.comp polyFirstFrame
  have hb := he.comp polyAfterFrame
  have hc := hf.comp polyFirstFrame
  have hd := hf.comp polyAfterFrame
  have htail := polyNatEq ha hc
  have hhead := polyNatEq hb hd
  refine IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.or (polyNotB (polyNatEq hb hc)) (polyPresent hE (polyPack ha hd))) ?_
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine (· == ·) htail hhead)
    (IsPolyTime.combine Bool.or (polyIntermediate hE he) (polyIntermediate hE hf))

private theorem polyOrder {E : Bits → Bits} (hE : IsPolyTime E) :
    IsPolyTime (fun x => checkOrder (E x)) := by
  unfold checkOrder
  refine polyAllF ?_ hE hE
  refine polyAllF ?_ (polyPack polyAfterFrame polyFirstFrame) polyFirstFrame
  exact polyCheckPair (polyFirstFrame.comp polyAfterFrame)
    (polyFirstFrame.comp polyFirstFrame) polyAfterFrame

private theorem polyScheduledEdges {s e : Bits → Bits} (hs : IsPolyTime s) (he : IsPolyTime e) :
    IsPolyTime (fun x => scheduledEdges (s x) (e x)) := by
  unfold scheduledEdges
  apply polyAllF _ hs he
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have hs := polyFirstFrame
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyFrameLt ha hs) (polyFrameLt hb hs))
    (polyNatLt (polyFrameAt ha hs) (polyFrameAt hb hs))

private theorem polyFields {D E K B S T U : Bits → Bits}
    (hd : IsPolyTime D) (he : IsPolyTime E) (hk : IsPolyTime K) (hb : IsPolyTime B)
    (hs : IsPolyTime S) (ht : IsPolyTime T) (hu : IsPolyTime U) :
    IsPolyTime (fun x => checkFields (D x) (E x) (K x) (B x) (S x) (T x) (U x)) := by
  have hparameters :=
    IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and (polyNotB (hb.comp polyIsEmpty)) (polyFrameLt hb hd))
        (polyNotB (hk.comp polyIsEmpty)))
      (IsPolyTime.combine Bool.or (polyFrameLt hk hd) (polyFrameCountEq hk hd))
  have hcapacity : IsPolyTime (fun x =>
      FrameCount.countCheck false (canonicalSlots (S x)) (true :: unaryLength (U x))) :=
    (polyPair (hs.comp (polyBlocks _ _ _))
    (polyAppend (polyConst [true]) (hu.comp (polyBlocks _ _ _)))).comp
      (FrameCount.isPolyTime_countCheck false)
  have hchecks := IsPolyTime.combine Bool.and
    (polyAll2 (P := fun _ d t => !d.isEmpty && !natLt d t)
      (IsPolyTime.combine Bool.and (polyNotB ((polyAfterFrame.comp polyFirstFrame).comp
        polyIsEmpty)) (polyNotB (polyNatLt (polyAfterFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame)))) (polyConst []) hd ht)
    (polyAll2 (P := fun _ t s => t.isEmpty || natLt s t)
      (IsPolyTime.combine Bool.or ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty)
        (polyNatLt (polyAfterFrame.comp polyAfterFrame)
          (polyAfterFrame.comp polyFirstFrame))) (polyConst []) ht hs)
  unfold checkFields
  refine IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hparameters
      (IsPolyTime.combine Bool.and (polyFrameCountEq hb hu) hcapacity))
      (IsPolyTime.combine Bool.and hchecks
        (polyNotB (polyFrameLt hk (ht.comp (polyBlocks _ _ _)))))) ?_
  exact IsPolyTime.combine Bool.and (polyScheduledEdges hs he) (polyOrder he)

private theorem polyVerifier : IsPolyTime verifier := by
  have hnat := polyDecodable_nat
  have hl := polyDecodable_list hnat
  have hinput := polyDecodable_prod
    (polyDecodable_prod hl (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hnat hnat)) hnat)) hnat
  have hcert := polyDecodable_prod hl (polyDecodable_prod hl hl)
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have hi := hx.comp polyFirstFrame
  have hr := hi.comp polyAfterFrame
  have hq := hw.comp polyAfterFrame
  have hraw := polyFields (hi.comp polyFirstFrame) (hr.comp polyFirstFrame)
    (hr.comp polyAfterFrame) (hx.comp polyAfterFrame) (hw.comp polyFirstFrame)
    (hq.comp polyFirstFrame) (hq.comp polyAfterFrame)
  apply polyFromRaw (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (hinput _ hx) (hcert _ hw)) hraw)
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = pack (bitEncode x) (bitEncode w) := rfl
  simp only [Function.comp_apply, h, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verifier]

/-! ### Correctness of the verifier -/

private theorem decode_value {x : Bits} {v : ℕ} (h : bitDecode x = some v) :
    decodeNat x = v := Option.some.inj h

private theorem edge_values {x : Bits} {e : ℕ × ℕ} (h : bitDecode x = some e) :
    decodeNat (firstFrame x) = e.1 ∧ decodeNat (afterFrame x) = e.2 := by
  have hf := decode_pair_fields h
  exact ⟨decode_value hf.1, decode_value hf.2⟩

private theorem present_iff {E : Bits} {edges : List (ℕ × ℕ)} (hE : bitDecode E = some edges)
    (key : Bits) : edgePresent E key = true ↔
      (decodeNat (firstFrame key), decodeNat (afterFrame key)) ∈ edges := by
  let pair := (decodeNat (firstFrame key), decodeNat (afterFrame key))
  unfold edgePresent
  rw [anyF_decode hE (Q := fun p => decide (pair = p))]
  · simp [List.any_eq_true, pair]
  · intro x p hx
    obtain ⟨h₁, h₂⟩ := edge_values hx
    simp [equalJobs, pair, Prod.ext_iff, Bool.decide_and, h₁, h₂]

private def Cover (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Prop :=
  ¬ ∃ f ∈ E, e.1 = f.1 ∧ (f.2, e.2) ∈ E

private theorem intermediate_false {E x : Bits} {edges : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hE : bitDecode E = some edges) (hx : bitDecode x = some e) :
    hasIntermediate E x = false ↔ Cover edges e := by
  classical
  have hv := edge_values hx
  unfold hasIntermediate
  rw [anyF_decode hE (Q := fun f => decide (e.1 = f.1 ∧ (f.2, e.2) ∈ edges))]
  · rw [← Bool.not_eq_true]
    simp [List.any_eq_true, Cover]
  · intro y f hy
    have hf := edge_values hy
    apply Bool.eq_iff_iff.mpr
    simp [firstFrame_delimit, afterFrame_delimit, present_iff hE, equalJobs, hv, hf]

private def OrderPairs (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E,
    (e.2 = f.1 → (e.1, f.2) ∈ E) ∧
    (Cover E e → Cover E f → (e.1 = f.1 ↔ e.2 = f.2))

private theorem order_iff {E : Bits} {edges : List (ℕ × ℕ)} (hE : bitDecode E = some edges) :
    checkOrder E = true ↔ OrderPairs edges := by
  classical
  unfold checkOrder OrderPairs
  rw [allF_decode hE (Q := fun e => decide (∀ f ∈ edges,
    (e.2 = f.1 → (e.1, f.2) ∈ edges) ∧
    (Cover edges e → Cover edges f → (e.1 = f.1 ↔ e.2 = f.2))))]
  · simp [List.all_eq_true]
  · intro x e hx
    apply Bool.eq_iff_iff.mpr
    rw [allF_decode hE (Q := fun f => decide (
      (e.2 = f.1 → (e.1, f.2) ∈ edges) ∧
      (Cover edges e → Cover edges f → (e.1 = f.1 ↔ e.2 = f.2))))]
    · simp only [List.all_eq_true, decide_eq_true_eq]
    · intro y f hy
      obtain ⟨he₁, he₂⟩ := edge_values hx
      obtain ⟨hf₁, hf₂⟩ := edge_values hy
      apply Bool.eq_iff_iff.mpr
      have hmid {z : Bits} {p : ℕ × ℕ} (hz : bitDecode z = some p) :
          hasIntermediate E z = true ↔ ¬ Cover edges p := by
        rw [← Bool.not_eq_false, intermediate_false hE hz]
      simp only [firstFrame_delimit, afterFrame_delimit, checkPair, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, present_iff hE, equalJobs,
        decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
        he₁, he₂, hf₁, hf₂, hmid hx, hmid hy]
      tauto

private theorem cover_iff {i : Instance}
    (hends : ∀ e ∈ i.1.2.1, e.1 < i.1.1.length ∧ e.2 < i.1.1.length)
    {a b : Task i.1} (hab : Prec i.1 a b) :
    Cover i.1.2.1 (a.val, b.val) ↔ ImmediatePredecessor i.1 a b := by
  simp only [Cover, ImmediatePredecessor, hab, true_and]
  constructor
  · intro hc c ⟨hac, hcb⟩
    exact hc ⟨(a.val, c.val), hac, rfl, hcb⟩
  · rintro hc ⟨⟨u, v⟩, huv, h, hv⟩
    change a.val = u at h
    subst u
    exact hc ⟨v, (hends _ huv).2⟩ ⟨huv, hv⟩

private theorem order_correct {i : Instance} {s : List ℕ}
    (hends : ∀ e ∈ i.1.2.1, e.1 < i.1.1.length ∧ e.2 < i.1.1.length)
    (hs : ∀ t t', Prec i.1 t t' → slot (i := i) s t < slot (i := i) s t') :
    OrderPairs i.1.2.1 ↔ IsStrictOrder (Task i.1) (Prec i.1) ∧
      (∀ t a b, ImmediatePredecessor i.1 a t → ImmediatePredecessor i.1 b t → a = b) ∧
        ∀ t a b, ImmediatePredecessor i.1 t a → ImmediatePredecessor i.1 t b → a = b := by
  constructor
  · intro h
    refine ⟨{ irrefl := fun a e => (lt_irrefl _) (hs a a e), trans := ?_ }, ?_, ?_⟩
    · intro a b c e f
      exact (h _ e _ f).1 rfl
    · intro t a b ha hb
      exact Fin.ext (((h _ ha.1 _ hb.1).2 ((cover_iff (i := i) hends ha.1).mpr ha)
        ((cover_iff (i := i) hends hb.1).mpr hb)).mpr rfl)
    · intro t a b ha hb
      exact Fin.ext (((h _ ha.1 _ hb.1).2 ((cover_iff (i := i) hends ha.1).mpr ha)
        ((cover_iff (i := i) hends hb.1).mpr hb)).mp rfl)
  · rintro ⟨ho, hin, hout⟩ ⟨a, b⟩ he ⟨c, d⟩ hf
    let u : Task i.1 := ⟨a, (hends _ he).1⟩
    let v : Task i.1 := ⟨b, (hends _ he).2⟩
    let z : Task i.1 := ⟨c, (hends _ hf).1⟩
    let w : Task i.1 := ⟨d, (hends _ hf).2⟩
    have huv : Prec i.1 u v := he
    have hzw : Prec i.1 z w := hf
    refine ⟨fun e => ?_, fun h₁ h₂ => ?_⟩
    · have h : v = z := Fin.ext e
      exact ho.trans u v w huv (h.symm ▸ hzw)
    · have h₁ := (cover_iff (i := i) hends huv).mp h₁
      have h₂ := (cover_iff (i := i) hends hzw).mp h₂
      constructor
      · intro e
        have h : u = z := Fin.ext e
        exact congrArg Fin.val (hout u v w h₁ (h.symm ▸ h₂))
      · intro e
        have h : v = w := Fin.ext e
        exact congrArg Fin.val (hin v u z h₁ (h.symm ▸ h₂))

private theorem edge_check_iff {E S : Bits} {i : Instance} {s : List ℕ}
    (he : bitDecode E = some i.1.2.1) (hs : bitDecode S = some s)
    (hlen : s.length = i.1.1.length) :
    scheduledEdges S E = true ↔
      (∀ e ∈ i.1.2.1, e.1 < i.1.1.length ∧ e.2 < i.1.1.length) ∧
      (∀ t t', Prec i.1 t t' → slot (i := i) s t < slot (i := i) s t') := by
  unfold scheduledEdges
  rw [allF_decode he (Q := fun e => decide
    (e.1 < s.length ∧ e.2 < s.length ∧ s[e.1]?.getD 0 < s[e.2]?.getD 0))]
  · simp only [List.all_eq_true, decide_eq_true_eq, hlen]
    constructor
    · intro h
      exact ⟨fun e he => ⟨(h e he).1, (h e he).2.1⟩, fun a b hab => (h _ hab).2.2⟩
    · rintro ⟨hb, hp⟩ e he
      obtain ⟨ha, hb⟩ := hb e he
      exact ⟨ha, hb, hp ⟨e.1, ha⟩ ⟨e.2, hb⟩ he⟩
  · intro x e hx
    obtain ⟨ha, hb⟩ := edge_values hx
    apply Bool.eq_iff_iff.mpr
    dsimp only
    rw [frameLt_decode hs, frameLt_decode hs]
    by_cases h₁ : e.1 < s.length
    · by_cases h₂ : e.2 < s.length
      · have ha' : decodeNat (firstFrame x) < s.length := ha.symm ▸ h₁
        have hb' : decodeNat (afterFrame x) < s.length := hb.symm ▸ h₂
        have h₁' := decode_value (frameAt_decode hs ha')
        have h₂' := decode_value (frameAt_decode hs hb')
        simp [natLt, h₁', h₂', ha, hb, h₁, h₂]
      · simp [ha, hb, h₁, h₂]
    · simp [ha, hb, h₁]

private theorem canonical_slots_eq {S : Bits} {s : List ℕ} (h : bitDecode S = some s) :
    canonicalSlots S = bitEncode s := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp, encode_decoded_nat_blocks]
  clear h hp
  have frame (p : Bits) : p.flatMap (fun b => [true, b]) ++
      (if p.getLast? = some false then delimit [true] else delimit []) =
      delimit (normalizeNat p) := by
    unfold normalizeNat
    split
    · exact (FrameMap.delimit_append p [true]).symm
    · simpa only [List.append_nil] using (FrameMap.delimit_append p []).symm
  induction ps with
  | nil => simp [canonicalSlots]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, canonicalSlots, blocks_frame, List.nil_append]
    rw [frame]
    exact congrArg (delimit (normalizeNat p) ++ ·) ih

private theorem unary_length {U : Bits} {u : List ℕ} (h : bitDecode U = some u) :
    (unaryLength U).length = u.length := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp, unaryLength, marks_frames]
  simp

private theorem count_capacity {S U : Bits} {s u : List ℕ} (hs : bitDecode S = some s)
    (hu : bitDecode U = some u) :
    FrameCount.countCheck false (canonicalSlots S) (true :: unaryLength U) = true ↔
      ∀ v, s.count v ≤ u.length := by
  rw [canonical_slots_eq hs]
  change (match undelimitBlocks ((s.map bitEncode).map delimit).flatten with
    | none => false
    | some ps => ps.all fun p => decide ((true :: unaryLength U).length ≤ ps.count p) ==
      false) = true ↔ _
  have hinj : Function.Injective (bitEncode (α := ℕ)) :=
    fun _ _ h => Option.some.inj (by
      simpa only [bitDecode_bitEncode] using congrArg (bitDecode (α := ℕ)) h)
  simp only [undelimitBlocks_flatten_delimit, List.all_eq_true, List.forall_mem_map,
    beq_iff_eq, decide_eq_false_iff_not, List.length_cons, unary_length hu,
    List.count_map_of_injective _ _ hinj, not_le, Nat.lt_succ_iff]
  constructor
  · intro h v
    by_cases hv : v ∈ s
    · exact h v hv
    · rw [List.count_eq_zero_of_not_mem hv]
      exact Nat.zero_le _
  · exact fun h v _ => h v

private theorem marks_late_frames (ps : List Bits) :
    lateMarks ((ps.map delimit).flatten) = List.replicate ((ps.map decodeNat).count 0) false := by
  induction ps with
  | nil => simp [lateMarks]
  | cons p ps ih =>
    have he : p.flatMap (fun _ => ([] : Bits)) = [] := by induction p <;> simp_all
    simp only [List.map_cons, List.flatten_cons, lateMarks, blocks_frame, he,
      List.append_nil, List.nil_append] at ih ⊢
    rw [ih]
    cases p with
    | nil =>
      have hz : decodeNat [] = 0 := (decodeNat_eq_zero_iff _).mpr rfl
      simp [hz, List.replicate_succ]
    | cons b p =>
      have hn : decodeNat (b :: p) ≠ 0 := by simp [decodeNat_eq_zero_iff]
      simp [hn]

private theorem late_decode {T : Bits} {t : List ℕ} (ht : bitDecode T = some t) :
    bitDecode (α := List ℕ) (lateMarks T) = some (List.replicate (t.count 0) 0) := by
  rw [decode_list_nat] at ht
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp ht
  rw [blocks_decode_sound hp, marks_late_frames]
  have same (n : ℕ) : List.replicate n false = bitEncode (List.replicate n (0 : ℕ)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ, ih]
      rfl
  rw [same, bitDecode_bitEncode]

private theorem zip_check_iff {A B : Bits} {a b : List ℕ}
    (ha : bitDecode A = some a) (hb : bitDecode B = some b)
    {P : Bits → Bits → Bool} (Q : ℕ → ℕ → Prop)
    (hP : ∀ x y v w, bitDecode x = some v → bitDecode y = some w →
      (P x y = true ↔ Q v w)) :
    all2 (fun _ => P) [] A B = true ↔ a.length = b.length ∧
      ∀ j : Fin a.length, Q a[j.val] (b[j.val]?.getD 0) := by
  classical
  rw [all2_decode ha hb (Q := fun v w => decide (Q v w))]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine and_congr_right fun hlen => ?_
    rw [List.forall_mem_iff_getElem]
    have hz : (a.zip b).length = a.length := by simp [List.length_zip, hlen]
    constructor
    · intro h j
      have hj : j.val < b.length := hlen ▸ j.isLt
      have hh := h j.val (hz.symm ▸ j.isLt)
      simpa only [List.getElem_zip, Prod.fst, Prod.snd, List.getElem?_eq_getElem hj,
        Option.getD_some] using hh
    · intro h j hj
      have ha' : j < a.length := hz ▸ hj
      have hb' : j < b.length := hlen ▸ ha'
      simpa only [List.getElem_zip, Prod.fst, Prod.snd, List.getElem?_eq_getElem hb',
        Option.getD_some] using h ⟨j, ha'⟩
  · intro x y v w hx hy
    exact Bool.eq_iff_iff.mpr ((hP x y v w hx hy).trans decide_eq_true_iff.symm)

private theorem deadline_checks {D T : Bits} {ds t : List ℕ}
    (hd : bitDecode D = some ds) (ht : bitDecode T = some t) :
    all2 (fun _ d b => !d.isEmpty && !natLt d b) [] D T = true ↔ ds.length = t.length ∧
      (∀ d ∈ ds, 0 < d) ∧ ∀ j : Fin ds.length, t[j.val]?.getD 0 ≤ ds[j.val] := by
  rw [zip_check_iff hd ht (fun d b => 0 < d ∧ b ≤ d)]
  · simp [forall_and, List.forall_mem_iff_getElem, Fin.forall_iff]
  · intro x y d t hx hy
    have hzero : x.isEmpty = true ↔ d = 0 := by
      simp [← decode_value hx, decodeNat_eq_zero_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, natLt,
      decide_eq_true_eq, decode_value hx, decode_value hy, hzero, Nat.pos_iff_ne_zero, not_lt]

private theorem time_checks {T S : Bits} {t s : List ℕ}
    (ht : bitDecode T = some t) (hs : bitDecode S = some s) :
    all2 (fun _ b a => b.isEmpty || natLt a b) [] T S = true ↔ t.length = s.length ∧
      ∀ j : Fin t.length, t[j.val] = 0 ∨ s[j.val]?.getD 0 < t[j.val] := by
  apply zip_check_iff ht hs (fun b a => b = 0 ∨ a < b)
  intro x y b a hx hy
  have hzero : x.isEmpty = true ↔ b = 0 := by
    simp [← decode_value hx, decodeNat_eq_zero_iff]
  simp only [Bool.or_eq_true, natLt, decide_eq_true_eq, decode_value hx, decode_value hy, hzero]

private theorem fields_correct {D E K B S T U : Bits} {i : Instance} {s t u : List ℕ}
    (hd : bitDecode D = some i.1.1) (he : bitDecode E = some i.1.2.1)
    (hk : bitDecode K = some i.1.2.2) (hb : bitDecode B = some i.2)
    (hs : bitDecode S = some s) (ht : bitDecode T = some t) (hu : bitDecode U = some u) :
    checkFields D E K B S T U = true ↔
      WellFormed i ∧ Fits i s t ∧ u.length = i.2 := by
  have positive {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
      (!x.isEmpty) = true ↔ 0 < n := by
    simp [← decode_value h, decodeNat_eq_zero_iff, Nat.pos_iff_ne_zero]
  have hlate : (!frameLt K (lateMarks T)) = true ↔ t.count 0 ≤ i.1.2.2 := by
    rw [frameLt_decode (late_decode ht)]
    simp [decode_value hk]
  have hK : (frameLt K D || frameCountEq K D) = true ↔ i.1.2.2 ≤ i.1.1.length := by
    simp only [frameLt_decode hd, frameCountEq_decode hd, Bool.or_eq_true,
      decide_eq_true_eq, decode_value hk]
    omega
  have hB : frameLt B D = true ↔ i.2 < i.1.1.length := by simp [frameLt_decode hd, decode_value hb]
  simp only [checkFields, Bool.and_eq_true, positive hb, positive hk, hK, hB,
    decode_value hb, decide_eq_true_eq, frameCountEq_decode hu, count_capacity hs hu,
    deadline_checks hd ht, time_checks ht hs, hlate, order_iff he]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hb₀, hb₁⟩, hk₀⟩, hk₁⟩, ⟨hu, hcap⟩⟩,
      ⟨⟨⟨hlen, hd₀, hbound⟩, htlen, htime⟩, hl⟩⟩, ⟨hedges, ho⟩⟩
    have hslen := htlen.symm.trans hlen.symm
    obtain ⟨hends, hprec⟩ := (edge_check_iff (i := i) he hs hslen).mp hedges
    have horder := (order_correct (i := i) hends hprec).mp ho
    refine ⟨⟨⟨hd₀, hk₀, hk₁, hends, horder⟩, hb₀, hb₁⟩,
      ⟨hslen, hlen.symm, fun v => hu ▸ hcap v, hprec, ?_, hl⟩, hu⟩
    intro j
    have hj : j.val < t.length := hlen ▸ j.isLt
    refine ⟨hbound j, ?_⟩
    simpa only [List.getElem?_eq_getElem hj, Option.getD_some, slot] using
      htime ⟨j.val, hj⟩
  · rintro ⟨⟨⟨hd₀, hk₀, hk₁, hends, ho⟩, hb₀, hb₁⟩,
      ⟨hslen, htlen, hcap, hprec, hbnd, hl⟩, hu⟩
    refine ⟨⟨⟨⟨⟨⟨hb₀, hb₁⟩, hk₀⟩, hk₁⟩, ⟨hu, fun v => hu.symm ▸ hcap v⟩⟩,
      ⟨⟨⟨htlen.symm, hd₀, fun j => (hbnd j).1⟩, htlen.trans hslen.symm, ?_⟩, hl⟩⟩,
      ⟨(edge_check_iff (i := i) he hs hslen).mpr ⟨hends, hprec⟩,
        (order_correct (i := i) hends hprec).mpr ho⟩⟩
    intro j
    simpa only [List.getElem?_eq_getElem j.isLt, Option.getD_some, slot] using
      (hbnd ⟨j.val, htlen ▸ j.isLt⟩).2

private theorem verifier_correct {x w : Bits} {i : Instance} {c : List ℕ × List ℕ × List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verifier (x, w) = true ↔ WellFormed i ∧ Fits i c.1 c.2.1 ∧ c.2.2.length = i.2 := by
  rcases i with ⟨⟨d, e, k⟩, b⟩
  rcases c with ⟨s, t, u⟩
  obtain ⟨hi, hb⟩ := decode_pair_fields hx
  obtain ⟨hd, hr⟩ := decode_pair_fields hi
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hs, hq⟩ := decode_pair_fields hw
  obtain ⟨ht, hu⟩ := decode_pair_fields hq
  simp only [verifier, hx, hw, Option.isSome_some, Bool.true_and]
  exact fields_correct (i := ((d, e, k), b)) hd he hk hb hs ht hu

private theorem input_size {x : Bits} {i : Instance} (h : bitDecode x = some i) :
    i.1.1.length ≤ x.length := by
  rcases i with ⟨r, b⟩
  obtain ⟨p, q, rfl, hp, _⟩ := decoded_pair_parts h
  have hr := decoded_fst_list_length_le hp
  simp only [List.length_append, length_delimit]
  omega

private theorem certificate_size {x : Bits} {i : Instance} {s t : List ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : Fits i s t)
    (hs : ∀ v ∈ s, v < i.1.1.length + 1) (ht : ∀ v ∈ t, v < i.1.1.length + 1) :
    (bitEncode (s, t, List.replicate i.2 (0 : ℕ))).length ≤ 20 * (x.length + 1) ^ 2 := by
  let m := x.length + 1
  have hn : i.1.1.length < m := Nat.lt_succ_of_le (input_size hx)
  have hlist (l : List ℕ) (hlen : l.length ≤ m) (hv : ∀ v ∈ l, v < m) :
      (bitEncode l).length ≤ 3 * m ^ 2 := by
    apply (bounded_nat_list_encode_length_le l m hlen hv).trans
    calc
      m * (2 * m + 1) ≤ m * (3 * m) := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
      _ = 3 * m ^ 2 := by simpa only [pow_two] using Nat.mul_left_comm m 3 m
  have h₁ := hlist s (hf.1 ▸ hn.le) fun v hv => (hs v hv).trans_le (by omega)
  have h₂ := hlist t (hf.2.1 ▸ hn.le) fun v hv => (ht v hv).trans_le (by omega)
  have h₃ := hlist (List.replicate i.2 0)
    (by simpa only [List.length_replicate] using (hw.2.2.trans hn).le)
    (fun v hv => by rw [List.eq_of_mem_replicate hv]; exact Nat.zero_lt_succ _)
  change (pack (bitEncode s) (pack (bitEncode t) (bitEncode (List.replicate i.2 (0 : ℕ))))).length ≤
    20 * m ^ 2
  simp only [List.length_append, length_delimit]
  have hm : 1 ≤ m ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero _))
  omega

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitParallelBatchingLateJobs_mem_NP :
    chainsUnitParallelBatchingLateJobsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verifier, polyVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [chainsUnitParallelBatchingLateJobsDec, verifier, hx]
  | some i =>
    simp only [chainsUnitParallelBatchingLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwell, hfeasible⟩
      obtain ⟨s, t, hfit, hs, ht⟩ := fits_certificate hfeasible
      let c : List ℕ × List ℕ × List ℕ := (s, t, List.replicate i.2 0)
      have hc : bitDecode (bitEncode c) = some c := bitDecode_bitEncode c
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa [c] using certificate_size hx hwell hfit hs ht
      · exact (verifier_correct hx hc).mpr ⟨hwell, hfit, List.length_replicate⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ × List ℕ × List ℕ) w with
      | none => simp [verifier, hw] at hv
      | some c =>
        obtain ⟨hwell, hfit, _⟩ := (verifier_correct hx hw).mp hv
        exact ⟨hwell, fits_feasible hfit⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs
