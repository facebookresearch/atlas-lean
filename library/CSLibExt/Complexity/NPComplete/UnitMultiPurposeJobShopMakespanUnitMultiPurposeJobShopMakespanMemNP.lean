/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Unit multi-purpose job shop makespan belongs to NP

`unitMultiPurposeJobShopMakespan_mem_NP` uses one row per job. Strictly increasing
row labels distinguish even identical jobs. Within a row the start times increase,
and rows with different labels must use disjoint sets of time-machine pairs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Slot := ℕ × ℕ
private abbrev Row := ℕ × List Slot
private abbrev Cert := List Row
private abbrev Inst := UnitMultiPurposeJobShopInstance

private def adjacent (_ x y : Bits) : Bool :=
  x.isEmpty || y.isEmpty || decide (decodeNat (firstFrame x) < decodeNat (firstFrame y))

-- Empty payloads mark the two ends. A pair always has a nonempty encoding.
private def rising (x : Bits) : Bool :=
  all2 adjacent [] (delimit [] ++ x) (x ++ delimit [])

private theorem field {α : Type} [BitstringEncoding α] {x : Bits} {a : ℕ × α}
    (h : bitDecode x = some a) :
    decodeNat (firstFrame x) = a.1 ∧ bitDecode (afterFrame x) = some a.2 ∧ x.isEmpty = false := by
  obtain ⟨n, b⟩ := a
  have hf := decode_pair_fields h
  refine ⟨Option.some.inj hf.1, hf.2, ?_⟩
  cases x with
  | nil => contradiction
  | cons => rfl

private theorem shifted {α : Type} [BitstringEncoding α] {bs : List Bits} {as : List (ℕ × α)}
    (h : List.Forall₂ (fun b a => bitDecode b = some a) bs as) :
    (([] :: bs).zip (bs ++ [[]])).all (fun p => adjacent [] p.1 p.2) = true ↔
      as.IsChain (fun a b => a.1 < b.1) := by
  induction h with
  | nil => simp [adjacent]
  | @cons x a xs as hx hs ih =>
    cases hs with
    | nil => simp [adjacent]
    | @cons y b ys bs hy _ =>
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        List.isChain_cons_cons] at ih ⊢
      have hxy : adjacent [] x y = true ↔ a.1 < b.1 := by
        simp [adjacent, (field hx).2.2, (field hy).2.2, (field hx).1, (field hy).1]
      simp only [show ∀ z, adjacent [] [] z = true from fun _ => rfl, true_and, hxy] at ih ⊢
      rw [ih]

private theorem rising_iff {α : Type} [BitstringEncoding α] {x : Bits} {as : List (ℕ × α)}
    (h : bitDecode x = some as) :
    rising x = true ↔ StrictMono (fun j => (as.get j).1) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hs := shifted (List.mapM_eq_some_iff_forall₂.mp hm)
  rw [blocks_decode_sound hb, rising]
  have he : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by
    simp
  rw [he, show delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten
    from rfl, all2_frames]
  simp only [List.length_cons, List.length_append, List.length_nil, decide_true, Bool.true_and]
  rw [hs, List.isChain_iff_pairwise, List.pairwise_iff_get]
  exact ⟨fun h a b hab => h a b hab, fun h _ _ hab => h hab⟩

private theorem each {α : Type} [BitstringEncoding α] {x c : Bits} {as : List α}
    {p : Bits → Bits → Bool} {q : α → Prop} (h : bitDecode x = some as)
    (hp : ∀ b a, bitDecode b = some a → (p c b = true ↔ q a)) :
    allF p c x = true ↔ ∀ a ∈ as, q a := by
  classical
  rw [allF_decode (Q := fun a => decide (q a)) h (fun b a hb => by
    simpa using Bool.eq_iff_iff.mpr (by simpa using hp b a hb :
      p c b = true ↔ decide (q a) = true))]
  simp

private theorem together {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y c : Bits} {as : List α} {bs : List β} {p : Bits → Bits → Bits → Bool}
    {q : α → β → Prop} (hx : bitDecode x = some as) (hy : bitDecode y = some bs)
    (hp : ∀ u v a b, bitDecode u = some a → bitDecode v = some b →
      (p c u v = true ↔ q a b)) :
    all2 p c x y = true ↔ List.Forall₂ q as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (q a b)) hx hy (fun u v a b hu hv =>
    Bool.eq_iff_iff.mpr (by simpa using hp u v a b hu hv))]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip]
  exact and_congr_right fun _ => ⟨fun h _ _ => h _, fun h ⟨_, _⟩ => h⟩

private def legal (_ m : Bits) : Bool :=
  decide (decodeNat [] < decodeNat m) && !decide (decodeNat (bitEncode 3) < decodeNat m)

private def sameNat (m n : Bits) : Bool := decide (decodeNat m = decodeNat n)

private def slotOK (bound ms s : Bits) : Bool :=
  allF legal [] ms && anyF sameNat (afterFrame s) ms &&
    decide (decodeNat (firstFrame s) < decodeNat bound)

private def rowOK (bound job r : Bits) : Bool :=
  !job.isEmpty && rising (afterFrame r) && all2 slotOK bound job (afterFrame r)

private def apart (x y : Bits) : Bool :=
  !(sameNat (firstFrame x) (firstFrame y) && sameNat (afterFrame x) (afterFrame y))

private def separate (r s : Bits) : Bool :=
  sameNat (firstFrame r) (firstFrame s) ||
    allF (fun ys x => allF apart x ys) (afterFrame s) (afterFrame r)

private def check (x w : Bits) : Bool :=
  sameNat (firstFrame x) (bitEncode 3) && rising w &&
    all2 rowOK (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) w &&
    allF (fun rows r => allF separate r rows) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome && check q.1 q.2

private theorem polyRising {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => rising (f s) := by
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  exact polyAll2 (P := adjacent)
    (combine Bool.or (combine Bool.or (a.comp polyIsEmpty) (b.comp polyIsEmpty))
      (polyNatLt (a.comp polyFirstFrame) (b.comp polyFirstFrame)))
    (polyConst []) (polyPack (polyConst []) hf) (polyAppend hf (polyConst (delimit [])))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have v := a.comp a
  have three := polyConst (bitEncode (3 : ℕ))
  have hl : IsPolyTime fun s => legal (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (polyConst []) a) (polyNotB (polyNatLt three a))
  have ht : IsPolyTime fun s => slotOK (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyAllF hl (polyConst []) u)
      (polyAnyF (P := sameNat) (polyNatEq f a) (v.comp a) u)) (polyNatLt (v.comp f) f)
  have hr : IsPolyTime fun s => rowOK (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyNotB (u.comp polyIsEmpty)) (polyRising (v.comp a)))
      (polyAll2 ht f u (v.comp a))
  have hd : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatEq (f.comp f) u) (polyNatEq (f.comp a) v))
  have hs : IsPolyTime fun s => separate (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp f) u)
      (polyAllF (P := fun ys t => allF apart t ys) (polyAllF hd a f) v (f.comp a))
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatEq (hx.comp f) three) (polyRising hw))
    (polyAll2 hr (hx.comp v) (hx.comp u) hw))
    (polyAllF (P := fun rows r => allF separate r rows) (polyAllF hs a f) hw hw)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have n := polyDecodable_nat
  have hi : PolyDecodable Inst := polyDecodable_prod n (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_list n))) n)
  have hc : PolyDecodable Cert := polyDecodable_list (polyDecodable_prod n
    (polyDecodable_list (polyDecodable_prod n n)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck hx hw)) fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private def Valid (K : ℕ) (ms : List ℕ) (s : Slot) : Prop :=
  ((∀ m ∈ ms, 1 ≤ m ∧ m ≤ 3) ∧ s.2 ∈ ms) ∧ s.1 < K

private def Fits (K : ℕ) (job : List (List ℕ)) (r : Row) : Prop :=
  (job ≠ [] ∧ StrictMono (fun k => (r.2.get k).1)) ∧ List.Forall₂ (Valid K) job r.2

private def Good (i : Inst) (w : Cert) : Prop :=
  ((i.1 = 3 ∧ StrictMono (fun j => (w.get j).1)) ∧ List.Forall₂ (Fits i.2.2) i.2.1 w) ∧
    ∀ r ∈ w, ∀ s ∈ w, r.1 = s.1 ∨ ∀ t ∈ r.2, ∀ u ∈ s.2, t ≠ u

private theorem slot_iff {b x y : Bits} {ms : List ℕ} {s : Slot}
    (hx : bitDecode x = some ms) (hy : bitDecode y = some s) :
    slotOK b x y = true ↔ Valid (decodeNat b) ms s := by
  have hm : decodeNat (afterFrame y) = s.2 := Option.some.inj (field hy).2.1
  have hl : allF legal [] x = true ↔ ∀ m ∈ ms, 1 ≤ m ∧ m ≤ 3 := by
    refine each hx fun z m hz => ?_
    have he : decodeNat z = m := Option.some.inj hz
    simp [legal, he, show decodeNat [] = 0 from rfl, decode_encodeNat, Nat.succ_le_iff]
  unfold slotOK Valid
  rw [anyF_decode (Q := fun m => decide (s.2 = m)) hx (fun z m hz => by
    rw [sameNat, hm, show decodeNat z = m from Option.some.inj hz])]
  simp [hl, (field hy).1]

private theorem row_iff {b x y : Bits} {job : List (List ℕ)} {r : Row}
    (hx : bitDecode x = some job) (hy : bitDecode y = some r) :
    rowOK b x y = true ↔ Fits (decodeNat b) job r := by
  have hr := (field hy).2.1
  have he : x.isEmpty = true ↔ job = [] := by
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some job at hx
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    rw [blocks_decode_sound hb, ← List.length_eq_zero_iff, ← hl]
    cases bs with
    | nil => simp
    | cons c cs =>
      have hc := length_delimit c
      simp only [List.map_cons, List.flatten_cons, List.length_cons, Nat.add_one_ne_zero,
        iff_false, List.isEmpty_iff, List.append_eq_nil_iff, not_and]
      intro h
      simp [h] at hc
  have he' : (!x.isEmpty) = true ↔ job ≠ [] := by
    simp only [ne_eq, ← he]
    cases x.isEmpty <;> decide
  unfold rowOK Fits
  rw [Bool.and_eq_true, Bool.and_eq_true, he', rising_iff hr]
  exact and_congr_right fun _ => together hx hr fun _ _ _ _ => slot_iff

private theorem separate_iff {x y : Bits} {r s : Row}
    (hx : bitDecode x = some r) (hy : bitDecode y = some s) :
    separate x y = true ↔ r.1 = s.1 ∨ ∀ t ∈ r.2, ∀ u ∈ s.2, t ≠ u := by
  simp only [separate, Bool.or_eq_true, sameNat, decide_eq_true_eq, (field hx).1, (field hy).1]
  refine or_congr_right (each (field hx).2.1 fun a t ha => ?_)
  show allF apart a (afterFrame y) = true ↔ ∀ u ∈ s.2, t ≠ u
  refine each (field hy).2.1 fun b u hb => ?_
  have ht : decodeNat (afterFrame a) = t.2 := Option.some.inj (field ha).2.1
  have hu : decodeNat (afterFrame b) = u.2 := Option.some.inj (field hb).2.1
  simp [apart, sameNat, (field ha).1, (field hb).1, ht, hu, Ne, Prod.ext_iff]
  tauto

private theorem verify_iff {x y : Bits} {i : Inst} {w : Cert}
    (hx : bitDecode x = some i) (hy : bitDecode y = some w) :
    verify (x, y) = true ↔ Good i w := by
  obtain ⟨hj, hk⟩ := decode_pair_fields (field hx).2.1
  have he : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  simp only [verify, hx, hy, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    sameNat, (field hx).1, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    decide_eq_true_eq, rising_iff hy, Good]
  refine and_congr (and_congr_right fun _ => together hj hy fun _ _ _ _ hu hv => ?_)
    (each hy fun _ _ hu => each hy fun _ _ hv => separate_iff hu hv)
  rw [row_iff hu hv, he]

private theorem sound {i : Inst} {w : Cert} (h : Good i w) :
    WellFormed i ∧ UnitMultiPurposeJobShopMakespanFeasible i := by
  obtain ⟨⟨⟨hm, labels⟩, rows⟩, disj⟩ := h
  let idx := Fin.cast rows.length_eq
  have fit (j : Fin i.2.1.length) : Fits i.2.2 (i.2.1.get j) (w.get (idx j)) :=
    rows.get j.isLt (idx j).isLt
  let pos (j : Fin i.2.1.length) := Fin.cast (fit j).2.length_eq
  let slot (t : Operation i) := (w.get (idx t.1)).2.get (pos t.1 t.2)
  have valid (t : Operation i) : Valid i.2.2 (eligible i t) (slot t) :=
    (fit t.1).2.get t.2.isLt (pos t.1 t.2).isLt
  refine ⟨⟨hm, ?_, ?_, ?_⟩, fun t => (slot t).2, fun t => (slot t).1,
    ⟨fun t => (valid t).1.2, ?_, ?_⟩, fun j k _ => (valid ⟨j, k⟩).2⟩
  · exact List.forall_mem_iff_get.mpr fun j => (fit j).1.1
  · refine List.forall_mem_iff_get.mpr fun j => List.forall_mem_iff_get.mpr fun k => ?_
    exact List.ne_nil_of_mem (valid ⟨j, k⟩).1.2
  · rw [hm]
    exact List.forall_mem_iff_get.mpr fun j =>
      List.forall_mem_iff_get.mpr fun k => (valid ⟨j, k⟩).1.1
  · rintro ⟨j, k⟩ ⟨l, p⟩ he ht
    rcases disj _ (List.get_mem w (idx j)) _ (List.get_mem w (idx l)) with eq | ne
    · have h₁ := labels.injective eq
      have h₂ : (idx j).val = (idx l).val := congrArg Fin.val h₁
      have hj : j = l := Fin.ext h₂
      subst l
      have hk := (fit j).1.2.injective (a₁ := pos j k) (a₂ := pos j p) ht
      have h₃ : (pos j k).val = (pos j p).val := congrArg Fin.val hk
      have : k = p := Fin.ext h₃
      rw [this]
    · exact (ne _ (List.get_mem _ (pos j k)) _ (List.get_mem _ (pos l p))
        (Prod.ext ht he)).elim
  · intro j k p hp
    exact (fit j).1.2 (show pos j k < pos j p from Fin.lt_def.mpr (by
      change k.val < p.val
      omega))

private def certificate {i : Inst} (μ σ : Operation i → ℕ) : Cert :=
  List.ofFn fun j : Fin i.2.1.length =>
    (j.val, List.ofFn fun k => (σ ⟨j, k⟩, μ ⟨j, k⟩))

private theorem times {i : Inst} {μ σ : Operation i → ℕ} (hs : IsUnitMPMSchedule i μ σ)
    (j : Fin i.2.1.length) : StrictMono (fun k => σ ⟨j, k⟩) := by
  intro k p h
  have aux (d : ℕ) (l : Fin (i.2.1.get j).length) (hl : l.val = k.val + d + 1) :
      σ ⟨j, k⟩ < σ ⟨j, l⟩ := by
    induction d generalizing l with
    | zero => exact hs.2.2 j k l hl
    | succ d ih =>
      let m : Fin (i.2.1.get j).length := ⟨k.val + d + 1, by omega⟩
      exact lt_trans (ih m rfl) (hs.2.2 j m l (by simp [m, hl, Nat.add_assoc]))
  exact aux (p.val - k.val - 1) p (by omega)

private theorem start_lt {i : Inst} {μ σ : Operation i → ℕ} (hs : IsUnitMPMSchedule i μ σ)
    (last : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + 1 ≤ i.2.2) (t : Operation i) : σ t < i.2.2 := by
  obtain ⟨j, k⟩ := t
  have hk := k.isLt
  let l : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by omega⟩
  exact lt_of_le_of_lt ((times hs j).monotone (show k ≤ l from
    Fin.le_def.mpr (show k.val ≤ (i.2.1.get j).length - 1 by omega)))
    (last j l (show (i.2.1.get j).length - 1 + 1 = (i.2.1.get j).length by omega))

private theorem complete {i : Inst} (hw : WellFormed i) {μ σ : Operation i → ℕ}
    (hs : IsUnitMPMSchedule i μ σ)
    (last : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + 1 ≤ i.2.2) : Good i (certificate μ σ) := by
  refine ⟨⟨⟨hw.1, ?_⟩, ?_⟩, ?_⟩
  · intro a b h
    change ((certificate μ σ)[a.val]).1 < ((certificate μ σ)[b.val]).1
    simp only [certificate, List.getElem_ofFn]
    exact h
  · refine List.forall₂_of_length_eq_of_get (by simp [certificate]) fun n hn hn' => ?_
    simp only [certificate, List.get_ofFn]
    let j : Fin i.2.1.length := ⟨n, hn⟩
    change Fits _ (i.2.1.get j) (j.val, List.ofFn fun k => (σ ⟨j, k⟩, μ ⟨j, k⟩))
    refine ⟨⟨hw.2.1 _ (List.get_mem _ j), ?_⟩, ?_⟩
    · intro a b h
      simp only [List.get_ofFn]
      exact times hs j (Fin.lt_def.mpr (Fin.lt_def.mp h))
    · refine List.forall₂_of_length_eq_of_get (by simp) fun m hm hm' => ?_
      let k : Fin (i.2.1.get j).length := ⟨m, hm⟩
      simp only [List.get_ofFn]
      refine ⟨⟨?_, hs.1 ⟨j, k⟩⟩, ?_⟩
      · rw [← hw.1]
        exact hw.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k)
      · exact start_lt hs last ⟨j, k⟩
  · intro r hr s hs'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hs'
    by_cases h : j.val = l.val
    · exact Or.inl h
    right
    intro t ht u hu he
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu
    exact h (congrArg (fun z : Operation i => z.1.val)
      (hs.2.1 ⟨j, k⟩ ⟨l, p⟩ (congrArg Prod.snd he) (congrArg Prod.fst he)))

private theorem len_pair {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem len_list {A : Type} [BitstringEncoding A] (l : List A) (b : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ b) :
    (bitEncode l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil =>
    change ([] : Bits).length ≤ _
    simp
  | cons a l ih =>
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    have ha := h a List.mem_cons_self
    have hl := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [List.length_append, length_delimit, List.length_cons]
    nlinarith

private theorem len_nat (k : ℕ) : (bitEncode k).length ≤ k := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem len_certificate {i : Inst} (μ σ : Operation i → ℕ) (n : ℕ)
    (hj : i.2.1.length ≤ n) (hk : ∀ j, (i.2.1.get j).length ≤ n)
    (hσ : ∀ t, (bitEncode (σ t)).length ≤ n + 1) (hμ : ∀ t, μ t ≤ 3) :
    (bitEncode (certificate μ σ)).length ≤ 64 * (n + 1) ^ 3 := by
  have h := len_list (certificate μ σ) (2 * n + 1 + n * (2 * (2 * n + 6) + 1)) (by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    have h := len_list (List.ofFn fun k => (σ ⟨j, k⟩, μ ⟨j, k⟩)) (2 * n + 6) (by
      intro e he
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      have h₁ := hσ ⟨j, k⟩
      have h₂ := len_nat (μ ⟨j, k⟩)
      have h₃ := hμ ⟨j, k⟩
      rw [len_pair]
      omega)
    rw [List.length_ofFn] at h
    have h₁ := h.trans (Nat.mul_le_mul_right _ (hk j))
    have h₂ := len_nat j.val
    have h₃ := j.isLt
    rw [len_pair]
    omega)
  rw [show (certificate μ σ).length = i.2.1.length by simp [certificate]] at h
  have h₁ := h.trans (Nat.mul_le_mul_right _ hj)
  nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

private theorem sizes {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ (∀ j, (i.2.1.get j).length ≤ x.length) ∧
      ∀ c < i.2.2, (bitEncode c).length ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  obtain ⟨q, z, rfl, hq, hz⟩ := decoded_pair_parts (a := i.2.1) (b := i.2.2) hr
  have hs := sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hq
  have hl := decoded_list_length_le hq
  have hK : Computability.decodeNat z = i.2.2 := Option.some.inj hz
  have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le z
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hK,
    BinaryNatEncoding.length_encodeNat] at hn
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, fun j => ?_, fun c hc => ?_⟩
  · have := (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length)
      (List.get_mem i.2.1 j))).trans hs
    omega
  · rw [BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size hc.le
    omega

end Helpers

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|p_ij=1|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiPurposeJobShopMakespan_mem_NP :
    unitMultiPurposeJobShopMakespanDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : BitstringEncoding.bitDecode (α := Inst) x with
  | none => simp [unitMultiPurposeJobShopMakespanDec, verify, hx]
  | some i =>
    simp only [unitMultiPurposeJobShopMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, μ, σ, hs, last⟩
      obtain ⟨hj, hk, hK⟩ := sizes hx
      refine ⟨BitstringEncoding.bitEncode (certificate μ σ), len_certificate μ σ x.length hj hk
        (fun t => hK _ (start_lt hs last t)) (fun t => ?_), ?_⟩
      · have h := hw.2.2.2 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2) _ (hs.1 t)
        rw [hw.1] at h
        exact h.2
      · exact (verify_iff hx (BitstringEncoding.bitDecode_bitEncode _)).mpr (complete hw hs last)
    · rintro ⟨w, -, hv⟩
      cases hc : BitstringEncoding.bitDecode (α := Cert) w with
      | none => simp [verify, hc] at hv
      | some c => exact sound ((verify_iff hx hc).mp hv)

end MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan
