/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Fold
import Mathlib.Data.List.Nodup

/-!
# Serializability of database histories belongs to NP

A certificate consists of a serial history and a list of transactions containing the final
transaction and closed under reads-from in both histories. The verifier compares reads-from on
that list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (comp)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open scoped Polynomial

private abbrev Instance := SerializabilityOfDatabaseHistoriesInstance
private abbrev Op := ℕ × Bool
private abbrev History := List Op
private abbrev Cert := History × List ℕ

private def listedVars (i : Instance) : List ℕ :=
  i.2.1.flatMap fun s => s.1 ++ s.2

private def txns (i : Instance) : List ℕ := List.range (numTxns i + 2)

private theorem readsFrom_writer_mem {i : Instance} {h : History} (hh : IsHistory (numTxns i) h)
    {j t x : ℕ} (hr : ReadsFrom i h j t x) : t ∈ txns i := by
  have hm := List.mem_of_find?_eq_some hr.2
  have ht : (t, true) ∈ augment i h := (List.take_sublist _ _).mem (List.mem_reverse.mp hm)
  have ht' : t = numTxns i ∨ (t, true) ∈ h ∨ t = numTxns i + 1 := by
    simpa [augment] using ht
  simp only [txns, List.mem_range]
  rcases ht' with ht | ht | ht
  · omega
  · have := hh.2.2.1 _ ht
    omega
  · omega

private theorem readWrite_mem_listedVars {i : Instance} {t : ℕ} (ht : t < numTxns i)
    {x : ℕ} (hx : x ∈ (i.2.1.getD t ([], [])).1 ∨ x ∈ (i.2.1.getD t ([], [])).2) :
    x ∈ listedVars i := by
  rw [List.getD_eq_getElem _ _ ht] at hx
  exact List.mem_flatMap.mpr ⟨_, List.getElem_mem ht, List.mem_append.mpr hx⟩

private theorem readsFrom_unlisted {i : Instance} {h : History} (hh : IsHistory (numTxns i) h)
    {j t x : ℕ} (hx : x ∉ listedVars i) :
    ReadsFrom i h j t x ↔ j = numTxns i + 1 ∧ t = numTxns i ∧ x < i.1 := by
  have hr : x ∈ readSet i j ↔ j = numTxns i + 1 ∧ x < i.1 := by
    unfold readSet
    split
    · rename_i hj
      have hn : x ∉ (i.2.1.getD j ([], [])).1 :=
        fun hm => hx (readWrite_mem_listedVars hj (Or.inl hm))
      exact iff_of_false hn (fun h => by omega)
    · split <;> simp_all
  by_cases hj : j = numTxns i + 1
  · subst j
    let n := numTxns i
    let beforeFinal : History := (n, false) :: (n, true) :: h
    have he : augment i h = beforeFinal ++ [(n + 1, false), (n + 1, true)] := rfl
    have hn : (n + 1, false) ∉ beforeFinal := by
      simp only [beforeFinal, List.mem_cons, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false,
        false_or, not_or]
      exact ⟨by omega, fun hm => Nat.not_lt_of_ge (by omega) (hh.2.2.1 _ hm)⟩
    have hp : (augment i h).take ((augment i h).idxOf (n + 1, false)) = beforeFinal := by
      rw [he, List.idxOf_append_of_notMem hn, List.idxOf_cons_self]
      simp
    let writes (o : Op) := o.2 && decide (x ∈ writeSet i o.1)
    have hh' : h.reverse.find? writes = none := by
      apply List.find?_eq_none.mpr
      intro o ho ht
      have ht' : o.1 < numTxns i := hh.2.2.1 _ (List.mem_reverse.mp ho)
      have hm : x ∈ writeSet i o.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
      rw [writeSet, ite_eq_left ht'] at hm
      exact hx (readWrite_mem_listedVars ht' (Or.inr hm))
    unfold ReadsFrom
    rw [hp, hr]
    change (n + 1 = n + 1 ∧ x < i.1) ∧ beforeFinal.reverse.find? writes = some (t, true) ↔ _
    have hf : beforeFinal.reverse.find? writes = if x < i.1 then some (n, true) else none := by
      rw [show beforeFinal.reverse = h.reverse ++ [(n, true), (n, false)] by
        simp [beforeFinal, List.reverse_cons, List.append_assoc], List.find?_append, hh']
      by_cases hk : x < i.1 <;> simp [writes, writeSet, n, hk]
    rw [hf]
    by_cases hk : x < i.1 <;> simp [hk, eq_comm, n]
  · simp [ReadsFrom, hr, hj]

private def ClosedAgreement (i : Instance) (h : History) (live : List ℕ) : Prop :=
  numTxns i ∈ live ∧ numTxns i + 1 ∈ live ∧
  ∀ j ∈ live, ∀ t ∈ txns i, ∀ x ∈ listedVars i,
    (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x) ∧
    (ReadsFrom i i.2.2 j t x → t ∈ live)

private theorem closedAgreement_sound {i : Instance} {h : History} {live : List ℕ}
    (hi : IsHistory (numTxns i) i.2.2) (hh : IsHistory (numTxns i) h)
    (hc : ClosedAgreement i h live) :
    (∀ t, Live i i.2.2 t ↔ Live i h t) ∧
    ∀ j t x, Live i i.2.2 j → (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x) := by
  obtain ⟨hn, hf, hc⟩ := hc
  have agree {j t x : ℕ} (hj : j ∈ live) :
      (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x) ∧
      (ReadsFrom i i.2.2 j t x → t ∈ live) := by
    by_cases hx : x ∈ listedVars i
    · by_cases ht : t ∈ txns i
      · exact hc j hj t ht x hx
      · have h₁ : ¬ ReadsFrom i i.2.2 j t x := fun hr => ht (readsFrom_writer_mem hi hr)
        have h₂ : ¬ ReadsFrom i h j t x := fun hr => ht (readsFrom_writer_mem hh hr)
        simp [h₁, h₂]
    · rw [readsFrom_unlisted hi hx, readsFrom_unlisted hh hx]
      exact ⟨Iff.rfl, fun h' => h'.2.1 ▸ hn⟩
  have forward {t : ℕ} (ht : Live i i.2.2 t) : t ∈ live ∧ Live i h t := by
    induction ht with
    | refl => exact ⟨hf, .refl⟩
    | tail _ hr ih =>
      obtain ⟨x, hx⟩ := hr
      exact ⟨(agree ih.1).2 hx, ih.2.tail ⟨x, (agree ih.1).1.mp hx⟩⟩
  have backward {t : ℕ} (ht : Live i h t) : t ∈ live ∧ Live i i.2.2 t := by
    induction ht with
    | refl => exact ⟨hf, .refl⟩
    | tail _ hr ih =>
      obtain ⟨x, hx⟩ := hr
      have hy := (agree ih.1).1.mpr hx
      exact ⟨(agree ih.1).2 hy, ih.2.tail ⟨x, hy⟩⟩
  exact ⟨fun _ => ⟨fun ht => (forward ht).2, fun ht => (backward ht).2⟩,
    fun _ _ _ hj => (agree (forward hj).1).1⟩

private noncomputable def liveCertificate (i : Instance) : List ℕ :=
  open Classical in (txns i).filter fun t => decide (t = numTxns i ∨ Live i i.2.2 t)

private theorem closedAgreement_complete {i : Instance} {h : History}
    (hr : ∀ j t x, Live i i.2.2 j → (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x)) :
    ClosedAgreement i h (liveCertificate i) := by
  classical
  have hm (t : ℕ) : t ∈ liveCertificate i ↔ t ∈ txns i ∧ (t = numTxns i ∨ Live i i.2.2 t) := by
    simp [liveCertificate]
  refine ⟨(hm _).mpr ⟨by simp [txns], Or.inl rfl⟩,
    (hm _).mpr ⟨by simp [txns], Or.inr .refl⟩, ?_⟩
  intro j hj t ht x _
  rcases ((hm j).mp hj).2 with hj | hj
  · subst j
    have he : readSet i (numTxns i) = [] := by simp [readSet]
    simp [ReadsFrom, he]
  · exact ⟨hr j t x hj, fun h' => (hm t).mpr ⟨ht, Or.inr (hj.tail ⟨x, h'⟩)⟩⟩

private theorem rawHeadD {α : Type} [BitstringEncoding α] :
    PolyRaw (fun p : List α × α => p.1.headD p.2) := by
  refine ⟨fun s => if (firstFrame s).isEmpty then afterFrame s else firstFrame (firstFrame s),
    polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
      (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨l, d⟩
  cases l with
  | nil => simp [PolyRaw.encode_pair, PolyRaw.encode_nil]
  | cons a l =>
    have ne : delimit (bitEncode a) ≠ [] := by
      intro he
      simpa [length_delimit] using congrArg List.length he
    simp [PolyRaw.encode_pair, PolyRaw.encode_cons, ne]

/-- On an encoded list and index, return the entry or a fixed default in raw
polynomial time by `PolyRaw.dropTakeOne` and a head lookup. -/
public theorem rawGetD {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw (fun p : List α × ℕ => p.1.getD p.2 d) :=
  ((PolyRaw.dropTakeOne.pair (PolyRaw.const d)).comp rawHeadD).congr fun ⟨l, j⟩ => by
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
      List.getD_eq_getElem?_getD]

/-- For a raw polynomial-time list and a raw polynomial-time predicate on
the input and one entry, testing all entries takes raw polynomial time by `PolyRaw.foldl`. -/
public theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).all fun b => p (a, b)) := by
  have step := PolyRaw.boolOp Bool.and (PolyRaw.fst (α := Bool) (β := Bool)) PolyRaw.snd
  have fold := PolyRaw.foldl step (1 : ℕ[X]) (by intro c l; simp [PolyRaw.encode_bool])
  have spec (l : List Bool) (b : Bool) : l.foldl (· && ·) b = (b && l.all id) := by
    induction l generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.and_assoc]
  exact ((PolyRaw.const true).pair (PolyRaw.listMap (f := fun a b => p (a, b)) hl hp)
    |>.comp fold).congr fun a => by simp [spec, List.all_map]

private theorem rawFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).filter fun b => p (a, b)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p (a, b) then [b] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr ?_
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p (a, b) <;> simp [h, ih]

/-- Boolean equality of two raw polynomial-time natural-number outputs is
raw polynomial-time by `PolyRaw.natEq`. -/
public theorem rawEq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a == g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem rawLt {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => decide (f a < g a)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem rawNot {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : PolyRaw f) :
    PolyRaw (fun a => !f a) :=
  PolyRaw.boolOp (fun b _ => !b) hf (PolyRaw.const true)

private theorem rawContains {α : Type} [BitstringEncoding α] {l : α → List ℕ} {k : α → ℕ}
    (hl : PolyRaw l) (hk : PolyRaw k) : PolyRaw (fun a => (l a).contains (k a)) := by
  refine (rawNot (rawAll hl (rawNot (rawEq PolyRaw.snd (PolyRaw.fst.comp hk))))).congr ?_
  intro a
  have notTrue (b : Bool) : (!b) = true ↔ b ≠ true := by cases b <;> decide
  have h : ((l a).all fun b => !(b == k a)) = true ↔ k a ∉ l a := by
    simp only [List.all_eq_true, notTrue]
    exact ⟨fun hn hm => hn _ hm (beq_iff_eq.mpr rfl),
      fun hn b hb he => hn ((beq_iff_eq.mp he) ▸ hb)⟩
  apply Bool.eq_iff_iff.mpr
  change (!(l a).all (fun b => !(b == k a))) = true ↔ (l a).contains (k a) = true
  rw [notTrue, List.contains_iff_mem]
  exact (not_congr h).trans not_not

private theorem rawOpEq : PolyRaw (fun p : Op × Op => p.1 == p.2) :=
  (PolyRaw.boolOp Bool.and (rawEq (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.fst))
    (PolyRaw.boolOp (· == ·) (PolyRaw.fst.comp PolyRaw.snd) (PolyRaw.snd.comp PolyRaw.snd))).congr
      fun ⟨⟨_, _⟩, _, _⟩ => rfl

private theorem rawIndex {α : Type} [BitstringEncoding α] [BEq α]
    (he : PolyRaw (fun p : α × α => p.1 == p.2)) :
    PolyRaw (fun p : List α × α => p.1.idxOf p.2) := by
  have hq : PolyRaw (fun p : (List α × α) × (α × ℕ) => (p.2.1, p.1.2)) :=
    (PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp PolyRaw.snd)
  have hc := rawFilter (PolyRaw.fst.comp PolyRaw.zipIdx) (hq.comp he)
  have hm := PolyRaw.listMap (f := fun _ p => p.2) hc (PolyRaw.snd.comp PolyRaw.snd)
  exact ((hm.pair (PolyRaw.fst.comp PolyRaw.length)).comp rawHeadD).congr fun ⟨l, a⟩ => by
    simp [List.headD_eq_head?_getD, List.idxOf, List.findIdx_eq_getD_findIdx?,
      List.findIdx?_eq_fst_find?_zipIdx]

private theorem rawTake {α : Type} [BitstringEncoding α] :
    PolyRaw (fun p : List α × ℕ => p.1.take p.2) := by
  have hc : PolyRaw (fun p : List α × ℕ => p.1.zipIdx.filter fun q => decide (q.2 < p.2)) :=
    rawFilter (PolyRaw.fst.comp PolyRaw.zipIdx)
      (rawLt (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp PolyRaw.snd))
  have h (l : List α) (k n : ℕ) :
      ((l.zipIdx k).filter fun p => decide (p.2 < k + n)).map Prod.fst = l.take n := by
    induction l generalizing k n with
    | nil => simp
    | cons a l ih =>
      cases n with
      | zero =>
        simp only [Nat.add_zero, List.take_zero, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        exact fun p hp hp₁ =>
          (Nat.not_lt_of_ge (List.le_snd_of_mem_zipIdx hp)) (of_decide_eq_true hp₁)
      | succ n =>
        rw [show k + (n + 1) = k + 1 + n by omega]
        simp [ih, show k < k + 1 + n by omega]
  exact (PolyRaw.listMap (f := fun _ p => p.1) hc (PolyRaw.snd.comp PolyRaw.fst)).congr
    fun ⟨l, n⟩ => by simpa using h l 0 n

private theorem rawReverse {α : Type} [BitstringEncoding α] :
    PolyRaw (List.reverse : List α → List α) := by
  have len (l c : List α) :
      (bitEncode (l.foldl (fun c a => a :: c) c)).length =
        (bitEncode l).length + (bitEncode c).length := by
    induction l generalizing c with
    | nil => simp [PolyRaw.encode_nil]
    | cons a l ih => simp only [List.foldl_cons, ih, PolyRaw.encode_cons, List.length_append]; omega
  have hf := PolyRaw.foldl (PolyRaw.cons (PolyRaw.snd (α := List α) (β := α)) PolyRaw.fst)
    Polynomial.X (fun c l => by
      change (bitEncode (l.foldl (fun c a => a :: c) c)).length ≤ _
      rw [len]
      simp only [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
      omega)
  exact ((PolyRaw.nil.pair PolyRaw.id).comp hf).congr fun l => by simp

private theorem rawFst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun a => (f a).1) :=
  h.comp PolyRaw.fst

private theorem rawSnd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun a => (f a).2) :=
  h.comp PolyRaw.snd

private theorem rawNumTxns : PolyRaw (numTxns : Instance → ℕ) :=
  (rawFst PolyRaw.snd).comp PolyRaw.length

private def setCheck (i : Instance) (t x : ℕ) (write : Bool) : Bool :=
  if t < numTxns i then
    let s := i.2.1.getD t ([], [])
    (if write then s.2 else s.1).contains x
  else (t == (if write then numTxns i else numTxns i + 1)) && decide (x < i.1)

private theorem setCheck_spec (i : Instance) (t x : ℕ) (write : Bool) :
    setCheck i t x write = true ↔ x ∈ (if write then writeSet i t else readSet i t) := by
  cases write <;> by_cases h : t < numTxns i <;>
    simp [setCheck, readSet, writeSet, h]

private theorem rawSetCheck {α : Type} [BitstringEncoding α] {i : α → Instance}
    {t x : α → ℕ} {w : α → Bool} (hi : PolyRaw i) (ht : PolyRaw t) (hx : PolyRaw x)
    (hw : PolyRaw w) : PolyRaw (fun a => setCheck (i a) (t a) (x a) (w a)) := by
  have hn := hi.comp rawNumTxns
  have hs := ((rawFst (rawSnd hi)).pair ht).comp (rawGetD ([], []))
  exact (PolyRaw.ite (rawLt ht hn)
    (rawContains (PolyRaw.ite hw (rawSnd hs) (rawFst hs)) hx)
    (PolyRaw.boolOp Bool.and (rawEq ht (PolyRaw.ite hw hn (hn.comp PolyRaw.succ)))
      (rawLt hx (rawFst hi)))).congr fun _ => by simp [setCheck]

private theorem rawAugment {α : Type} [BitstringEncoding α] {i : α → Instance} {h : α → History}
    (hi : PolyRaw i) (hh : PolyRaw h) : PolyRaw (fun a => augment (i a) (h a)) := by
  have hn := hi.comp rawNumTxns
  have hf := hn.comp PolyRaw.succ
  exact PolyRaw.cons (hn.pair (.const false)) (PolyRaw.cons (hn.pair (.const true))
    (hh.append (PolyRaw.cons (hf.pair (.const false)) (PolyRaw.singleton (hf.pair (.const true))))))

private def readsFromCheck (i : Instance) (h : History) (j t x : ℕ) : Bool :=
  let a := augment i h
  let p := (a.take (a.idxOf (j, false))).reverse
  let q := p.filter fun o => o.2 && setCheck i o.1 x true
  setCheck i j x false && (q.headD (0, false) == (t, true))

private theorem readsFromCheck_spec (i : Instance) (h : History) (j t x : ℕ) :
    readsFromCheck i h j t x = true ↔ ReadsFrom i h j t x := by
  have hw (o : Op) : setCheck i o.1 x true = decide (x ∈ writeSet i o.1) :=
    Bool.eq_iff_iff.mpr (by simpa using setCheck_spec i o.1 x true)
  simp only [readsFromCheck, ReadsFrom, Bool.and_eq_true, beq_iff_eq,
    List.headD_eq_head?_getD, List.head?_filter, hw]
  rw [show setCheck i j x false = true ↔ x ∈ readSet i j from setCheck_spec i j x false]
  cases hh : ((augment i h).take ((augment i h).idxOf (j, false))).reverse.find?
    (fun o => o.2 && decide (x ∈ writeSet i o.1)) <;> simp

private theorem rawReadsFrom {α : Type} [BitstringEncoding α] {i : α → Instance}
    {h : α → History} {j t x : α → ℕ} (hi : PolyRaw i) (hh : PolyRaw h) (hj : PolyRaw j)
    (ht : PolyRaw t) (hx : PolyRaw x) :
    PolyRaw (fun a => readsFromCheck (i a) (h a) (j a) (t a) (x a)) := by
  have ha := rawAugment hi hh
  have hk := (ha.pair (hj.pair (.const false))).comp (rawIndex rawOpEq)
  have hp := ((ha.pair hk).comp rawTake).comp rawReverse
  have hq := rawFilter hp (PolyRaw.boolOp Bool.and (rawSnd PolyRaw.snd)
    (rawSetCheck (PolyRaw.fst.comp hi) (rawFst PolyRaw.snd) (PolyRaw.fst.comp hx) (.const true)))
  have hv := ((hq.pair (.const (0, false))).comp rawHeadD).pair (ht.pair (.const true))
  exact PolyRaw.boolOp Bool.and (rawSetCheck hi hj hx (.const false)) (hv.comp rawOpEq)

private def historyCheck (i : Instance) (h : History) : Bool :=
  let n := numTxns i
  h.zipIdx.all (fun p => (h.idxOf p.1 == p.2) && decide (p.1.1 < n)) &&
    (h.length == 2 * n) &&
    (List.range n).all (fun t => decide (h.idxOf (t, false) < h.idxOf (t, true)))

private theorem historyCheck_spec (i : Instance) (h : History) :
    historyCheck i h = true ↔ IsHistory (numTxns i) h := by
  have hd : (∀ p ∈ h.zipIdx, h.idxOf p.1 = p.2 ∧ p.1.1 < numTxns i) ↔
      h.Nodup ∧ ∀ o ∈ h, o.1 < numTxns i := by
    constructor
    · intro he
      constructor
      · rw [List.nodup_iff_injective_getElem]
        intro a b eq
        have ha : (h[a], a.val) ∈ h.zipIdx := by
          simp [List.mk_mem_zipIdx_iff_getElem?]
        have hb : (h[b], b.val) ∈ h.zipIdx := by
          simp [List.mk_mem_zipIdx_iff_getElem?]
        have hidx := congrArg (fun o => h.idxOf o) eq
        exact Fin.ext ((he _ ha).1.symm.trans (hidx.trans (he _ hb).1))
      · intro o ho
        have hm : (o, h.idxOf o) ∈ h.zipIdx := by
          have hlt := List.idxOf_lt_length_iff.mpr ho
          simp [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlt]
        exact (he _ hm).2
    · rintro ⟨hn, hb⟩ ⟨o, j⟩ hj
      obtain ⟨hlt, he⟩ := List.mem_zipIdx' hj
      rw [he]
      exact ⟨hn.idxOf_getElem j hlt, hb _ (List.getElem_mem hlt)⟩
  simp only [historyCheck, IsHistory, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.mem_range, hd]
  tauto

private theorem rawHistoryCheck {α : Type} [BitstringEncoding α] {i : α → Instance}
    {h : α → History} (hi : PolyRaw i) (hh : PolyRaw h) :
    PolyRaw (fun a => historyCheck (i a) (h a)) := by
  have hn := hi.comp rawNumTxns
  have hr := (rawFst (rawSnd hi)).comp PolyRaw.rangeLength
  have idx := rawIndex rawOpEq
  have hzip := rawAll (hh.comp PolyRaw.zipIdx) (PolyRaw.boolOp Bool.and
    (rawEq (((PolyRaw.fst.comp hh).pair (rawFst PolyRaw.snd)).comp idx) (rawSnd PolyRaw.snd))
    (rawLt (rawFst (rawFst PolyRaw.snd)) (PolyRaw.fst.comp hn)))
  have mul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := BinaryNatArith.natMul_raw
  have hlen := rawEq (hh.comp PolyRaw.length) (((PolyRaw.const 2).pair hn).comp mul)
  have pos (b : Bool) := ((PolyRaw.fst.comp hh).pair (PolyRaw.snd.pair (.const b))).comp idx
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hzip hlen)
    (rawAll hr (rawLt (pos false) (pos true)))

private def wellFormedCheck (i : Instance) : Bool :=
  decide (0 < numTxns i) && (listedVars i).all (fun x => decide (x < i.1)) &&
    historyCheck i i.2.2

private theorem wellFormedCheck_spec (i : Instance) : wellFormedCheck i = true ↔ WellFormed i := by
  have h : (∀ x ∈ listedVars i, x < i.1) ↔
      (∀ s ∈ i.2.1, (∀ x ∈ s.1, x < i.1) ∧ ∀ x ∈ s.2, x < i.1) := by
    simp only [listedVars, List.mem_flatMap, List.mem_append]
    constructor
    · intro hb s hs
      exact ⟨fun x hx => hb x ⟨s, hs, Or.inl hx⟩, fun x hx => hb x ⟨s, hs, Or.inr hx⟩⟩
    · rintro hb x ⟨s, hs, hx | hx⟩
      · exact (hb s hs).1 x hx
      · exact (hb s hs).2 x hx
  simp only [wellFormedCheck, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    h, historyCheck_spec]
  tauto

private theorem rawListedVars : PolyRaw (listedVars : Instance → List ℕ) :=
  PolyRaw.listFlatMap (f := fun (_ : Instance) (s : List ℕ × List ℕ) => s.1 ++ s.2)
    (rawFst PolyRaw.snd)
    ((rawFst PolyRaw.snd).append (rawSnd PolyRaw.snd))

private theorem rawWellFormedCheck : PolyRaw (wellFormedCheck : Instance → Bool) :=
  PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (rawLt (.const 0) rawNumTxns)
    (rawAll rawListedVars (rawLt PolyRaw.snd (rawFst PolyRaw.fst))))
    (rawHistoryCheck PolyRaw.id (rawSnd PolyRaw.snd))

private def serialCheck (i : Instance) (h : History) : Bool :=
  (List.range (numTxns i)).all fun t => h.idxOf (t, true) == h.idxOf (t, false) + 1

private theorem serialCheck_spec (i : Instance) (h : History) :
    serialCheck i h = true ↔ IsSerial (numTxns i) h := by
  simp [serialCheck, IsSerial]

private theorem rawSerialCheck {α : Type} [BitstringEncoding α] {i : α → Instance}
    {h : α → History} (hi : PolyRaw i) (hh : PolyRaw h) :
    PolyRaw (fun a => serialCheck (i a) (h a)) := by
  have hr := (rawFst (rawSnd hi)).comp PolyRaw.rangeLength
  have idx := rawIndex rawOpEq
  have pos (b : Bool) := ((PolyRaw.fst.comp hh).pair (PolyRaw.snd.pair (.const b))).comp idx
  exact rawAll hr (rawEq (pos true) ((pos false).comp PolyRaw.succ))

private def agreesAt (i : Instance) (h : History) (live : List ℕ) (j t x : ℕ) : Bool :=
  let a := readsFromCheck i i.2.2 j t x
  let b := readsFromCheck i h j t x
  (a == b) && (!a || live.contains t)

private def agreementCheck (i : Instance) (h : History) (live : List ℕ) : Bool :=
  live.contains (numTxns i) && live.contains (numTxns i + 1) &&
    live.all (fun j => (txns i).all fun t => (listedVars i).all (agreesAt i h live j t))

private theorem agreementCheck_spec (i : Instance) (h : History) (live : List ℕ) :
    agreementCheck i h live = true ↔ ClosedAgreement i h live := by
  have cell (j t x : ℕ) :
      agreesAt i h live j t x = true ↔
        (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x) ∧ (ReadsFrom i i.2.2 j t x → t ∈ live) := by
    simp only [agreesAt]
    rw [← readsFromCheck_spec, ← readsFromCheck_spec (i := i) (h := h)]
    cases readsFromCheck i i.2.2 j t x <;> cases readsFromCheck i h j t x <;> simp
  simp only [agreementCheck, ClosedAgreement, List.all_eq_true, Bool.and_eq_true, cell,
    List.contains_iff_mem]
  tauto

private abbrev Verification := Instance × Cert

private theorem rawAgreementCheck :
    PolyRaw (fun z : Verification => agreementCheck z.1 z.2.1 z.2.2) := by
  have n : PolyRaw (fun z : Verification => numTxns z.1) := PolyRaw.fst.comp rawNumTxns
  have live : PolyRaw (fun z : Verification => z.2.2) := rawSnd PolyRaw.snd
  have ts : PolyRaw (fun z : Verification => txns z.1) := by
    apply PolyRaw.range ((n.comp PolyRaw.succ).comp PolyRaw.succ) (Polynomial.X + 2)
    intro z
    obtain ⟨i, c⟩ := z
    have hl : numTxns i ≤ (bitEncode i).length :=
      decoded_middle_list_length_le (bitDecode_bitEncode i)
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, PolyRaw.encode_pair,
      List.length_append, length_delimit]
    change numTxns i + 1 + 1 ≤ _
    omega
  have vars : PolyRaw (fun z : Verification => listedVars z.1) := PolyRaw.fst.comp rawListedVars
  let cell (z : Verification) := agreesAt z.1 z.2.1 z.2.2
  refine PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (rawContains live n)
    (rawContains live (n.comp PolyRaw.succ)))
    (rawAll (p := fun (z, j) => (txns z.1).all fun t => (listedVars z.1).all (cell z j t)) live ?_)
  refine rawAll (p := fun ((z, j), t) => (listedVars z.1).all (cell z j t)) (PolyRaw.fst.comp ts)
    (rawAll (p := fun (((z, j), t), x) => cell z j t x)
      (PolyRaw.fst.comp (PolyRaw.fst.comp vars)) ?_)
  let R := ((Verification × ℕ) × ℕ) × ℕ
  have z : PolyRaw (fun r : R => r.1.1.1) := PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have j : PolyRaw (fun r : R => r.1.1.2) := PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have t : PolyRaw (fun r : R => r.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have a := rawReadsFrom (rawFst z) (rawSnd (rawSnd (rawFst z))) j t PolyRaw.snd
  have b := rawReadsFrom (rawFst z) (rawFst (rawSnd z)) j t PolyRaw.snd
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp (· == ·) a b)
    (PolyRaw.boolOp Bool.or (rawNot a) (rawContains (z.comp live) t))

private def verificationCheck (z : Verification) : Bool :=
  wellFormedCheck z.1 && historyCheck z.1 z.2.1 && serialCheck z.1 z.2.1 &&
    agreementCheck z.1 z.2.1 z.2.2

private theorem rawVerificationCheck : PolyRaw verificationCheck :=
  PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.fst.comp rawWellFormedCheck) (rawHistoryCheck PolyRaw.fst (rawFst PolyRaw.snd)))
    (rawSerialCheck PolyRaw.fst (rawFst PolyRaw.snd))) rawAgreementCheck

private theorem verificationCheck_spec (i : Instance) (h : History) (live : List ℕ) :
    verificationCheck (i, h, live) = true ↔ WellFormed i ∧ IsHistory (numTxns i) h ∧
      IsSerial (numTxns i) h ∧ ClosedAgreement i h live := by
  simp only [verificationCheck, Bool.and_eq_true, wellFormedCheck_spec, historyCheck_spec,
    serialCheck_spec, agreementCheck_spec]
  tauto

/-- The bitstring certificate checker for serializability of database histories. An encoded
certificate pairs a serial history with a list of transactions containing the final and initial
transactions and closed under reads-from in both histories. The histories must agree on
reads-from for every reader in the list. Malformed instances and encodings are rejected. -/
private def serializabilityOfDatabaseHistoriesVerifier (z : List Bool × List Bool) : Bool :=
  ((bitDecode (α := Verification) (delimit z.1 ++ z.2))).elim false verificationCheck

private theorem polyVerifier : IsPolyTime serializabilityOfDatabaseHistoriesVerifier := by
  have hn : PolyCanonical ℕ := polyCanonical_nat
  have h : PolyCanonical Instance := polyCanonical_prod hn (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod (polyCanonical_list hn) (polyCanonical_list hn)))
    (polyCanonical_list (polyCanonical_prod hn polyCanonical_bool)))
  have hc : PolyCanonical Cert := polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod hn polyCanonical_bool)) (polyCanonical_list hn)
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have d : PolyDecodable Instance := polyDecodable_prod dn (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn)))
    (polyDecodable_list (polyDecodable_prod dn polyDecodable_bool)))
  have dc : PolyDecodable Cert := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod dn polyDecodable_bool)) (polyDecodable_list dn)
  have hp : IsPolyTime (fun z : List Bool × List Bool => delimit z.1 ++ z.2) := by
    have u : IsPolyTime unframeBits := polyBlocks _ _ _
    refine polyEncoded
      ((polyPack (polyFirstFrame.comp u) (polyAfterFrame.comp u)).comp polyEncode) ?_
    rintro ⟨x, w⟩
    simp [PolyRaw.encode_pair, unframeBits_encode]
  exact hp.comp (PolyRaw.decodeElim (polyCanonical_prod h hc) (polyDecodable_prod d dc)
    rawVerificationCheck false)

private theorem decodeVerification {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x w : List Bool) : bitDecode (α := α × β) (delimit x ++ w) =
      (bitDecode (α := α) x).bind fun i => (bitDecode (α := β) w).map fun c => (i, c) := by
  change (match undelimit (delimit x ++ w) with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some i, some c => some (i, c)
      | _, _ => none) = _
  rw [undelimit_delimit]
  change (match bitDecode (α := α) x, bitDecode (α := β) w with
    | some i, some c => some (i, c)
    | _, _ => none) = _
  cases bitDecode (α := α) x <;> cases bitDecode (α := β) w <;> rfl

private theorem history_encoding_le (h : History) (m : ℕ)
    (hb : ∀ o ∈ h, o.1 < m) : (bitEncode h).length ≤ h.length * (4 * m + 5) := by
  induction h with
  | nil => simp [PolyRaw.encode_nil]
  | cons o h ih =>
    have hi := ih (fun o ho => hb o (List.mem_cons_of_mem _ ho))
    have ho : o.1.size ≤ m := Nat.size_le.mpr ((hb o (by simp)).trans m.lt_two_pow_self)
    simp only [PolyRaw.encode_cons, PolyRaw.encode_prod, PolyRaw.encode_bool,
      List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, List.length_cons,
      List.length_nil, Nat.add_mul, Nat.one_mul]
    omega

private noncomputable def certBound : Polynomial ℕ :=
  4 * Polynomial.X * (4 * (Polynomial.X + 2) + 5) + 1 +
    (Polynomial.X + 2) * (2 * (Polynomial.X + 2) + 1)

private theorem certificate_length {x : List Bool} {i : Instance}
    (hx : bitDecode x = some i) {h : History} (hh : IsHistory (numTxns i) h) :
    (bitEncode (h, liveCertificate i)).length ≤ certBound.eval x.length := by
  have hn : numTxns i ≤ x.length := decoded_middle_list_length_le hx
  let m := x.length + 2
  have h₁ := history_encoding_le h m fun o ho => (hh.2.2.1 o ho).trans_le (by omega)
  have hlen : h.length ≤ 2 * x.length := by rw [hh.2.1]; omega
  have h₁ := h₁.trans (Nat.mul_le_mul_right _ hlen)
  have hl : ∀ t ∈ liveCertificate i, t < m := by
    intro t ht
    have ht' : t < numTxns i + 2 := List.mem_range.mp (List.mem_of_mem_filter ht)
    omega
  have hlen : (liveCertificate i).length ≤ m := by
    unfold liveCertificate
    apply (List.length_filter_le _ _).trans
    simp only [txns, List.length_range, m]
    omega
  have h₂ := bounded_nat_list_encode_length_le _ m hlen hl
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, certBound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  change _ ≤ 4 * x.length * (4 * m + 5) + 1 + m * (2 * m + 1)
  have he : 4 * x.length * (4 * m + 5) = 2 * (2 * x.length * (4 * m + 5)) := by
    rw [show 4 * x.length = 2 * (2 * x.length) by omega, Nat.mul_assoc]
  rw [he]
  omega

/-- **SERIALIZABILITY OF DATABASE HISTORIES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem serializabilityOfDatabaseHistories_mem_NP :
    serializabilityOfDatabaseHistoriesDec ∈ Cslib.Complexity.NP := by
  refine ⟨certBound, serializabilityOfDatabaseHistoriesVerifier, polyVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [serializabilityOfDatabaseHistoriesDec, serializabilityOfDatabaseHistoriesVerifier,
      decodeVerification, hx]
  | some i =>
    simp only [serializabilityOfDatabaseHistoriesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, h, hh, hs, _, he⟩
      refine ⟨bitEncode (h, liveCertificate i), certificate_length hx hh, ?_⟩
      simp only [serializabilityOfDatabaseHistoriesVerifier, decodeVerification, hx,
        bitDecode_bitEncode, Option.bind_some, Option.map_some, Option.elim_some]
      exact (verificationCheck_spec _ _ _).mpr ⟨hw, hh, hs, closedAgreement_complete he⟩
    · rintro ⟨w, _, hv⟩
      simp only [serializabilityOfDatabaseHistoriesVerifier, decodeVerification, hx,
        Option.bind_some] at hv
      cases hc : bitDecode (α := Cert) w with
      | none => simp [hc] at hv
      | some cert =>
        obtain ⟨hw, hh, hs, he⟩ :=
          (verificationCheck_spec i cert.1 cert.2).mp (by simpa [hc] using hv)
        exact ⟨hw, cert.1, hh, hs, closedAgreement_sound hw.2.2 hh he⟩

end MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories
