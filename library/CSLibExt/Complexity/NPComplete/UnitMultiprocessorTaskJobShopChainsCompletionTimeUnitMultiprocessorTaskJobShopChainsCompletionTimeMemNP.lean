/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Unit multiprocessor-task job shops with chains and total completion time

`unitMultiprocessorTaskJobShopChainsCompletionTime_mem_NP` uses a table of start times,
completion bounds and a list of indices closed under taking predecessors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime

open UnitMultiPurposeJobShopMakespan (UnitMultiPurposeJobShopInstance Operation)
open UnitMultiprocessorTaskJobShopMakespan (IsUnitMPTSchedule)

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

variable {G A B : Type} [BitstringEncoding G] [BitstringEncoding A] [BitstringEncoding B]

/-- Compute on any successful decoding, allowing noncanonical binary payloads. -/
private def Reads (f : G → A) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s g, bitDecode s = some g → bitDecode (r s) = some (f g)

private def Checks (p : G → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s g, bitDecode s = some g → (r s = true ↔ p g)

private theorem rawId : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem rdId : Reads (fun g : G => g) :=
  ⟨_, rawId, fun _ _ h => h⟩

private theorem rdConst (a : A) : Reads (fun _ : G => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem rdFst {f : G → A × B} (h : Reads f) : Reads (fun s => (f s).1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s g h => (decode_pair_fields (e s g h)).1⟩

private theorem rdSnd {f : G → A × B} (h : Reads f) : Reads (fun s => (f s).2) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s g h => (decode_pair_fields (e s g h)).2⟩

private theorem rdGet {f : G → List A} {i : G → ℕ} {a : A} (h : Reads f) (k : Reads i) :
    Reads (fun s => (f s).getD (i s) a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyIte (polyFrameLt ht hr) (polyFrameAt ht hr) (polyConst (bitEncode a)), ?_⟩
  intro s g hg
  have he := e s g hg
  have hd : decodeNat (t s) = i g := Option.some.inj (d s g hg)
  dsimp only
  rw [frameLt_decode he, ← hd]
  split
  · rename_i hj
    have hl := of_decide_eq_true hj
    rw [List.getD_eq_getElem _ _ hl]
    exact frameAt_decode he hl
  · rename_i hj
    simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false
      (Bool.eq_false_iff.mpr hj)))]

private def total (x : Bits) := firstFrame (Partition.reduceToSubsetSum x)

private theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem total_eq {x : Bits} {ns : List ℕ} (h : bitDecode x = some ns) :
    bitDecode (total x) = some ns.sum := by
  simp only [total, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit]
  exact bitDecode_bitEncode ns.sum

private theorem rdSum {f : G → List ℕ} (h : Reads f) : Reads (fun s => (f s).sum) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyTotal, fun s g hg => total_eq (e s g hg)⟩

private theorem rdSucc {f : G → ℕ} (h : Reads f) : Reads (fun s => f s + 1) := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, (polyPack hr (polyConst (delimit (encodeNat 1)))).comp polyTotal, ?_⟩
  intro s g hg
  have hd : decodeNat (r s) = f g := Option.some.inj (e s g hg)
  have hx : bitDecode (α := List ℕ) (delimit (r s) ++ delimit (encodeNat 1)) =
      some [f g, 1] := by
    have hb := undelimitBlocks_flatten_delimit [r s, encodeNat 1]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hb
    simp [decode_list_nat, hb, hd]
  simpa using total_eq hx

private theorem ckLt {f i : G → ℕ} (h : Reads f) (k : Reads i) :
    Checks (fun s => f s < i s) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyNatLt hr ht, fun s g hg => ?_⟩
  have he : decodeNat (r s) = f g := Option.some.inj (e s g hg)
  have hd : decodeNat (t s) = i g := Option.some.inj (d s g hg)
  simp [he, hd]

private theorem ckEq {f i : G → ℕ} (h : Reads f) (k : Reads i) :
    Checks (fun s => f s = i s) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyNatEq hr ht, fun s g hg => ?_⟩
  have he : decodeNat (r s) = f g := Option.some.inj (e s g hg)
  have hd : decodeNat (t s) = i g := Option.some.inj (d s g hg)
  simp [he, hd]

private theorem ckLen {f : G → List A} {i : G → ℕ} (h : Reads f) (k : Reads i) :
    Checks (fun s => (f s).length = i s) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyFrameCountEq ht hr, fun s g hg => ?_⟩
  have hd : decodeNat (t s) = i g := Option.some.inj (d s g hg)
  simp [frameCountEq_decode (e s g hg), hd]

private theorem ckBound {f : G → List A} {i : G → ℕ} (k : Reads i) (h : Reads f) :
    Checks (fun s => i s < (f s).length) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyFrameLt ht hr, fun s g hg => ?_⟩
  have hd : decodeNat (t s) = i g := Option.some.inj (d s g hg)
  simp [frameLt_decode (e s g hg), hd]

variable {p q : G → Prop}

private theorem ckAnd (h : Checks p) (k : Checks q) : Checks (fun s => p s ∧ q s) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  exact ⟨_, combine Bool.and hr ht, fun s g hg => by simp [e s g hg, d s g hg]⟩

private theorem ckNot (h : Checks p) : Checks (fun s => ¬ p s) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, polyNotB hr, fun s g hg => by simp [← e s g hg]⟩

private theorem ckImp (h : Checks p) (k : Checks q) : Checks (fun s => p s → q s) := by
  simpa only [not_and, not_not] using ckNot (ckAnd h (ckNot k))

private theorem decodeDelim {s b : Bits} {g : G} {a : A} (hg : bitDecode s = some g)
    (ha : bitDecode b = some a) : bitDecode (delimit s ++ b) = some (g, a) := by
  change (match undelimit (delimit s ++ b) with
    | none => none
    | some (u, v) => match bitDecode (α := G) u, bitDecode (α := A) v with
      | some x, some y => some (x, y)
      | _, _ => none) = _
  simp [hg, ha]

private theorem ckAll {f : G → List A} {P : G → A → Prop} (h : Reads f)
    (k : Checks (fun s : G × A => P s.1 s.2)) : Checks (fun s => ∀ a ∈ f s, P s a) := by
  classical
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  have hp : IsPolyTime (fun s => t (delimit (firstFrame s) ++ afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp ht
  refine ⟨_, polyAllF (P := fun c a => t (delimit c ++ a)) hp rawId hr, ?_⟩
  intro s g hg
  rw [allF_decode (Q := fun a => decide (P g a)) (e s g hg)]
  · simp
  intro b a ha
  have hd : bitDecode (delimit s ++ b) = some (g, a) := decodeDelim hg ha
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact d _ _ hd

private theorem ckEx {f : G → List A} {P : G → A → Prop} (h : Reads f)
    (k : Checks (fun s : G × A => P s.1 s.2)) : Checks (fun s => ∃ a ∈ f s, P s a) := by
  classical
  simpa only [not_forall, not_not, exists_prop] using
    ckNot (ckAll (P := fun g a => ¬ P g a) h (ckNot k))

private abbrev Inst := UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance
private abbrev Cert := List ℕ × List ℕ × List (List ℕ)

private def valid (i : Inst) (w : Cert) : Prop :=
  i.1.1 = 2 ∧
  (∀ job ∈ i.1.2.1, 0 < job.length ∧ (∃ n ∈ w.1, job.length = n) ∧
    ∀ μ ∈ job, 0 < μ.length ∧ ∀ m ∈ μ, 0 < m ∧ m < 3) ∧
  (∀ a ∈ i.2, a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length ∧
    (∀ b ∈ i.2, (a.1 = b.1 → a.2 = b.2) ∧ (a.2 = b.2 → a.1 = b.1)) ∧
    ¬ ((w.2.2.getD a.2 []).getD 0 0 < w.2.1.getD a.1 0)) ∧
  (∀ n ∈ w.1, 0 < n → ∃ m ∈ w.1, m + 1 = n) ∧
  (∃ n ∈ w.1, i.1.2.1.length = n ∧ w.2.1.length = n) ∧
  (¬ i.1.2.2 < w.2.1.sum) ∧
  ∀ j ∈ w.1, j < i.1.2.1.length →
    ∀ k ∈ w.1, k < (i.1.2.1.getD j []).length →
      (w.2.2.getD j []).getD k 0 < w.2.1.getD j 0 ∧
      (k + 1 < (i.1.2.1.getD j []).length →
        (w.2.2.getD j []).getD k 0 < (w.2.2.getD j []).getD (k + 1) 0) ∧
      ∀ l ∈ w.1, l < i.1.2.1.length →
        ∀ r ∈ w.1, r < (i.1.2.1.getD l []).length →
          (w.2.2.getD j []).getD k 0 = (w.2.2.getD l []).getD r 0 →
          ∀ m ∈ (i.1.2.1.getD j []).getD k [],
            ∀ p ∈ (i.1.2.1.getD l []).getD r [], m = p → j = l ∧ k = r

set_option maxHeartbeats 2000000 in
-- The combinator search unfolds a long conjunction of nested quantifiers.
private theorem ckValid : Checks (fun s : Inst × Cert => valid s.1 s.2) := by
  unfold valid
  repeat' first
    | apply ckAnd
    | apply ckAll
    | apply ckEx
    | apply ckNot
    | apply ckImp
    | apply ckBound
    | apply ckLen
    | apply ckLt
    | apply ckEq
    | apply rdId
    | apply rdFst
    | apply rdSnd
    | apply rdGet
    | apply rdSum
    | apply rdSucc
    | apply rdConst

private theorem covered {xs : List ℕ}
    (h : ∀ n ∈ xs, 0 < n → ∃ m ∈ xs, m + 1 = n)
    {n : ℕ} (hn : n ∈ xs) {k : ℕ} (hk : k ≤ n) : k ∈ xs := by
  induction n with
  | zero => exact (show k = 0 by omega).symm ▸ hn
  | succ n ih =>
    by_cases he : k = n + 1
    · exact he.symm ▸ hn
    obtain ⟨m, hm, eq⟩ := h _ hn (by omega)
    exact ih (by rwa [← Nat.succ.inj eq]) (by omega)

omit [BitstringEncoding A] in
private theorem getFin (xs : List A) (j : Fin xs.length) (a : A) :
    xs.getD j.val a = xs.get j := List.getD_eq_getElem _ _ j.isLt

private theorem sumGet (xs : List ℕ) (n : ℕ) (h : xs.length = n) :
    ∑ j : Fin n, xs.getD j.val 0 = xs.sum := by
  subst n
  simp only [getFin, ← List.sum_ofFn, List.ofFn_get]

private abbrev Job (i : Inst) := Fin i.1.2.1.length
private abbrev Task (i : Inst) (j : Job i) := Fin (i.1.2.1.get j).length

private theorem sound {i : Inst} {w : Cert} (h : valid i w) :
    WellFormed i ∧ UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i := by
  obtain ⟨hm, hj, ha, hd, ⟨n, hn, he, hc⟩, hb, ht⟩ := h
  let σ : Operation i.1 → ℕ := fun t => (w.2.2.getD t.1.val []).getD t.2.val 0
  let c : Job i → ℕ := fun j => w.2.1.getD j.val 0
  have pos (j : Job i) : 0 < (i.1.2.1.get j).length :=
    (hj _ (List.get_mem _ j)).1
  let first (j : Job i) : Task i j := ⟨0, pos j⟩
  let last (j : Job i) : Task i j := ⟨(i.1.2.1.get j).length - 1, by have := pos j; omega⟩
  have memJ (j : Job i) := covered hd hn (show j.val ≤ n by rw [← he]; exact j.isLt.le)
  have memK (j : Job i) (k : Task i j) : k.val ∈ w.1 := by
    obtain ⟨m, hmem, eq⟩ := (hj _ (List.get_mem _ j)).2.1
    exact covered hd hmem (by rw [← eq]; exact k.isLt.le)
  have task (j : Job i) (k : Task i j) :=
    ht j.val (memJ j) j.isLt k.val (memK j k) (by rw [getFin]; exact k.isLt)
  have finish (j : Job i) (k : Task i j) : σ ⟨j, k⟩ < c j := (task j k).1
  have arc (j l : Job i) (a : Arc i j l) : c j ≤ σ ⟨l, first l⟩ :=
    Nat.le_of_not_lt (ha (j.val, l.val) a).2.2.2
  have inc (j l : Job i) (a : Relation.TransGen (Arc i) j l) : c j < c l := by
    induction a with
    | single e => exact lt_of_le_of_lt (arc _ _ e) (finish _ _)
    | tail _ e ih => exact lt_trans ih (lt_of_le_of_lt (arc _ _ e) (finish _ _))
  constructor
  · refine ⟨⟨hm, ?_, ?_, ?_⟩, fun a h => ⟨(ha a h).1, (ha a h).2.1⟩, ?_, ?_,
      fun j e => (Nat.lt_irrefl _) (inc j j e)⟩
    · exact fun job h => List.ne_nil_of_length_pos (hj job h).1
    · exact fun job h μ u => List.ne_nil_of_length_pos ((hj job h).2.2 μ u).1
    · intro job h μ u m v
      have := ((hj job h).2.2 μ u).2 m v
      omega
    · exact fun a h b u e => Prod.ext e (((ha a h).2.2.1 b u).1 e)
    · exact fun a h b u e => Prod.ext (((ha a h).2.2.1 b u).2 e) e
  refine ⟨σ, ⟨?_, ?_⟩, ?_, fun j => σ ⟨j, last j⟩ + 1, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨l, r⟩ hne ⟨m, hu, hv⟩ eq
    have hh := (task j k).2.2 l.val (memJ l) l.isLt r.val (memK l r)
      (by rw [getFin]; exact r.isLt) eq
    rw [getFin, getFin, getFin, getFin] at hh
    obtain ⟨ej, ek⟩ := hh m hu m hv rfl
    obtain rfl := Fin.ext ej
    obtain rfl := Fin.ext ek
    exact hne rfl
  · intro j k r e
    have hh := (task j k).2.1
    rw [getFin, ← e] at hh
    exact hh r.isLt
  · intro j l a k r _ er
    have eq : r = first l := Fin.ext er
    rw [eq]
    exact le_trans (finish j k) (arc j l a)
  · intro j k e
    have eq : last j = k := Fin.ext (by simp only [last, List.get_eq_getElem] at e ⊢; omega)
    exact congrArg (fun r => σ ⟨j, r⟩ + 1) eq
  · have hs : ∑ j, c j = w.2.1.sum := sumGet _ _ (hc.trans he.symm)
    exact (Finset.sum_le_sum (fun j _ => show σ ⟨j, last j⟩ + 1 ≤ c j from
      finish j _)).trans (hs.le.trans (Nat.le_of_not_lt hb))

private def table (i : Inst) (σ : Operation i.1 → ℕ) :=
  List.ofFn fun j : Job i => List.ofFn fun k : Task i j => σ ⟨j, k⟩

omit [BitstringEncoding A] in
private theorem readFn {n : ℕ} (f : Fin n → A) (j : Fin n) (a : A) :
    (List.ofFn f).getD j.val a = f j := by
  simp [List.getD]

private theorem readTable {i : Inst} (σ : Operation i.1 → ℕ) (j : Job i) (k : Task i j) :
    ((table i σ).getD j.val []).getD k.val 0 = σ ⟨j, k⟩ := by
  unfold table
  rw [readFn, readFn]

private theorem beforeFinish {i : Inst} {σ : Operation i.1 → ℕ} (hs : IsUnitMPTSchedule i.1 σ)
    {C : Job i → ℕ} (hc : ∀ j (k : Task i j), k.val + 1 = (i.1.2.1.get j).length →
      C j = σ ⟨j, k⟩ + 1) (j : Job i) (k : Task i j) : σ ⟨j, k⟩ < C j := by
  by_cases he : k.val + 1 = (i.1.2.1.get j).length
  · rw [hc j k he]
    exact Nat.lt_succ_self _
  let r : Task i j := ⟨k.val + 1, by omega⟩
  exact lt_trans (show σ ⟨j, k⟩ < σ ⟨j, r⟩ from hs.2 j k r rfl)
    (beforeFinish hs hc j r)
termination_by (i.1.2.1.get j).length - k.val
decreasing_by dsimp [r]; omega

private theorem complete {i : Inst} {N : ℕ} (hn : i.1.2.1.length ≤ N)
    (hl : ∀ job ∈ i.1.2.1, job.length ≤ N) (hw : WellFormed i)
    (hf : UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i) :
    ∃ (C : Job i → ℕ) (σ : Operation i.1 → ℕ),
      (∀ j, C j ≤ i.1.2.2) ∧ (∀ t, σ t ≤ i.1.2.2) ∧
      valid i (List.range (N + 1), List.ofFn C, table i σ) := by
  obtain ⟨⟨hm, hj, hu, hp⟩, ha, ht, hh, -⟩ := hw
  obtain ⟨σ, hs, harc, C, hc, hb⟩ := hf
  have hC (j : Job i) : C j ≤ i.1.2.2 :=
    (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hb
  have hσ (j : Job i) (k : Task i j) : σ ⟨j, k⟩ < C j := beforeFinish (i := i) hs hc j k
  have pos (j : Job i) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_of_ne_nil (hj _ (List.get_mem _ j))
  refine ⟨C, σ, hC, fun ⟨j, k⟩ => (hσ j k).le.trans (hC j), hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro job h
    refine ⟨List.length_pos_of_ne_nil (hj _ h),
      ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (hl job h)), rfl⟩, ?_⟩
    intro μ u
    refine ⟨List.length_pos_of_ne_nil (hu _ h _ u), ?_⟩
    intro m v
    have := hp _ h _ u _ v
    omega
  · intro a h
    obtain ⟨hj', hl'⟩ := ha a h
    refine ⟨hj', hl', fun b u => ⟨fun e => congrArg Prod.snd (ht a h b u e),
      fun e => congrArg Prod.fst (hh a h b u e)⟩, ?_⟩
    let j : Job i := ⟨a.1, hj'⟩
    let l : Job i := ⟨a.2, hl'⟩
    let k : Task i j := ⟨(i.1.2.1.get j).length - 1, by have := pos j; omega⟩
    let r : Task i l := ⟨0, pos l⟩
    have he : k.val + 1 = (i.1.2.1.get j).length := Nat.sub_add_cancel (pos j)
    change ¬ ((table i σ).getD l.val []).getD r.val 0 < (List.ofFn C).getD j.val 0
    rw [readTable, readFn, hc j k he]
    exact Nat.not_lt.mpr (harc j l h k r he rfl)
  · intro n h hn'
    rw [List.mem_range] at h
    exact ⟨n - 1, List.mem_range.mpr (by omega), by omega⟩
  · exact ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hn), rfl, List.length_ofFn⟩
  · simpa only [List.sum_ofFn, not_lt] using hb
  · intro j _ hj'
    let x : Job i := ⟨j, hj'⟩
    change ∀ k ∈ List.range (N + 1), k < (i.1.2.1.getD x.val []).length → _
    rw [getFin]
    intro k _ hk
    let y : Task i x := ⟨k, hk⟩
    have e := readTable σ x y
    have d := readFn C x 0
    dsimp only [x, y] at e d
    dsimp only
    rw [e, d]
    refine ⟨hσ x y, ?_, ?_⟩
    · intro hr
      let r : Task i x := ⟨k + 1, hr⟩
      exact (show σ ⟨x, y⟩ < σ ⟨x, r⟩ from hs.2 x y r rfl).trans_eq
        (readTable σ x r).symm
    · intro l _ hl'
      let z : Job i := ⟨l, hl'⟩
      have eg : i.1.2.1.getD l [] = i.1.2.1.get z := getFin _ z _
      rw [eg]
      intro r _ hr eq
      let u : Task i z := ⟨r, hr⟩
      have ey : (i.1.2.1.get x).getD k [] = (i.1.2.1.get x).get y := getFin _ y _
      have eu : (i.1.2.1.get z).getD r [] = (i.1.2.1.get z).get u := getFin _ u _
      rw [ey, eu]
      rintro m hm' p hp' rfl
      have same : (⟨x, y⟩ : Operation i.1) = ⟨z, u⟩ := by
        by_contra hne
        exact hs.1 _ _ hne ⟨m, hm', hp'⟩ (eq.trans (readTable σ z u))
      exact ⟨congrArg (fun t : Operation i.1 => t.1.val) same,
        congrArg (fun t : Operation i.1 => t.2.val) same⟩

private theorem inputBounds {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ (∀ job ∈ i.1.2.1, job.length ≤ x.length) ∧
      i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts hx
  obtain ⟨m, c, rfl, -, hc⟩ := decoded_pair_parts ha
  obtain ⟨js, k, rfl, hj, hk⟩ := decoded_pair_parts hc
  have he : decodeNat k = i.1.2.2 := Option.some.inj hk
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, he] at hs
  have hn := decoded_list_length_le hj
  simp only [List.length_append, length_delimit]
  refine ⟨hn.trans (by omega), ?_, hs.trans (by omega)⟩
  intro job h
  have hs' := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have hu := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) h)
  exact hu.trans (hs'.trans (by omega))

private theorem rowsBound (xs : List (List ℕ)) (b : ℕ)
    (h : ∀ row ∈ xs, (bitEncode row).length ≤ b) :
    (bitEncode xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih fun row u => h row (by simp [u])
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem short {i : Inst} {N : ℕ} (hn : i.1.2.1.length ≤ N)
    (hl : ∀ job ∈ i.1.2.1, job.length ≤ N) (hk : i.1.2.2.size ≤ N + 1)
    (C : Job i → ℕ) (σ : Operation i.1 → ℕ)
    (hc : ∀ j, C j ≤ i.1.2.2) (hs : ∀ t, σ t ≤ i.1.2.2) :
    (bitEncode (List.range (N + 1), List.ofFn C, table i σ)).length ≤ 20 * (N + 1)^3 := by
  have hr := bounded_nat_list_encode_length_le (List.range (N + 1)) (N + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have hC : (bitEncode (List.ofFn C)).length ≤ N * (2 * (N + 1) + 1) := by
    refine (list_nat_encode_length_le _ (N + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact (Nat.size_le_size (hc j)).trans hk
    · simpa using hn
  have hT : (bitEncode (table i σ)).length ≤ N * (2 * (N * (2 * (N + 1) + 1)) + 1) := by
    refine (rowsBound _ (N * (2 * (N + 1) + 1)) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro row h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      refine (list_nat_encode_length_le _ (N + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro a u
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp u
        exact (Nat.size_le_size (hs ⟨j, k⟩)).trans hk
      · rw [List.length_ofFn]
        exact hl _ (List.get_mem _ j)
    · rw [table, List.length_ofFn]
      exact hn
  change (delimit (bitEncode (List.range (N + 1))) ++
    (delimit (bitEncode (List.ofFn C)) ++ bitEncode (table i σ))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (N^3)]

private theorem verifier :
    ∃ R : Bits × Bits → Bool, IsPolyTime R ∧ ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  obtain ⟨r, hr, e⟩ := ckValid
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list
        (polyDecodable_list polyDecodable_nat))) polyDecodable_nat))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hl := polyDecodable_list polyDecodable_nat
  have hc : PolyDecodable Cert :=
    polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_list hl))
  let R := fun p : Bits × Bits => (bitDecode (α := Inst) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && r (delimit p.1 ++ p.2)
  refine ⟨R, polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    ((polyPack hx hw).comp hr)) ?_, ?_⟩
  · rintro ⟨x, w⟩
    have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [h, R, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  intro x w
  cases dx : bitDecode (α := Inst) x with
  | none => simp [R, dx]
  | some i =>
    cases dw : bitDecode (α := Cert) w with
    | none => simp [R, dw]
    | some c =>
      have hd : bitDecode (delimit x ++ w) = some (i, c) := decodeDelim dx dw
      simp [R, dx, dw, e _ _ hd]

end Helpers

open MetaMathlibExt.BitstringEncoding

/-- **MULTIPROCESSOR-TASK JOB SHOP `JMPT2|chains;p_ij=1|ΣC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiprocessorTaskJobShopChainsCompletionTime_mem_NP :
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨R, hr, e⟩ := verifier
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1)^3, R, hr, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, e]
  cases hx : bitDecode (α := UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance) x with
  | none => simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, hx]
  | some i =>
    simp only [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hn, hl, hk⟩ := inputBounds hx
      obtain ⟨C, σ, hc, hs, hv⟩ := complete hn hl hw hf
      exact ⟨_, short hn hl hk C σ hc hs, i, _, rfl, bitDecode_bitEncode _, hv⟩
    · rintro ⟨w, -, j, c, h, -, hv⟩
      cases Option.some.inj h
      exact sound hv

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime
