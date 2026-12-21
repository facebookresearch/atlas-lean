/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiversionSerializabilityDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic

/-!
# Multiversion serializability belongs to NP

The verifier in `multiversionSerializability_mem_NP` checks two annotated schedules.
It checks that the second is grouped by transaction and preserves the action list of each
transaction. The annotations give read sources and identifiers for equal symbolic values.
The verifier checks those identifiers against the immediate dependencies of each value.
Transactions without actions can be inserted into the serial order after verification.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Computability (decodeNat encodeNat)

private theorem getD_at {α : Type} {l : List α} {d : α} {p : ℕ} (hp : p < l.length) :
    l.getD p d = l[p] :=
  List.getD_eq_getElem _ _ hp

private theorem length_evalFold (S U : Schedule) (V : ℕ → Option ℕ) (vs : List Value) :
    (U.foldl (fun vs a => vs ++ [stepValue S V vs a]) vs).length = vs.length + U.length := by
  induction U generalizing vs with
  | nil => simp
  | cons a U ih => simp [ih]; omega

private theorem evalFold_prefix (S U : Schedule) (V : ℕ → Option ℕ) (vs : List Value) :
    vs <+: U.foldl (fun vs a => vs ++ [stepValue S V vs a]) vs := by
  induction U generalizing vs with
  | nil => exact List.prefix_rfl
  | cons a U ih =>
    exact (List.prefix_append _ _).trans (ih _)

private theorem values_length (S : Schedule) (V : ℕ → Option ℕ) :
    (values S V).length = S.length := by
  simp [values, length_evalFold]

private theorem values_take (S : Schedule) (V : ℕ → Option ℕ) (p : ℕ) :
    (values S V).take p = (S.take p).foldl (fun vs a => vs ++ [stepValue S V vs a]) [] := by
  let f : List Value → ℕ × ℕ × Bool → List Value := fun vs a => vs ++ [stepValue S V vs a]
  have hp : (S.take p).foldl f [] <+: values S V := by
    change (S.take p).foldl f [] <+: S.foldl f []
    conv_rhs => rw [← List.take_append_drop p S, List.foldl_append]
    exact evalFold_prefix S _ V _
  have hlen : ((S.take p).foldl f []).length = min p S.length := by
    simp [f, length_evalFold]
  rw [List.prefix_iff_eq_take.mp hp, hlen]
  by_cases h : p ≤ S.length
  · rw [Nat.min_eq_left h]
  · have h' : (values S V).length ≤ p := by rw [values_length]; omega
    rw [Nat.min_eq_right (by omega), List.take_of_length_le h',
      List.take_of_length_le (values_length S V).le]

private theorem value_step (S : Schedule) (V : ℕ → Option ℕ) {p : ℕ} (hp : p < S.length) :
    (values S V).getD p (.init 0) = stepValue S V ((values S V).take p) (action S p) := by
  have h := values_take S V (p + 1)
  rw [List.take_succ_eq_append_getElem hp, List.foldl_append] at h
  change (values S V).take (p + 1) =
    (S.take p).foldl (fun vs a => vs ++ [stepValue S V vs a]) [] ++
      [stepValue S V ((S.take p).foldl (fun vs a => vs ++ [stepValue S V vs a]) []) S[p]] at h
  rw [← values_take] at h
  have hp' : p < (values S V).length := by simpa [values_length] using hp
  rw [List.take_succ_eq_append_getElem hp'] at h
  have hs := List.append_cancel_left h
  simpa [getD_at, hp, hp', action] using hs

private theorem last_iff {P : ℕ → Bool} {m j : ℕ} :
    ((List.range m).filter P).getLast? = some j ↔
      j < m ∧ P j = true ∧ ∀ k < m, P k = true → k ≤ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.getLast?_append]
    cases h : P m
    · simp only [List.filter_singleton, h, Bool.cond_false, List.getLast?_nil,
        Option.none_or, ih]
      constructor
      · rintro ⟨hj, hjP, hmax⟩
        exact ⟨by omega, hjP, fun k hk hkp => hmax k (by
          by_contra hn
          obtain rfl : k = m := by omega
          simp [h] at hkp) hkp⟩
      · rintro ⟨hj, hjP, hmax⟩
        refine ⟨?_, hjP, fun k hk => hmax k (by omega)⟩
        by_contra hn
        obtain rfl : j = m := by omega
        simp [h] at hjP
    · simp only [List.filter_singleton, h, Bool.cond_true, List.getLast?_singleton, Option.some_or,
        Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, h, fun k hk _ => by omega⟩
      · rintro ⟨hj, _, hmax⟩
        have := hmax m (by omega) h
        omega

private theorem last_none_iff {P : ℕ → Bool} {m : ℕ} :
    ((List.range m).filter P).getLast? = none ↔ ∀ k < m, P k = false := by
  simp only [List.getLast?_eq_none_iff, List.filter_eq_nil_iff, List.mem_range, Bool.not_eq_true]

private def writesTo (S : Schedule) (x p : ℕ) : Bool :=
  (action S p).2.2 && (action S p).2.1 == x

private theorem standard_interpretation (S : Schedule) : IsInterpretation S (standard S) := by
  intro p _ _ q h
  obtain ⟨hq, hw, -⟩ := last_iff.mp h
  exact ⟨hq, by simpa using hw⟩

/-! ## Polynomial tests on framed records -/

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem decode_packed {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c b : Bits} {a : α} {v : β} (hc : bitDecode c = some a) (hb : bitDecode b = some v) :
    bitDecode (delimit c ++ b) = some (a, v) := by
  change (match undelimit (delimit c ++ b) with
          | none => none
          | some (p, r) =>
            match bitDecode (α := α) p, bitDecode (α := β) r with
            | some a, some b => some (a, b)
            | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hc, hb]

private structure MapCode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) where
  run : Bits → Bits
  poly : IsPolyTime run
  valid : ∀ {s a}, bitDecode s = some a → bitDecode (run s) = some (f a)

private structure CheckCode {α : Type} [BitstringEncoding α] (P : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  valid : ∀ {s a}, bitDecode s = some a → (run s = true ↔ P a)

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def MapCode.input : MapCode (id : α → α) :=
  ⟨id, polyId, id⟩

private def MapCode.const (b : β) : MapCode (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private def MapCode.first {f : α → β × γ} (hf : MapCode f) :
    MapCode (fun a => (f a).1) :=
  ⟨fun s => firstFrame (hf.run s), hf.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (hf.valid h)).1⟩

private def MapCode.rest {f : α → β × γ} (hf : MapCode f) :
    MapCode (fun a => (f a).2) :=
  ⟨fun s => afterFrame (hf.run s), hf.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (hf.valid h)).2⟩

private def MapCode.plus {f g : α → ℕ} (hf : MapCode f) (hg : MapCode g) :
    MapCode (fun a => f a + g a) := by
  refine ⟨fun s => encodeNat (decodeNat (hf.run s) + decodeNat (hg.run s)),
    polyEncodeAdd hf.poly hg.poly, ?_⟩
  intro s a ha
  have h₁ : decodeNat (hf.run s) = f a := Option.some.inj (hf.valid ha)
  have h₂ : decodeNat (hg.run s) = g a := Option.some.inj (hg.valid ha)
  rw [h₁, h₂]
  exact bitDecode_bitEncode _

private def CheckCode.truth : CheckCode (fun _ : α => True) :=
  ⟨fun _ => true, (polyConst [true]).comp (polyHead polyId), fun _ => by simp⟩

private def CheckCode.neg {P : α → Prop} (hP : CheckCode P) :
    CheckCode (fun a => ¬ P a) :=
  ⟨fun s => !hP.run s, polyNotB hP.poly, fun h => by
    have e := hP.valid h
    cases hrun : hP.run _ <;> simp_all⟩

private def CheckCode.conj {P Q : α → Prop} (hP : CheckCode P) (hQ : CheckCode Q) :
    CheckCode (fun a => P a ∧ Q a) :=
  ⟨fun s => hP.run s && hQ.run s, combine Bool.and hP.poly hQ.poly, fun h => by
    rw [Bool.and_eq_true, hP.valid h, hQ.valid h]⟩

private def CheckCode.disj {P Q : α → Prop} (hP : CheckCode P) (hQ : CheckCode Q) :
    CheckCode (fun a => P a ∨ Q a) :=
  ⟨fun s => hP.run s || hQ.run s, combine Bool.or hP.poly hQ.poly, fun h => by
    rw [Bool.or_eq_true, hP.valid h, hQ.valid h]⟩

private def CheckCode.implies {P Q : α → Prop} (hP : CheckCode P) (hQ : CheckCode Q) :
    CheckCode (fun a => P a → Q a) := by
  classical
  have h := hP.neg.disj hQ
  exact ⟨h.run, h.poly, fun hd => (h.valid hd).trans (by tauto)⟩

private def CheckCode.flag {f : α → Bool} (hf : MapCode f) :
    CheckCode (fun a => f a = true) :=
  ⟨fun s => (hf.run s).headD false, polyHead hf.poly, fun h => by
    rw [bool_eq_of_decode (hf.valid h)]
    rfl⟩

private def CheckCode.eqNat {f g : α → ℕ} (hf : MapCode f) (hg : MapCode g) :
    CheckCode (fun a => f a = g a) :=
  ⟨fun s => decide (decodeNat (hf.run s) = decodeNat (hg.run s)), polyNatEq hf.poly hg.poly,
    fun h => by
      rw [decide_eq_true_eq, Option.some.inj (hf.valid h), Option.some.inj (hg.valid h)]⟩

private def CheckCode.ltNat {f g : α → ℕ} (hf : MapCode f) (hg : MapCode g) :
    CheckCode (fun a => f a < g a) :=
  ⟨fun s => decide (decodeNat (hf.run s) < decodeNat (hg.run s)), polyNatLt hf.poly hg.poly,
    fun h => by
      rw [decide_eq_true_eq, Option.some.inj (hf.valid h), Option.some.inj (hg.valid h)]⟩

private def CheckCode.all {f : α → List β} {P : α × β → Prop}
    (hf : MapCode f) (hp : CheckCode P) : CheckCode (fun a => ∀ b ∈ f a, P (a, b)) := by
  refine ⟨fun s => allF (fun c b => hp.run (delimit c ++ b)) s (hf.run s), ?_, ?_⟩
  · apply polyAllF _ polyId hf.poly
    exact (polyPack polyFirstFrame polyAfterFrame).comp hp.poly
  · intro s a ha
    classical
    rw [allF_decode (Q := fun b => decide (P (a, b))) (hf.valid ha), List.all_eq_true]
    · simp
    · intro b v hb
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hp.valid (decode_packed ha hb)]

private def CheckCode.any {f : α → List β} {P : α × β → Prop}
    (hf : MapCode f) (hp : CheckCode P) : CheckCode (fun a => ∃ b ∈ f a, P (a, b)) := by
  classical
  let h := (CheckCode.all hf hp.neg).neg
  exact ⟨h.run, h.poly, fun hd => (h.valid hd).trans (by push Not; rfl)⟩

private def CheckCode.zip {f : α → List β} {g : α → List γ} {P : α × β × γ → Prop}
    (hf : MapCode f) (hg : MapCode g) (hp : CheckCode P) :
    CheckCode (fun a => List.Forall₂ (fun b c => P (a, b, c)) (f a) (g a)) := by
  refine ⟨fun s => all2 (fun c b d => hp.run (delimit c ++ (delimit b ++ d)))
    s (hf.run s) (hg.run s), ?_, ?_⟩
  · apply polyAll2 _ polyId hf.poly hg.poly
    exact (polyPack polyFirstFrame
      (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp
      hp.poly
  · intro s a ha
    classical
    rw [all2_decode (Q := fun b c => decide (P (a, b, c))) (hf.valid ha) (hg.valid ha),
      List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    · simp
    · intro b c u v hb hc
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hp.valid (decode_packed ha (decode_packed hb hc))]

end

private theorem decode_frameList {α : Type} [BitstringEncoding α] {xs : List Bits} {as : List α}
    (h : List.Forall₂ (fun s a => bitDecode s = some a) xs as) :
    bitDecode (xs.map delimit).flatten = some as := by
  change (undelimitBlocks (xs.map delimit).flatten).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem decoded_frames {α : Type} [BitstringEncoding α] {raw : Bits} {as : List α}
    (h : bitDecode raw = some as) :
    ∃ xs : List Bits, raw = (xs.map delimit).flatten ∧
      List.Forall₂ (fun s a => bitDecode s = some a) xs as := by
  change (undelimitBlocks raw).bind (List.mapM bitDecode) = _ at h
  obtain ⟨xs, hx, ha⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨xs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx,
    List.mapM_eq_some_iff_forall₂.mp ha⟩

private def filterState (ctx pending kept : Bits) : Bits :=
  delimit ctx ++ (delimit pending ++ kept)

private def filterStep (test : Bits → Bool) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let xs := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame s)
  if (undelimit xs).isSome then
    filterState ctx (afterFrame xs)
      (if test (delimit ctx ++ firstFrame xs) then out ++ delimit (firstFrame xs) else out)
  else s

private theorem filterStep_poly {test : Bits → Bool} (ht : IsPolyTime test) :
    IsPolyTime (filterStep test) := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have ho := polyAfterFrame.comp polyAfterFrame
  have hb := hx.comp polyFirstFrame
  exact polyIte (hx.comp polyUndelimitIsSome)
    (polyPack polyFirstFrame (polyPack (hx.comp polyAfterFrame)
      (polyIte ((polyPack polyFirstFrame hb).comp ht)
        (polyAppend ho (hb.comp polyDelimit)) ho))) polyId

private theorem filterStep_bound (test : Bits → Bool) (s : Bits) :
    (filterStep test s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (firstFrame (afterFrame s))
  unfold filterStep
  dsimp only
  split
  · split <;> simp only [filterState, List.length_append, length_delimit] <;> omega
  · omega

private theorem filterStep_run (test : Bits → Bool) (ctx : Bits) (xs : List Bits) (out : Bits)
    (fuel : ℕ) (h : xs.length ≤ fuel) :
    (filterStep test)^[fuel] (filterState ctx (xs.map delimit).flatten out) =
      filterState ctx []
        (out ++ ((xs.filter fun x => test (delimit ctx ++ x)).map delimit).flatten) := by
  induction xs generalizing fuel out with
  | nil =>
    have he : filterStep test (filterState ctx [] out) = filterState ctx [] out := by
      simp [filterStep, filterState, undelimit]
    simpa using (Function.iterate_fixed (n := fuel) he)
  | cons x xs ih =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at h; omega : fuel ≠ 0)
    rw [Function.iterate_succ_apply]
    simp only [List.map_cons, List.flatten_cons, filterState, filterStep, firstFrame_delimit,
      afterFrame_delimit, undelimit_delimit, Option.isSome_some, ↓reduceIte]
    change (filterStep test)^[fuel] (filterState ctx (xs.map delimit).flatten
      (if test (delimit ctx ++ x) then out ++ delimit x else out)) = _
    rw [ih _ _ (by simpa using h)]
    cases hb : test (delimit ctx ++ x) <;>
      simp [filterState, List.map_cons, List.flatten_cons, hb, List.append_assoc]

private def filterRaw (test : Bits → Bool) (s : Bits) : Bits :=
  afterFrame (afterFrame ((filterStep test)^[(bitEncode s).length + 1] s))

private theorem filterRaw_poly {test : Bits → Bool} (ht : IsPolyTime test) :
    IsPolyTime (filterRaw test) := by
  apply ((filterStep_poly ht).iterate 9 ?_).comp (polyAfterFrame.comp polyAfterFrame)
  intro s
  simp only [length_bitEncode_bits]
  have := filterStep_bound test s
  omega

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private def MapCode.select {l : α → List β} {P : α × β → Prop} [DecidablePred P]
    (hl : MapCode l) (hp : CheckCode P) :
    MapCode (fun a => (l a).filter fun b => decide (P (a, b))) := by
  refine ⟨fun s => filterRaw hp.run (filterState s (hl.run s) []),
    (polyPack polyId (polyPack hl.poly (polyConst []))).comp (filterRaw_poly hp.poly), ?_⟩
  intro s a ha
  obtain ⟨xs, hx, hr⟩ := decoded_frames (hl.valid ha)
  rw [hx]
  unfold filterRaw
  rw [filterStep_run _ _ _ _ _ (by
    have := length_le_length_flatten_delimit xs
    simp only [filterState, length_bitEncode_bits, length_delimit, List.length_append,
      List.length_nil]
    omega)]
  simp only [List.nil_append, filterState, afterFrame_delimit]
  apply decode_frameList
  have good (ys : List Bits) (bs : List β)
      (h : List.Forall₂ (fun t b => bitDecode t = some b) ys bs) :
      List.Forall₂ (fun t b => bitDecode t = some b)
        (ys.filter (fun t => hp.run (delimit s ++ t)))
        (bs.filter (fun b => decide (P (a, b)))) := by
    induction h with
    | nil => exact .nil
    | @cons t b _ _ hb _ ih =>
      have he : hp.run (delimit s ++ t) = decide (P (a, b)) := Bool.eq_iff_iff.mpr (by
        rw [decide_eq_true_eq]
        exact hp.valid (decode_packed ha hb))
      rw [List.filter_cons, List.filter_cons, he]
      split
      · exact .cons hb ih
      · exact ih
  exact good _ _ hr

private def MapCode.prepend {f : α → β} {l : α → List β} (hf : MapCode f) (hl : MapCode l) :
    MapCode (fun a => f a :: l a) := by
  refine ⟨fun s => delimit (hf.run s) ++ hl.run s, polyPack hf.poly hl.poly, ?_⟩
  intro s a ha
  obtain ⟨xs, hx, hr⟩ := decoded_frames (hl.valid ha)
  rw [hx]
  exact decode_frameList (.cons (hf.valid ha) hr)

private def MapCode.appendOne {f : α → β} {l : α → List β} (hl : MapCode l) (hf : MapCode f) :
    MapCode (fun a => l a ++ [f a]) := by
  refine ⟨fun s => hl.run s ++ delimit (hf.run s), polyAppend hl.poly (hf.poly.comp polyDelimit),
    ?_⟩
  intro s a ha
  obtain ⟨xs, hx, hr⟩ := decoded_frames (hl.valid ha)
  rw [hx]
  have happ : ∀ {xs as}, List.Forall₂ (fun s a => bitDecode s = some a) xs as →
      List.Forall₂ (fun s a => bitDecode s = some a) (xs ++ [hf.run s]) (as ++ [f a]) := by
    intro ys bs h
    induction h with
    | nil => exact .cons (hf.valid ha) .nil
    | cons h _ ih => exact .cons h ih
  simpa using decode_frameList (happ hr)

private def MapCode.pair {γ : Type} [BitstringEncoding γ] {f : α → β} {g : α → γ}
    (hf : MapCode f) (hg : MapCode g) : MapCode (fun a => (f a, g a)) :=
  ⟨fun s => delimit (hf.run s) ++ hg.run s, polyPack hf.poly hg.poly,
    fun ha => decode_packed (hf.valid ha) (hg.valid ha)⟩

end

/-! ## Omitting transactions without actions -/

private def txBlock (S : Schedule) (t : ℕ) : Schedule :=
  S.filter fun a => a.1 == t

private theorem serial_cons (S : Schedule) (t : ℕ) (ts : List ℕ) :
    serial S (t :: ts) = txBlock S t ++ serial S ts := rfl

private theorem mem_serial {S : Schedule} {ts : List ℕ} {a : ℕ × ℕ × Bool} :
    a ∈ serial S ts ↔ a ∈ S ∧ a.1 ∈ ts := by
  simp [serial, List.mem_flatMap, List.mem_filter, and_comm]

private theorem txBlock_empty {S : Schedule} {t : ℕ}
    (h : ∀ a ∈ S, a.1 ≠ t) : txBlock S t = [] :=
  List.filter_eq_nil_iff.mpr fun a ha => by simp [h a ha]

private theorem serial_of_compact {i : MultiversionSerializabilityInstance} {ts : List ℕ}
    (hn : ts.Nodup) (hb : ∀ t ∈ ts, t < i.1) (hc : ∀ a ∈ i.2, a.1 ∈ ts) :
    ∃ π : List ℕ, π.Perm (List.range i.1) ∧ serial i.2 π = serial i.2 ts := by
  classical
  let inactive := (List.range i.1).filter fun t => !ts.contains t
  refine ⟨ts ++ inactive, ?_, ?_⟩
  · have hnd : (ts ++ inactive).Nodup :=
      List.nodup_append.mpr ⟨hn, List.nodup_range.filter _, fun t ht u hu e => by
        subst u
        simp [inactive, ht] at hu⟩
    apply (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr
    intro t
    by_cases ht : t ∈ ts
    · simp [inactive, ht, hb t ht]
    · simp [inactive, ht]
  · have hz : serial i.2 inactive = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨ha, ht⟩ := mem_serial.mp ha
      have hm := (List.mem_filter.mp ht).2
      simp [hc a ha] at hm
    rw [serial, List.flatMap_append]
    change serial i.2 ts ++ serial i.2 inactive = serial i.2 ts
    simp [hz]

private theorem serial_block {S : Schedule} {ts : List ℕ} {t : ℕ} (hn : ts.Nodup) :
    txBlock (serial S ts) t = if t ∈ ts then txBlock S t else [] := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    obtain ⟨hu, hts⟩ := List.nodup_cons.mp hn
    rw [serial_cons]
    have e : txBlock (txBlock S u ++ serial S ts) t =
        txBlock (txBlock S u) t ++ txBlock (serial S ts) t :=
      List.filter_append _ _
    rw [e, ih hts]
    by_cases e : u = t
    · subst u
      have hh : txBlock (txBlock S t) t = txBlock S t := by
        simp [txBlock, List.filter_filter]
      simp [hh, hu]
    · have hh : txBlock (txBlock S u) t = [] :=
        txBlock_empty fun a ha ht => e ((by simpa [txBlock] using (List.mem_filter.mp ha).2 :
          a.1 = u).symm.trans ht)
      simp [hh, Ne.symm e]

private def Grouped (S : Schedule) : Prop :=
  ∀ p q r : ℕ, p < q → q < r → r < S.length →
    (action S p).1 = (action S r).1 → (action S p).1 = (action S q).1

private theorem grouped_tail {a : ℕ × ℕ × Bool} {S : Schedule}
    (h : Grouped (a :: S)) : Grouped S := by
  intro p q r hp hq hr
  simpa [action] using h (p + 1) (q + 1) (r + 1) (by omega) (by omega) (by simpa using hr)

private theorem serial_prepend {a : ℕ × ℕ × Bool} {S : Schedule} {t : ℕ} {ts : List ℕ}
    (ha : a.1 = t) (ht : t ∉ ts) :
    serial (a :: S) (t :: ts) = a :: serial S (t :: ts) := by
  have hh : serial (a :: S) ts = serial S ts := by
    apply List.flatMap_congr
    intro u hu
    have hne : a.1 ≠ u := fun e => ht (ha.symm.trans e ▸ hu)
    simp [hne]
  simp [serial_cons, txBlock, ha, hh]

private theorem grouped_order {S : Schedule} (h : Grouped S) :
    ∃ ts : List ℕ, ts.Nodup ∧ (∀ t, t ∈ ts ↔ t ∈ S.map Prod.fst) ∧
      ts.head? = (S.head?).map Prod.fst ∧ serial S ts = S := by
  induction S with
  | nil => exact ⟨[], by simp, by simp, rfl, rfl⟩
  | cons a S ih =>
    obtain ⟨ts, hn, hm, hh, hs⟩ := ih (grouped_tail h)
    by_cases ha : a.1 ∈ ts
    · obtain ⟨b, hb⟩ := List.mem_map.mp ((hm _).mp ha)
      obtain ⟨p, hp, hpb⟩ := List.mem_iff_getElem.mp hb.1
      have hfirst : (S.head?).map Prod.fst = some a.1 := by
        cases S with
        | nil => simp at hp
        | cons c cs =>
          have he : a.1 = c.1 := by
            cases p with
            | zero => simpa using hb.2.symm.trans (congrArg Prod.fst hpb.symm)
            | succ p =>
              have hr : p + 2 < (a :: c :: cs).length := by simpa using hp
              have hi := h 0 1 (p + 2) (by omega) (by omega) hr
              apply hi
              rw [action, action, getD_at (by simp), getD_at hr]
              change a.1 = (c :: cs)[p + 1].1
              exact hb.2.symm.trans (congrArg Prod.fst hpb.symm)
          simp [he]
      rw [hfirst] at hh
      cases ts with
      | nil => simp at ha
      | cons t ts =>
        have ht : t = a.1 := by simpa using hh
        subst t
        exact ⟨a.1 :: ts, hn, fun t => by
          rw [List.map_cons]
          exact ⟨fun e => List.mem_cons_of_mem _ ((hm t).mp e), fun e =>
            (List.mem_cons.mp e).elim (fun eq => eq ▸ ha) (hm t).mpr⟩, rfl,
          (serial_prepend rfl (List.nodup_cons.mp hn).1).trans (congrArg (a :: ·) hs)⟩
    · refine ⟨a.1 :: ts, List.nodup_cons.mpr ⟨ha, hn⟩, fun t => by simp [hm], rfl, ?_⟩
      have hempty := txBlock_empty (S := S) (t := a.1) fun b hb he =>
        ha ((hm _).2 (List.mem_map.mpr ⟨b, hb, he⟩))
      rw [serial_prepend rfl ha, serial_cons, hempty, List.nil_append, hs]

private theorem grouped_serial (S : Schedule) {ts : List ℕ} (h : ts.Nodup) :
    Grouped (serial S ts) := by
  induction ts with
  | nil => simp [Grouped, serial]
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp h
    rw [serial_cons]
    intro p q r hp hq hr he
    let L := txBlock S t
    let R := serial S ts
    have hL (j : ℕ) (hj : j < L.length) : (action (L ++ R) j).1 = t := by
      rw [action, getD_at (by simp; omega), List.getElem_append_left hj]
      have hm := (List.mem_filter.mp (List.getElem_mem hj : L[j] ∈ L)).2
      simpa using hm
    have hR (j : ℕ) (hj : L.length ≤ j) (hj' : j < (L ++ R).length) :
        action (L ++ R) j = action R (j - L.length) := by
      simp only [action, getD_at hj', List.getElem_append_right hj]
      rw [getD_at (by simp at hj'; omega)]
    change (action (L ++ R) p).1 = (action (L ++ R) r).1 at he
    change (action (L ++ R) p).1 = (action (L ++ R) q).1
    change r < (L ++ R).length at hr
    by_cases hrL : r < L.length
    · rw [hL p (by omega), hL q (by omega)]
    by_cases hpL : p < L.length
    · rw [hL p hpL, hR r (by omega) hr] at he
      have hj : r - L.length < R.length := by simp at hr; omega
      have hm : action R (r - L.length) ∈ R := by
        rw [action, getD_at hj]
        exact List.getElem_mem hj
      exact (ht (he ▸ (mem_serial.mp hm).2)).elim
    · rw [hR p (by omega) (by omega), hR q (by omega) (by omega)]
      rw [hR p (by omega) (by omega), hR r (by omega) hr] at he
      have hlen : r < L.length + R.length := by simpa using hr
      exact ih hts _ _ _ (by omega) (by omega)
        (show r - L.length < R.length by omega) he

private theorem schedule_of_blocks {S T : Schedule} (hT : Grouped T)
    (hb : ∀ t, txBlock S t = txBlock T t) :
    ∃ ts : List ℕ, ts.Nodup ∧ (∀ t, t ∈ ts ↔ t ∈ S.map Prod.fst) ∧ serial S ts = T := by
  obtain ⟨ts, hn, hm, -, hs⟩ := grouped_order hT
  have hmem (U : Schedule) (t : ℕ) : t ∈ U.map Prod.fst ↔ txBlock U t ≠ [] := by
    simp only [List.mem_map, ne_eq, txBlock, List.filter_eq_nil_iff, beq_iff_eq]
    push Not
    simp
  refine ⟨ts, hn, fun t => (hm t).trans ((hmem T t).trans ?_), ?_⟩
  · rw [← hb, hmem]
  · calc
      serial S ts = serial T ts := List.flatMap_congr fun t _ => hb t
      _ = T := hs

private theorem serial_perm {S : Schedule} {ts : List ℕ}
    (hn : ts.Nodup) (hcover : ∀ a ∈ S, a.1 ∈ ts) :
    (serial S ts).Perm S := by
  induction ts generalizing S with
  | nil =>
    cases S with
    | nil => rfl
    | cons a S => exact by simpa using hcover a (by simp)
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hn
    let U : Schedule := S.filter fun a => !(a.1 == t)
    have hu : ∀ a ∈ U, a.1 ∈ ts := by
      intro a ha
      have hh := List.mem_filter.mp ha
      have he : a.1 ≠ t := by simpa using hh.2
      simpa [he] using hcover a hh.1
    have hrest : serial S ts = serial U ts := by
      apply List.flatMap_congr
      intro u hmem
      dsimp only [U]
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases e : a.1 = u
      · simp [e, show u ≠ t from fun h => ht (h ▸ hmem)]
      · simp [e]
    rw [serial_cons, hrest]
    apply ((ih hts hu).append_left (txBlock S t)).trans
    simpa [U, txBlock] using (List.filter_append_perm (fun a : ℕ × ℕ × Bool => a.1 == t) S)

/-! ## Traces for symbolic evaluation -/

private abbrev Row := ℕ × (ℕ × ℕ × Bool) × ℕ × ℕ
private def rowPos (r : Row) : ℕ := r.1
private def rowAct (r : Row) : ℕ × ℕ × Bool := r.2.1
private def rowTx (r : Row) : ℕ := (rowAct r).1
private def rowVar (r : Row) : ℕ := (rowAct r).2.1
private def rowWrite (r : Row) : Bool := (rowAct r).2.2
private theorem rowWrite_eq (r : Row) : rowWrite r = (rowAct r).2.2 := rfl
private theorem rowVar_eq (r : Row) : rowVar r = (rowAct r).2.1 := rfl
private def rowSrc (r : Row) : ℕ := r.2.2.1
private def rowClass (r : Row) : ℕ := r.2.2.2

private abbrev schedules (rs : List Row) : Schedule := rs.map rowAct

private def Numbered (rs : List Row) : Prop :=
  ∀ p (hp : p < rs.length), rowPos rs[p] = p

private def marker (n : ℕ) : Row := (0, (n, 0, false), 0, 0)

private def Adjacent (n : ℕ) (a b : Row) : Prop :=
  rowTx b = n ∨ (rowTx a = n ∧ rowPos b = 0) ∨
    (rowTx a ≠ n ∧ rowPos b = rowPos a + 1)

private def NumberCheck (n : ℕ) (rs : List Row) : Prop :=
  List.Forall₂ (Adjacent n) (marker n :: rs) (rs ++ [marker n])

private theorem numbered_iff (n : ℕ) (rs : List Row)
    (h : ∀ r ∈ rs, rowTx r < n) : NumberCheck n rs ↔ Numbered rs := by
  have aux (a : Row) (p : ℕ)
      (ha : p = if rowTx a = n then 0 else rowPos a + 1) :
      List.Forall₂ (Adjacent n) (a :: rs) (rs ++ [marker n]) ↔
        ∀ j (hj : j < rs.length), rowPos rs[j] = p + j := by
    induction rs generalizing a p with
    | nil => simp [Adjacent, marker, rowTx, rowAct]
    | cons b rs ih =>
      have hne : rowTx b ≠ n := (h b (by simp)).ne
      have hre := ih (fun r hr => h r (by simp [hr])) b (rowPos b + 1) (by simp [hne])
      simp only [List.cons_append, List.forall₂_cons, Adjacent, hne, false_or]
      change (((rowTx a = n ∧ rowPos b = 0) ∨
        (rowTx a ≠ n ∧ rowPos b = rowPos a + 1)) ∧ _) ↔ _
      have he : (rowTx a = n ∧ rowPos b = 0) ∨
          (rowTx a ≠ n ∧ rowPos b = rowPos a + 1) ↔ rowPos b = p := by
        by_cases e : rowTx a = n <;> simp_all
      rw [he, hre]
      constructor
      · rintro ⟨hb, htail⟩ j hj
        cases j with
        | zero => simpa using hb
        | succ j =>
          have he := htail j (by simpa using hj)
          simpa [hb, Nat.add_assoc, Nat.add_comm 1 j] using he
      · intro h
        have hb : rowPos b = p := h 0 (by simp)
        refine ⟨hb, fun j hj => ?_⟩
        have he : rowPos rs[j] = p + (j + 1) := h (j + 1) (by simpa using hj)
        rw [hb, he]
        omega
  simpa [NumberCheck, Numbered] using aux (marker n) 0 (by simp [marker, rowTx, rowAct])

private theorem mem_of_index {rs : List Row} (h : Numbered rs) {r : Row} (hr : r ∈ rs) :
    ∃ hp : rowPos r < rs.length, rs[rowPos r] = r := by
  obtain ⟨j, hj, hjr⟩ := List.mem_iff_getElem.mp hr
  have e : rowPos r = j := hjr ▸ h j hj
  subst j
  exact ⟨hj, hjr⟩

private theorem action_at {rs : List Row} {p : ℕ} (hp : p < rs.length) :
    action (schedules rs) p = rowAct rs[p] := by
  rw [action, getD_at (by simpa using hp), List.getElem_map]

private def prior (rs : List Row) (r : Row) : List Row :=
  rs.filter fun q => decide (rowPos q < rowPos r) && rowTx q == rowTx r

private def priorReads (rs : List Row) (r : Row) : List Row :=
  (prior rs r).filter fun q => !(rowWrite q)

private def readFrom (rs : List Row) (p : ℕ) : Option ℕ :=
  (rs[p]?).bind fun r => if rowSrc r = p then none else some (rowSrc r)

private def IsSource (a b : Row) : Prop :=
  rowPos b = rowSrc a ∧ rowPos b < rowPos a ∧ rowWrite b = true ∧ rowVar b = rowVar a

private def ReadCheck (rs : List Row) (a : Row) : Prop :=
  rowWrite a = false → (rowSrc a = rowPos a ∨
    ∃ b ∈ rs, IsSource a b ∧ rowClass b = rowClass a)

private def Latest (rs : List Row) (x lim : ℕ) (a : Row) : Prop :=
  rowWrite a = true ∧ rowVar a = x ∧ rowPos a < lim ∧
    ∀ b ∈ rs, rowWrite b = true → rowVar b = x → rowPos b < lim → rowPos b ≤ rowPos a

private def StandardCheck (rs : List Row) (a : Row) : Prop :=
  rowWrite a = false →
    ((rowSrc a = rowPos a ∧
        ∀ b ∈ rs, rowWrite b = true → rowVar b = rowVar a → rowPos a ≤ rowPos b) ∨
      ∃ b ∈ rs, rowPos b = rowSrc a ∧ Latest rs (rowVar a) (rowPos a) b)

private def Root (r : Row) : Prop := rowWrite r = true ∨ rowSrc r = rowPos r

private def ShapeCheck (rs qs : List Row) (a b : Row) : Prop :=
  (rowWrite a = false ∧ rowWrite b = false ∧ rowVar a = rowVar b) ∨
    (rowWrite a = true ∧ rowWrite b = true ∧ rowTx a = rowTx b ∧
      List.Forall₂ (fun _ _ => True) (prior rs a) (prior qs b) ∧
      List.Forall₂ (fun a b => rowClass a = rowClass b) (priorReads rs a) (priorReads qs b))

private def FinalWrite (rs : List Row) (a : Row) : Prop :=
  rowWrite a = true ∧
    ∀ b ∈ rs, rowWrite b = true → rowVar b = rowVar a → rowPos b ≤ rowPos a

private def indicated (r : Row) : Option ℕ :=
  if rowSrc r = rowPos r then none else some (rowSrc r)

private def Indicates (rs : List Row) (V : ℕ → Option ℕ) : Prop :=
  ∀ r ∈ rs, rowWrite r = false → V (rowPos r) = indicated r

private theorem readFrom_indicates {rs : List Row} (hn : Numbered rs) :
    Indicates rs (readFrom rs) := by
  intro r hr _
  obtain ⟨hp, he⟩ := mem_of_index hn hr
  simp [readFrom, indicated, List.getElem?_eq_getElem hp, he]

private theorem readCheck_interpretation {rs : List Row} {V : ℕ → Option ℕ}
    (hn : Numbered rs) (hi : Indicates rs V) (hc : ∀ a ∈ rs, ReadCheck rs a) :
    IsInterpretation (schedules rs) V := by
  intro p hp hw q hq
  have hp' : p < rs.length := by simpa using hp
  let a := rs[p]
  have hpos : rowPos a = p := hn p hp'
  have ha : a ∈ rs := List.getElem_mem hp'
  have haW : rowWrite a = false := by
    simpa only [action_at hp', rowWrite, a] using hw
  have hsrc := hi a ha haW
  rw [hpos, hq] at hsrc
  rcases hc a ha haW with he | ⟨b, hb, hsrcb, -⟩
  · simp [indicated, he] at hsrc
  · obtain ⟨hbs, hbp, hbw, hbx⟩ := hsrcb
    have hne : rowSrc a ≠ rowPos a := by omega
    have heq : q = rowSrc a := by simpa [indicated, hne] using hsrc
    obtain ⟨hb', heb⟩ := mem_of_index hn hb
    rw [heq, ← hbs, action_at hb', heb, action_at hp']
    exact ⟨by omega, hbw, hbx⟩

private theorem latest_iff {rs : List Row} (hn : Numbered rs) {x lim : ℕ}
    (hl : lim ≤ rs.length) {a : Row} (ha : a ∈ rs) :
    Latest rs x lim a ↔
      ((List.range lim).filter (writesTo (schedules rs) x)).getLast? = some (rowPos a) := by
  obtain ⟨ap, ae⟩ := mem_of_index hn ha
  rw [last_iff]
  constructor
  · rintro ⟨hw, hx, hp, hm⟩
    refine ⟨hp, by simp [writesTo, action_at ap, ae, rowWrite, rowVar] at hw hx ⊢; simp [hw, hx],
      fun k hk hkw => ?_⟩
    have hk' : k < rs.length := by omega
    have hh : rowWrite rs[k] = true ∧ rowVar rs[k] = x := by
      simpa [writesTo, action_at hk', rowVar, rowWrite] using hkw
    have e := hm rs[k] (List.getElem_mem _) hh.1 hh.2 (by rw [hn]; exact hk)
    rwa [hn] at e
  · rintro ⟨hp, hw, hm⟩
    have hh : rowWrite a = true ∧ rowVar a = x := by
      simpa [writesTo, action_at ap, ae, rowWrite, rowVar] using hw
    refine ⟨hh.1, hh.2, hp, fun b hb hbw hbx hbp => hm _ hbp ?_⟩
    obtain ⟨bp, be⟩ := mem_of_index hn hb
    simpa [writesTo, action_at bp, be, rowWrite, rowVar] using And.intro hbw hbx

private theorem standardCheck_iff {rs : List Row} (hn : Numbered rs) {a : Row} (ha : a ∈ rs)
    (hw : rowWrite a = false) :
    StandardCheck rs a ↔ standard (schedules rs) (rowPos a) = indicated a := by
  obtain ⟨ap, ae⟩ := mem_of_index hn ha
  have aux : standard (schedules rs) (rowPos a) =
      ((List.range (rowPos a)).filter (writesTo (schedules rs) (rowVar a))).getLast? := by
    rw [standard, action_at ap, ae]
    rfl
  have noEarlier :
      standard (schedules rs) (rowPos a) = none ↔
        ∀ b ∈ rs, rowWrite b = true → rowVar b = rowVar a → rowPos a ≤ rowPos b := by
    rw [aux, last_none_iff]
    constructor
    · intro h b hb hbw hbx
      obtain ⟨bp, be⟩ := mem_of_index hn hb
      by_contra! hh
      have e := h _ hh
      rw [writesTo, action_at bp, be, ← show rowWrite b = (rowAct b).2.2 from rfl,
        ← show rowVar b = (rowAct b).2.1 from rfl] at e
      simp [hbw, hbx] at e
    · intro h k hk
      have kp : k < rs.length := by omega
      rw [writesTo, action_at kp]
      by_contra! hh
      have e : rowWrite rs[k] = true ∧ rowVar rs[k] = rowVar a := by
        simpa [rowWrite, rowVar] using hh
      have hle := h rs[k] (List.getElem_mem _) e.1 e.2
      rw [hn] at hle
      omega
  simp only [StandardCheck, hw, true_implies]
  by_cases he : rowSrc a = rowPos a
  · simp only [indicated, he, ↓reduceIte, true_and]
    rw [noEarlier]
    refine ⟨fun h => h.elim id ?_, Or.inl⟩
    rintro ⟨b, -, heq, h⟩
    have := h.2.2.1
    omega
  · simp only [indicated, he, ↓reduceIte, false_and, false_or]
    rw [aux]
    constructor
    · rintro ⟨b, hb, heq, hl⟩
      rw [← heq]
      exact (latest_iff hn ap.le hb).mp hl
    · intro hs
      have hi : rowSrc a < rs.length := ((last_iff.mp hs).1.trans ap)
      exact ⟨rs[rowSrc a], List.getElem_mem _, hn _ hi,
        (latest_iff hn ap.le (List.getElem_mem hi)).mpr (by rwa [hn])⟩

private theorem take_indices {α : Type} (xs : List α) (d : α) {p : ℕ} (hp : p ≤ xs.length) :
    (List.range p).map (fun j => xs.getD j d) = xs.take p := by
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left hp]
  · intro j hj hk
    have hj' : j < p := by simpa using hj
    rw [List.getElem_map, List.getElem_range, getD_at (hj'.trans_le hp), List.getElem_take]

private theorem id_filter_range {m p : ℕ} (hp : p ≤ m) :
    ((List.range m).filter fun j => decide (j < p)) = List.range p := by
  induction m with
  | zero =>
    have : p = 0 := by omega
    simp [this]
  | succ m ih =>
    by_cases h : p ≤ m
    · rw [List.range_succ, List.filter_append, ih h]
      simp [Nat.not_lt_of_ge h]
    · have h' : m + 1 = p := by omega
      subst p
      exact List.filter_eq_self.mpr fun j hj => by simpa using hj

private theorem earlier_rows {rs : List Row} (hn : Numbered rs) {p : ℕ} (hp : p ≤ rs.length) :
    (rs.filter fun r => decide (rowPos r < p)) = rs.take p := by
  let atRow := fun j => rs.getD j (marker 0)
  have h := take_indices rs (marker 0) (p := rs.length) le_rfl
  simp only [List.take_length] at h
  calc
    _ = ((List.range rs.length).filter fun j => decide (j < p)).map atRow := by
      conv_lhs => rw [← h, List.filter_map]
      congr 1
      apply List.filter_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      change decide (rowPos (rs.getD j (marker 0)) < p) = _
      rw [getD_at hj', hn j hj']
    _ = _ := by rw [id_filter_range hp]; exact take_indices _ _ hp

private theorem prior_eq {rs : List Row} (hn : Numbered rs) {a : Row} (ha : a ∈ rs) :
    prior rs a = (rs.take (rowPos a)).filter fun b => rowTx b == rowTx a := by
  obtain ⟨hp, -⟩ := mem_of_index hn ha
  rw [← earlier_rows hn hp.le, List.filter_filter]
  simp [prior, Bool.and_comm]

private def valAt (rs : List Row) (V : ℕ → Option ℕ) (a : Row) : Value :=
  (values (schedules rs) V).getD (rowPos a) (.init 0)

private theorem eval_write {rs : List Row} {V : ℕ → Option ℕ} (hn : Numbered rs)
    {a : Row} (ha : a ∈ rs) (hw : rowWrite a = true) :
    valAt rs V a = .app (rowTx a) (prior rs a).length
      ((priorReads rs a).map (valAt rs V)) := by
  obtain ⟨hp, he⟩ := mem_of_index hn ha
  have hp' : rowPos a < (schedules rs).length := by simpa using hp
  rw [valAt, value_step _ _ hp', action_at hp, he]
  simp only [stepValue, ← rowWrite_eq, hw, ↓reduceIte, List.length_take, values_length,
    List.length_map, Nat.min_eq_left hp.le, ← List.map_take, List.filter_map, prior_eq hn ha]
  change Value.app _ _ _ = Value.app _ _ _
  rw [Value.app.injEq]
  refine ⟨rfl, rfl, ?_⟩
  unfold priorReads
  rw [prior_eq hn ha, ← take_indices rs (marker 0) hp.le, List.filter_map, List.filter_map,
    List.map_map, List.filter_filter]
  have eqp :
      ((List.range (rowPos a)).filter (fun q =>
        (action (schedules rs) q).1 == (rowAct a).1 && !(action (schedules rs) q).2.2)) =
      ((List.range (rowPos a)).filter (fun q =>
        !(rowWrite (rs.getD q (marker 0))) && rowTx (rs.getD q (marker 0)) == rowTx a)) := by
    apply List.filter_congr
    intro q hq
    have hq' := (List.mem_range.mp hq).trans hp
    rw [action_at hq', getD_at hq']
    simp [rowWrite, rowTx, Bool.and_comm]
  rw [eqp]
  apply List.map_congr_left
  intro q hq
  have hq' := List.mem_range.mp (List.mem_filter.mp hq).1
  have hqr := hq'.trans hp
  rw [Function.comp_apply, getD_at hqr, valAt, hn q hqr]
  have hqv : q < (values (schedules rs) V).length := by simpa [values_length] using hqr
  have htake : q < ((values (schedules rs) V).take (rowPos a)).length := by
    rw [List.length_take]
    exact lt_min hq' hqv
  rw [getD_at hqv, getD_at htake, List.getElem_take]

private theorem eval_read {rs : List Row} {V : ℕ → Option ℕ} (hn : Numbered rs)
    {a : Row} (ha : a ∈ rs) (hw : rowWrite a = false) (hi : Indicates rs V)
    (hV : IsInterpretation (schedules rs) V) :
    valAt rs V a = match indicated a with
      | none => .init (rowVar a)
      | some q => (values (schedules rs) V).getD q (.init (rowVar a)) := by
  obtain ⟨hp, he⟩ := mem_of_index hn ha
  have hp' : rowPos a < (schedules rs).length := by simpa using hp
  rw [valAt, value_step _ _ hp', action_at hp, he]
  simp only [stepValue, ← rowWrite_eq, hw, Bool.false_eq_true, ↓reduceIte, List.length_take,
    values_length, Nat.min_eq_left hp'.le, hi a ha hw, rowVar]
  cases hv : indicated a with
  | none => rfl
  | some q =>
    have hq : q < rowPos a :=
      (hV _ hp' (by simpa only [action_at hp, he, rowWrite_eq] using hw)
        _ ((hi a ha hw).trans hv)).1
    have hq' : q < (values (schedules rs) V).length := by simp [values_length]; omega
    change ((values (schedules rs) V).take (rowPos a)).getD q (.init (rowVar a)) =
      (values (schedules rs) V).getD q (.init (rowVar a))
    have ht : q < ((values (schedules rs) V).take (rowPos a)).length := by
      rw [List.length_take]
      exact lt_min hq hq'
    rw [getD_at ht, getD_at hq', List.getElem_take]

private theorem val_alias {rs : List Row} {V : ℕ → Option ℕ} (hn : Numbered rs)
    (hi : Indicates rs V)
    (hv : IsInterpretation (schedules rs) V) {a b : Row} (ha : a ∈ rs) (hb : b ∈ rs)
    (hw : rowWrite a = false) (hs : IsSource a b) :
    valAt rs V a = valAt rs V b := by
  obtain ⟨hp, -⟩ := mem_of_index hn hb
  have hpv : rowPos b < (values (schedules rs) V).length := by
    simpa [values_length] using hp
  have hsrc := hs.1
  have hne : rowSrc a ≠ rowPos a := by have := hs.2.1; omega
  rw [eval_read hn ha hw hi hv]
  simp only [indicated, ite_eq_right hne, valAt]
  change (values (schedules rs) V).getD (rowSrc a) (.init (rowVar a)) =
    (values (schedules rs) V).getD (rowPos b) (.init 0)
  rw [← hsrc, getD_at hpv, getD_at hpv]

private theorem map_agree {α β γ : Type} {P : α → β → Prop}
    {u : List α} {v : List β} {f : α → γ} {g : β → γ} (h : List.Forall₂ P u v)
    (he : ∀ a ∈ u, ∀ b ∈ v, P a b → f a = g b) : u.map f = v.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    rw [List.map_cons, List.map_cons, he _ (by simp) _ (by simp) hab,
      ih fun a ha b hb => he a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]

private theorem align_of_map {α β γ : Type} {P : α → β → Prop}
    {u : List α} {v : List β} {f : α → γ} {g : β → γ} (h : u.map f = v.map g)
    (he : ∀ a ∈ u, ∀ b ∈ v, f a = g b → P a b) : List.Forall₂ P u v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      obtain ⟨hab, huv⟩ := List.cons.inj h
      exact .cons (he _ (by simp) _ (by simp) hab)
        (ih huv fun x hx y hy => he x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

private theorem forall₂_true {α β : Type} {as : List α} {bs : List β} :
    List.Forall₂ (fun _ _ => True) as bs ↔ as.length = bs.length := by
  simp [List.forall₂_iff_zip]

private def Congruent (rs qs : List Row) : Prop :=
  ∀ a ∈ rs, ∀ b ∈ qs, rowClass a = rowClass b → Root a → Root b → ShapeCheck rs qs a b

private theorem class_sound {rs qs : List Row} {V W : ℕ → Option ℕ}
    (hr : Numbered rs) (hq : Numbered qs) (hi : Indicates rs V) (hj : Indicates qs W)
    (hv : ∀ a ∈ rs, ReadCheck rs a) (hw : ∀ b ∈ qs, ReadCheck qs b)
    (hc : Congruent rs qs) :
    ∀ a ∈ rs, ∀ b ∈ qs, rowClass a = rowClass b → valAt rs V a = valAt qs W b := by
  have hV := readCheck_interpretation hr hi hv
  have hW := readCheck_interpretation hq hj hw
  have step (k : ℕ) : ∀ a ∈ rs, ∀ b ∈ qs, rowPos a + rowPos b = k →
      rowClass a = rowClass b → valAt rs V a = valAt qs W b := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha b hb hk he
      by_cases har : Root a
      · by_cases hbr : Root b
        · rcases hc a ha b hb he har hbr with h | h
          · obtain ⟨haw, hbw, hx⟩ := h
            have ha0 : rowSrc a = rowPos a := har.resolve_left (by simp [haw])
            have hb0 : rowSrc b = rowPos b := hbr.resolve_left (by simp [hbw])
            rw [eval_read hr ha haw hi hV, eval_read hq hb hbw hj hW]
            simp [indicated, ha0, hb0, hx]
          · obtain ⟨haw, hbw, ht, hnum, hargs⟩ := h
            rw [eval_write hr ha haw, eval_write hq hb hbw, ht, hnum.length_eq]
            congr 1
            apply map_agree hargs
            intro u hu v hv heq
            have hu' := (List.mem_filter.mp (List.mem_filter.mp hu).1)
            have hv' := (List.mem_filter.mp (List.mem_filter.mp hv).1)
            have huCond := hu'.2
            have hvCond := hv'.2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at huCond hvCond
            have hltu : rowPos u < rowPos a := huCond.1
            have hltv : rowPos v < rowPos b := hvCond.1
            exact ih _ (by omega) u hu'.1 v hv'.1 rfl heq
        · have hbw : rowWrite b = false := by
            simp only [Root, not_or, Bool.not_eq_true] at hbr
            exact hbr.1
          rcases hw b hb hbw with hsame | ⟨v, hv', hsrc, hclass⟩
          · exact (hbr (Or.inr hsame)).elim
          rw [val_alias hq hj hW hb hv' hbw hsrc]
          exact ih _ (by have := hsrc.2.1; omega) a ha v hv' rfl (he.trans hclass.symm)
      · have haw : rowWrite a = false := by
          simp only [Root, not_or, Bool.not_eq_true] at har
          exact har.1
        rcases hv a ha haw with hsame | ⟨u, hu, hsrc, hclass⟩
        · exact (har (Or.inr hsame)).elim
        rw [val_alias hr hi hV ha hu haw hsrc]
        exact ih _ (by have := hsrc.2.1; omega) u hu b hb rfl (hclass.trans he)
  exact fun a ha b hb he => step _ a ha b hb rfl he

private def FinalClasses (rs qs : List Row) : Prop :=
  ∀ a ∈ rs, ∀ b ∈ qs, FinalWrite rs a → FinalWrite qs b → rowVar a = rowVar b →
    rowClass a = rowClass b

private theorem final_of_last {rs : List Row} {V : ℕ → Option ℕ}
    (hn : Numbered rs) {r : Row} (hr : r ∈ rs) (hw : FinalWrite rs r) :
    finalValue (schedules rs) V (rowVar r) = valAt rs V r := by
  obtain ⟨hp, -⟩ := mem_of_index hn hr
  have hl := (latest_iff hn le_rfl hr).mp ⟨hw.1, rfl, hp, fun b hb hbw hbx _ =>
    hw.2 b hb hbw hbx⟩
  have hv : rowPos r < (values (schedules rs) V).length := by simpa [values_length] using hp
  unfold finalValue
  have hlen : (schedules rs).length = rs.length := by simp
  rw [hlen]
  unfold writesTo at hl
  rw [hl]
  change (values (schedules rs) V).getD (rowPos r) (.init (rowVar r)) =
    (values (schedules rs) V).getD (rowPos r) (.init 0)
  rw [getD_at hv, getD_at hv]

private theorem last_or_initial {rs : List Row} (hn : Numbered rs) (x : ℕ) :
    (∀ r ∈ rs, rowWrite r = true → rowVar r ≠ x) ∨
      ∃ r ∈ rs, rowVar r = x ∧ FinalWrite rs r := by
  cases h : ((List.range rs.length).filter (writesTo (schedules rs) x)).getLast? with
  | none =>
    left
    intro r hr hw hx
    obtain ⟨hp, he⟩ := mem_of_index hn hr
    have he' := last_none_iff.mp h _ hp
    simp [writesTo, action_at hp, he, ← rowVar_eq, ← rowWrite_eq, hw, hx] at he'
  | some j =>
    right
    have hp := (last_iff.mp h).1
    have hl := (latest_iff hn le_rfl (List.getElem_mem hp)).mpr (by rwa [hn j hp])
    refine ⟨rs[j], List.getElem_mem _, hl.2.1, hl.1, ?_⟩
    intro b hb hbw hbx
    obtain ⟨bp, -⟩ := mem_of_index hn hb
    exact hl.2.2.2 b hb hbw (hbx.trans hl.2.1) bp

private theorem final_initial {rs : List Row} {V : ℕ → Option ℕ}
    {x : ℕ} (h : ∀ r ∈ rs, rowWrite r = true → rowVar r ≠ x) :
    finalValue (schedules rs) V x = .init x := by
  have hl : ((List.range (schedules rs).length).filter (writesTo (schedules rs) x)).getLast? =
      none := last_none_iff.mpr fun p hp => by
    have hp' : p < rs.length := by simpa using hp
    rw [writesTo, action_at hp', ← rowWrite_eq, ← rowVar_eq]
    cases e : rowWrite rs[p]
    · simp
    · simp [h _ (List.getElem_mem hp') e]
  unfold finalValue
  unfold writesTo at hl
  rw [hl]

private def GroupCheck (qs : List Row) : Prop :=
  ∀ a ∈ qs, ∀ b ∈ qs, ∀ c ∈ qs, rowPos a < rowPos b → rowPos b < rowPos c →
    rowTx a = rowTx c → rowTx a = rowTx b

private theorem groupCheck_iff {rs : List Row} (h : Numbered rs) :
    GroupCheck rs ↔ Grouped (schedules rs) := by
  constructor
  · intro hg p q r hp hq hr
    have hr' : r < rs.length := by simpa using hr
    have hp' : p < rs.length := by omega
    have hq' : q < rs.length := by omega
    rw [action_at hp', action_at hq', action_at hr']
    exact hg rs[p] (List.getElem_mem _) rs[q] (List.getElem_mem _) rs[r] (List.getElem_mem _)
      (by rwa [h p hp', h q hq']) (by rwa [h q hq', h r hr'])
  · intro hg a ha b hb c hc hab hbc
    obtain ⟨ap, ae⟩ := mem_of_index h ha
    obtain ⟨bp, be⟩ := mem_of_index h hb
    obtain ⟨cp, ce⟩ := mem_of_index h hc
    have h' := hg _ _ _ hab hbc (by simpa using cp)
    rwa [action_at ap, ae, action_at bp, be, action_at cp, ce] at h'

private def txRows (rs : List Row) (t : ℕ) : List Row :=
  rs.filter fun r => rowTx r == t

private theorem txRows_actions (rs : List Row) (t : ℕ) :
    (txRows rs t).map rowAct = txBlock (schedules rs) t := by
  rw [txBlock, List.filter_map]
  rfl

private def BlockCheck (rs qs : List Row) (t : ℕ) : Prop :=
  List.Forall₂ (fun a b => rowAct a = rowAct b) (txRows rs t) (txRows qs t)

private theorem blockCheck_iff {rs qs : List Row} {t : ℕ} :
    BlockCheck rs qs t ↔ txBlock (schedules rs) t = txBlock (schedules qs) t := by
  rw [← txRows_actions, ← txRows_actions]
  exact ⟨fun h => map_agree h (fun _ _ _ _ => id), fun h =>
    align_of_map h (fun _ _ _ _ => id)⟩

private abbrev Inst := MultiversionSerializabilityInstance
private abbrev Transcript := Inst × List Row × List Row

private def TraceCheck (n : ℕ) (rs : List Row) : Prop :=
  (∀ a ∈ rs, rowTx a < n) ∧ NumberCheck n rs ∧ (∀ a ∈ rs, ReadCheck rs a)

private structure Pass (i : Inst) (c : List Row × List Row) : Prop where
  inputActions : List.Forall₂ (fun a r => a = rowAct r) i.2 c.1
  inputTrace : TraceCheck i.1 c.1
  serialTrace : TraceCheck i.1 c.2
  grouped : GroupCheck c.2
  inputBlocks : ∀ r ∈ c.1, BlockCheck c.1 c.2 (rowTx r)
  serialBlocks : ∀ r ∈ c.2, BlockCheck c.1 c.2 (rowTx r)
  standardReads : ∀ r ∈ c.2, StandardCheck c.2 r
  equalValues : Congruent c.1 c.2
  finalWrites : FinalClasses c.1 c.2

private theorem final_sound {rs qs : List Row} {V W : ℕ → Option ℕ}
    (hn : Numbered rs) (hm : Numbered qs)
    (hmem : ∀ a, a ∈ schedules rs ↔ a ∈ schedules qs)
    (hc : ∀ a ∈ rs, ∀ b ∈ qs, rowClass a = rowClass b → valAt rs V a = valAt qs W b)
    (hf : FinalClasses rs qs) (x : ℕ) :
    finalValue (schedules rs) V x = finalValue (schedules qs) W x := by
  have notBoth : ∀ {r q : List Row}, (∀ a ∈ q, rowAct a ∈ schedules r) →
      (∀ b ∈ r, rowWrite b = true → rowVar b ≠ x) →
      ∀ a ∈ q, rowWrite a = true → rowVar a ≠ x := by
    intro r q hs h a ha hw hx
    obtain ⟨b, hb, he⟩ := List.mem_map.mp (hs a ha)
    apply h b hb
    · simpa [rowWrite, he] using hw
    · simpa [rowVar, he] using hx
  rcases last_or_initial hn x with h | ⟨a, ha, hx, hlast⟩
  · rw [final_initial h, final_initial (notBoth (fun a ha =>
      (hmem _).mpr (List.mem_map_of_mem ha)) h)]
  · rcases last_or_initial hm x with h | ⟨b, hb, hxb, hlastb⟩
    · exact (notBoth (fun a ha => (hmem _).mp (List.mem_map_of_mem ha))
        h a ha hlast.1 hx).elim
    · have e := hc a ha b hb (hf a ha b hb hlast hlastb (hx.trans hxb.symm))
      rwa [← final_of_last hn ha hlast, ← final_of_last hm hb hlastb, hx, hxb] at e

private theorem pass_sound {i : Inst} {c : List Row × List Row} (h : Pass i c) :
    WellFormed i ∧ MultiversionSerializabilityFeasible i := by
  obtain ⟨halign, ⟨hl, hn, hr⟩, ⟨hk, hm, hq⟩, hg, hbr, hbq, hstd, hclass, hfinal⟩ := h
  have hs : i.2 = schedules c.1 := by
    simpa using map_agree (f := id) (g := rowAct) halign (fun _ _ _ _ => id)
  have hnr := (numbered_iff _ _ hl).mp hn
  have hnq := (numbered_iff _ _ hk).mp hm
  have hblocks (t : ℕ) : txBlock (schedules c.1) t = txBlock (schedules c.2) t := by
    by_cases ha : ∃ r ∈ c.1, rowTx r = t
    · obtain ⟨r, hr, rfl⟩ := ha
      exact blockCheck_iff.mp (hbr r hr)
    by_cases hb : ∃ r ∈ c.2, rowTx r = t
    · obtain ⟨r, hr, rfl⟩ := hb
      exact blockCheck_iff.mp (hbq r hr)
    · rw [txBlock_empty, txBlock_empty]
      · rintro a ha' he
        obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha'
        exact hb ⟨r, hr', he⟩
      · rintro a ha' he
        obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha'
        exact ha ⟨r, hr', he⟩
  obtain ⟨ts, ht, hmem, hs'⟩ := schedule_of_blocks ((groupCheck_iff hnq).mp hg) hblocks
  have hcover : ∀ a ∈ (schedules c.1), a.1 ∈ ts := fun a ha =>
    (hmem _).mpr (List.mem_map_of_mem ha)
  have hb : ∀ t ∈ ts, t < i.1 := by
    intro t h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((hmem t).mp h)
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha
    exact hl r hr'
  obtain ⟨π, hπ, hser⟩ := serial_of_compact (i := i) ht hb (hs ▸ hcover)
  rw [hs, hs'] at hser
  have hi := readFrom_indicates hnr
  have hj : Indicates c.2 (standard (schedules c.2)) :=
    fun r hr hw => (standardCheck_iff hnq hr hw).mp (hstd r hr)
  have he : ∀ a, a ∈ schedules c.1 ↔ a ∈ schedules c.2 := fun a => by
    rw [← hs', mem_serial]
    exact ⟨fun h => ⟨h, hcover a h⟩, And.left⟩
  constructor
  · intro a ha
    rw [hs] at ha
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha
    exact hl r hr'
  · refine ⟨readFrom c.1, ?_, π, hπ, fun x => ?_⟩
    · rw [hs]
      exact readCheck_interpretation hnr hi hr
    · rw [hs, hser]
      exact final_sound hnr hnq he (class_sound hnr hnq hi hj hr hq hclass) hfinal x

private def sourceIndex (S : Schedule) (V : ℕ → Option ℕ) (p : ℕ) : ℕ :=
  if (action S p).2.2 then p else (V p).getD p

private def annotate (S : Schedule) (V : ℕ → Option ℕ) (label : Value → ℕ) : List Row :=
  List.ofFn fun p : Fin S.length =>
    (p.val, S[p.val], sourceIndex S V p.val, label ((values S V).getD p.val (.init 0)))

private theorem annotate_schedule (S : Schedule) (V : ℕ → Option ℕ) (label : Value → ℕ) :
    schedules (annotate S V label) = S := by
  apply List.ext_getElem
  · simp [annotate]
  · intro n hn hm
    simp [annotate, rowAct]

private theorem annotate_numbered (S : Schedule) (V : ℕ → Option ℕ) (label : Value → ℕ) :
    Numbered (annotate S V label) := by
  intro j hj
  simp [annotate, rowPos]

private theorem annotate_row {S : Schedule} {V : ℕ → Option ℕ} {label : Value → ℕ}
    {r : Row} (hr : r ∈ annotate S V label) :
    ∃ p : ℕ, ∃ hp : p < S.length,
      r = (p, S[p], sourceIndex S V p, label ((values S V).getD p (.init 0))) := by
  obtain ⟨p, hp, he⟩ := List.mem_iff_getElem.mp hr
  exact ⟨p, by simpa [annotate] using hp, by simpa [annotate] using he.symm⟩

private theorem annotate_val {S : Schedule} {V : ℕ → Option ℕ} {label : Value → ℕ}
    {r : Row} (h : r ∈ annotate S V label) :
    rowClass r = label (valAt (annotate S V label) V r) := by
  obtain ⟨p, hp, rfl⟩ := annotate_row h
  simp [rowClass, valAt, annotate_schedule, rowPos]

private theorem annotate_indicates {S : Schedule} {V : ℕ → Option ℕ} {label : Value → ℕ}
    (hV : IsInterpretation S V) : Indicates (annotate S V label) V := by
  intro r hr hw
  obtain ⟨p, hp, rfl⟩ := annotate_row hr
  have hwrite : (action S p).2.2 = false := by
    rw [action, getD_at hp]
    exact hw
  change V p = if sourceIndex S V p = p then none else some (sourceIndex S V p)
  simp only [sourceIndex, hwrite, Bool.false_eq_true, ↓reduceIte]
  cases h : V p with
  | none => simp
  | some q =>
    have hq := (hV p hp hwrite q h).1
    simp [Nat.ne_of_lt hq]

private theorem annotate_reads {S : Schedule} {V : ℕ → Option ℕ} {label : Value → ℕ}
    (hV : IsInterpretation S V) :
    ∀ r ∈ annotate S V label, ReadCheck (annotate S V label) r := by
  let rs := annotate S V label
  have hn := annotate_numbered S V label
  have hi := annotate_indicates (label := label) hV
  have hv : IsInterpretation (schedules rs) V := by simpa [rs, annotate_schedule] using hV
  intro a ha hw
  have he := hi a ha hw
  by_cases h : rowSrc a = rowPos a
  · exact Or.inl h
  · right
    obtain ⟨hp, ha'⟩ := mem_of_index hn ha
    have hSrc : V (rowPos a) = some (rowSrc a) := by simpa [indicated, h] using he
    obtain ⟨hl, hbw, hbx⟩ := hv _ (by simpa using hp)
      (by rw [action_at (rs := rs) hp, ha']; exact hw) _ hSrc
    have hql : rowSrc a < rs.length := hl.trans hp
    let b := rs[rowSrc a]
    have hb : b ∈ rs := List.getElem_mem hql
    have hbpos : rowPos b = rowSrc a := hn _ hql
    have hbSrc : IsSource a b := ⟨hbpos, by omega,
      by simpa only [action_at hql, ← rowWrite_eq, b] using hbw,
      by rw [action_at (rs := rs) hql, action_at (rs := rs) hp, ha'] at hbx; exact hbx⟩
    exact ⟨b, hb, hbSrc, by
      rw [annotate_val hb, annotate_val ha, val_alias hn hi hv ha hb hw hbSrc]⟩

private theorem annotate_check {S : Schedule} {V : ℕ → Option ℕ} {label : Value → ℕ}
    {n : ℕ} (hb : WellFormed (n, S)) (hV : IsInterpretation S V) :
    TraceCheck n (annotate S V label) := by
  have htx : ∀ r ∈ annotate S V label, rowTx r < n := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := annotate_row hr
    exact hb S[p] (List.getElem_mem hp)
  exact ⟨htx, (numbered_iff _ _ htx).mpr (annotate_numbered S V label), annotate_reads hV⟩

private theorem compatible_of_equal {rs qs : List Row} {V W : ℕ → Option ℕ}
    (hn : Numbered rs) (hm : Numbered qs) (hi : Indicates rs V) (hj : Indicates qs W)
    (hv : IsInterpretation (schedules rs) V) (hw : IsInterpretation (schedules qs) W)
    {a b : Row} (ha : a ∈ rs) (hb : b ∈ qs) (hra : Root a) (hrb : Root b)
    (he : valAt rs V a = valAt qs W b)
    (hclass : ∀ u ∈ rs, ∀ v ∈ qs, valAt rs V u = valAt qs W v → rowClass u = rowClass v) :
    ShapeCheck rs qs a b := by
  by_cases hwa : rowWrite a = true
  · rw [eval_write hn ha hwa] at he
    by_cases hwb : rowWrite b = true
    · rw [eval_write hm hb hwb, Value.app.injEq] at he
      refine Or.inr ⟨hwa, hwb, he.1, forall₂_true.mpr he.2.1,
        align_of_map he.2.2 fun u hu v hv' hEq => ?_⟩
      exact hclass u (List.mem_filter.mp (List.mem_filter.mp hu).1).1 v
        (List.mem_filter.mp (List.mem_filter.mp hv').1).1 hEq
    · have hwb' : rowWrite b = false := by simpa using hwb
      have hsrc := hrb.resolve_left hwb
      simp [eval_read hm hb hwb' hj hw, indicated, hsrc] at he
  · have hwa' : rowWrite a = false := by simpa using hwa
    have hsrc := hra.resolve_left hwa
    rw [eval_read hn ha hwa' hi hv] at he
    by_cases hwb : rowWrite b = true
    · simp [eval_write hm hb hwb, indicated, hsrc] at he
    · have hwb' : rowWrite b = false := by simpa using hwb
      have hsrc' := hrb.resolve_left hwb
      exact Or.inl ⟨hwa', hwb', by
        simpa [eval_read hm hb hwb' hj hw, indicated, hsrc, hsrc'] using he⟩

private noncomputable def valueClass (catalog : List Value) (v : Value) : ℕ := by
  classical
  exact catalog.idxOf v

private theorem class_lt {catalog : List Value} {v : Value} (h : v ∈ catalog) :
    valueClass catalog v < catalog.length := by
  classical
  exact List.idxOf_lt_length_of_mem h

private theorem class_inj {catalog : List Value} {u v : Value} (hu : u ∈ catalog)
    (hv : v ∈ catalog) (h : valueClass catalog u = valueClass catalog v) : u = v := by
  classical
  change catalog.idxOf u = catalog.idxOf v at h
  have hu' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
  have hv' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
  have he := congrArg (fun p => catalog.getD p u) h
  rw [getD_at (List.idxOf_lt_length_of_mem hu), getD_at (List.idxOf_lt_length_of_mem hv),
    hu', hv'] at he
  exact he

private theorem val_mem {S : Schedule} {V : ℕ → Option ℕ} {label : Value → ℕ} {r : Row}
    (h : r ∈ annotate S V label) : valAt (annotate S V label) V r ∈ values S V := by
  obtain ⟨p, hp, rfl⟩ := annotate_row h
  have hp' : p < (values S V).length := by simpa [values_length] using hp
  rw [valAt, annotate_schedule]
  change (values S V).getD p (.init 0) ∈ values S V
  rw [getD_at hp']
  exact List.getElem_mem hp'

private theorem pass_complete {i : Inst} (hw : WellFormed i) {V : ℕ → Option ℕ}
    (hV : IsInterpretation i.2 V) {π : List ℕ} (hπ : π.Perm (List.range i.1))
    (he : ∀ x, finalValue i.2 V x =
      finalValue (serial i.2 π) (standard (serial i.2 π)) x) :
    let T := serial i.2 π
    let W := standard T
    let lab := valueClass (values i.2 V ++ values T W)
    Pass i (annotate i.2 V lab, annotate T W lab) := by
  dsimp only
  let S := i.2
  let T := serial i.2 π
  let W := standard T
  let catalog := values S V ++ values T W
  let lab := valueClass catalog
  let r := annotate S V lab
  let q := annotate T W lab
  have hs : schedules r = S := annotate_schedule _ _ _
  have ht : schedules q = T := annotate_schedule _ _ _
  have hr := annotate_numbered S V lab
  have hq := annotate_numbered T W lab
  have hh : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hW := standard_interpretation T
  have hwt : WellFormed (i.1, T) := fun a ha => hw a (mem_serial.mp ha).1
  have hfull : ∀ a ∈ S, a.1 ∈ π := fun a ha =>
    hπ.mem_iff.mpr (List.mem_range.mpr (hw a ha))
  have hblocks (t : ℕ) : BlockCheck r q t := by
    rw [blockCheck_iff, hs, ht, serial_block hh]
    by_cases h : t ∈ π
    · simp only [ite_eq_left h, S]
    · simp [h, txBlock_empty (S := S) (t := t) fun a ha e => h (e ▸ hfull a ha)]
  have hclasses : ∀ a ∈ r, ∀ b ∈ q,
      (rowClass a = rowClass b ↔ valAt r V a = valAt q W b) := by
    intro a ha b hb
    rw [annotate_val ha, annotate_val hb]
    exact ⟨class_inj (List.mem_append_left _ (val_mem ha))
      (List.mem_append_right _ (val_mem hb)), congrArg lab⟩
  have hVr : IsInterpretation (schedules r) V := hs ▸ hV
  have hWq : IsInterpretation (schedules q) W := ht ▸ hW
  refine ⟨align_of_map (f := id) (g := rowAct) (by simpa using hs.symm)
    (fun _ _ _ _ => id), annotate_check hw hV, annotate_check hwt hW,
    (groupCheck_iff hq).mpr (by rw [ht]; exact grouped_serial S hh),
    fun a _ => hblocks (rowTx a), fun a _ => hblocks (rowTx a),
    ?_, ?_, ?_⟩
  · intro a ha
    by_cases hread : rowWrite a = false
    · apply (standardCheck_iff hq ha hread).mpr
      change standard (schedules q) (rowPos a) = indicated a
      rw [ht]
      exact annotate_indicates (label := lab) hW a ha hread
    · exact fun h => (hread h).elim
  · intro a ha b hb hc hra hrb
    exact compatible_of_equal hr hq (annotate_indicates hV) (annotate_indicates hW) hVr hWq
      ha hb hra hrb ((hclasses a ha b hb).mp hc)
      (fun u hu v hv e => (hclasses u hu v hv).mpr e)
  · intro a ha b hb hfa hfb hx
    apply (hclasses a ha b hb).mpr
    rw [← final_of_last hr ha hfa, ← final_of_last hq hb hfb, hs, ht, hx]
    exact he _

open Cslib.Complexity.PolynomialEncoding in
private theorem action_payload_bound {u : Bits} {a : ℕ × ℕ × Bool} (h : bitDecode u = some a) :
    (bitEncode a).length ≤ u.length + 4 := by
  obtain ⟨t, tail, rfl, ht, hh⟩ := decoded_pair_parts h
  obtain ⟨x, w, rfl, hx, hw⟩ := decoded_pair_parts hh
  have natBound (s : Bits) (n : ℕ) (h : bitDecode s = some n) :
      (bitEncode n).length ≤ s.length + 1 := by
    have hn : decodeNat s = n := Option.some.inj h
    rw [BinaryNatEncoding.bitEncode_nat, ← hn,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  have h₁ := natBound _ _ ht
  have h₂ : (bitEncode a.2.1).length ≤ x.length + 1 := natBound _ _ hx
  have h₃ := bool_eq_of_decode hw
  change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++ [a.2.2])).length ≤ _
  simp only [List.length_append, length_delimit, h₃, List.length_singleton]
  omega

open Cslib.Complexity.PolynomialEncoding in
private theorem decoded_action_bound {s : Bits} {i : Inst} (h : bitDecode s = some i)
    {a : ℕ × ℕ × Bool} (ha : a ∈ i.2) : (bitEncode a).length ≤ s.length + 4 := by
  obtain ⟨p, q, rfl, _, hq⟩ := decoded_pair_parts h
  obtain ⟨xs, he, hxs⟩ := decoded_frames hq
  have hb : ∀ {ys bs}, List.Forall₂ (fun s b => bitDecode s = some b) ys bs → a ∈ bs →
      ∃ y ∈ ys, bitDecode y = some a := by
    intro ys bs h
    induction h with
    | nil => simp
    | cons h _ ih =>
      intro ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, by simp, h⟩
      · obtain ⟨y, hy, hd⟩ := ih ha
        exact ⟨y, List.mem_cons_of_mem _ hy, hd⟩
  obtain ⟨y, hy, hd⟩ := hb hxs ha
  have hylen (zs : List Bits) (hm : y ∈ zs) : y.length ≤ (zs.map delimit).flatten.length := by
    induction zs with
    | nil => simp at hm
    | cons z zs ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have := ih hm
        omega
  rw [he, List.length_append]
  have := action_payload_bound hd
  have := hylen _ hy
  omega

private theorem size_le_value (n : ℕ) : n.size ≤ n := by
  apply Nat.size_le.mpr
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem encode_trace_bound {rs : List Row} {B : ℕ}
    (h : ∀ r ∈ rs, (bitEncode r).length ≤ B) :
    (bitEncode rs).length ≤ rs.length * (2 * B + 1) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons a rs ih =>
    have ha := h a (by simp)
    have hrs := ih (fun r hr => h r (by simp [hr]))
    change (delimit (bitEncode a) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem annotate_bound {S : Schedule} {V : ℕ → Option ℕ} {B : ℕ} {catalog : List Value}
    (hv : IsInterpretation S V) (hl : S.length ≤ B)
    (ha : ∀ a ∈ S, (bitEncode a).length ≤ B + 4)
    (hcat : ∀ v ∈ values S V, v ∈ catalog) (hcl : catalog.length ≤ 2 * B) :
    (bitEncode (annotate S V (valueClass catalog))).length ≤ B * (16 * B + 23) := by
  have h := encode_trace_bound (rs := annotate S V (valueClass catalog)) (B := 8 * B + 11) ?_
  · exact h.trans (by
      have he : (annotate S V (valueClass catalog)).length ≤ B := by simpa [annotate] using hl
      rw [show 2 * (8 * B + 11) + 1 = 16 * B + 23 by omega]
      exact Nat.mul_le_mul_right _ he)
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := annotate_row hr
    have hp' : p < (values S V).length := by simpa [values_length] using hp
    have hpos : p.size ≤ B := (size_le_value p).trans (hp.le.trans hl)
    have hsrc : (sourceIndex S V p).size ≤ B := by
      apply (size_le_value _).trans
      unfold sourceIndex
      split
      · omega
      next h =>
        have hread : (action S p).2.2 = false := by simpa using h
        cases he : V p with
        | none => simpa [he] using hp.le.trans hl
        | some q =>
          have hlt := (hv p hp hread q he).1
          simpa [he] using hlt.le.trans (hp.le.trans hl)
    have hclass : (valueClass catalog ((values S V).getD p (.init 0))).size ≤ 2 * B := by
      apply (size_le_value _).trans
      apply (class_lt (hcat _ ?_)).le.trans hcl
      rw [getD_at hp']
      exact List.getElem_mem hp'
    have hac := ha S[p] (List.getElem_mem hp)
    change (delimit (bitEncode p) ++ (delimit (bitEncode S[p]) ++
      (delimit (bitEncode (sourceIndex S V p)) ++
        bitEncode (valueClass catalog ((values S V).getD p (.init 0)))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega

/-! ## Assembling the verifier -/

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def MapCode.subst {f : α → β} {g : β → γ} (hf : MapCode f) (hg : MapCode g) :
    MapCode (fun a => g (f a)) :=
  ⟨fun s => hg.run (hf.run s), hf.poly.comp hg.poly, fun h => hg.valid (hf.valid h)⟩

private def CheckCode.subst {f : α → β} {P : β → Prop} (hf : MapCode f) (hp : CheckCode P) :
    CheckCode (fun a => P (f a)) :=
  ⟨fun s => hp.run (hf.run s), hf.poly.comp hp.poly, fun h => hp.valid (hf.valid h)⟩

private def MapCode.pos {f : α → Row} (hf : MapCode f) : MapCode (fun a => rowPos (f a)) :=
  hf.first

private def MapCode.act {f : α → Row} (hf : MapCode f) : MapCode (fun a => rowAct (f a)) :=
  hf.rest.first

private def MapCode.tx {f : α → Row} (hf : MapCode f) : MapCode (fun a => rowTx (f a)) :=
  hf.act.first

private def MapCode.var {f : α → Row} (hf : MapCode f) : MapCode (fun a => rowVar (f a)) :=
  hf.act.rest.first

private def MapCode.src {f : α → Row} (hf : MapCode f) : MapCode (fun a => rowSrc (f a)) :=
  hf.rest.rest.first

private def MapCode.cls {f : α → Row} (hf : MapCode f) : MapCode (fun a => rowClass (f a)) :=
  hf.rest.rest.rest

private def MapCode.write {f : α → Row} (hf : MapCode f) :
    MapCode (fun a => rowWrite (f a)) :=
  hf.act.rest.rest

private def MapCode.isRead {f : α → Row} (hf : MapCode f) :
    CheckCode (fun a => rowWrite (f a) = false) := by
  let h := (CheckCode.flag hf.write).neg
  exact ⟨h.run, h.poly, fun ha => (h.valid ha).trans (by simp)⟩

private def CheckCode.leNat {f g : α → ℕ} (hf : MapCode f) (hg : MapCode g) :
    CheckCode (fun a => f a ≤ g a) := by
  let h := (CheckCode.ltNat hg hf).neg
  exact ⟨h.run, h.poly, fun ha => (h.valid ha).trans (by simp)⟩

private def CheckCode.eqAct {f g : α → ℕ × ℕ × Bool} (hf : MapCode f) (hg : MapCode g) :
    CheckCode (fun a => f a = g a) := by
  let w := CheckCode.flag hf.rest.rest
  let v := CheckCode.flag hg.rest.rest
  let h := (CheckCode.eqNat hf.first hg.first).conj
    ((CheckCode.eqNat hf.rest.first hg.rest.first).conj ((w.implies v).conj (v.implies w)))
  refine ⟨h.run, h.poly, fun ha => (h.valid ha).trans ?_⟩
  rw [Prod.ext_iff, Prod.ext_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    iff_iff_implies_and_implies.symm.trans Bool.eq_iff_iff.symm

private def MapCode.marker {f : α → ℕ} (h : MapCode f) :
    MapCode (fun a => marker (f a)) :=
  (MapCode.const 0).pair (h.pair (MapCode.const (0, false)) |>.pair (MapCode.const (0, 0)))

private def numberCode {f : α → ℕ} {l : α → List Row} (hf : MapCode f) (hl : MapCode l) :
    CheckCode (fun a => NumberCheck (f a) (l a)) := by
  let i : MapCode (id : (α × Row × Row) → α × Row × Row) := .input
  let a := i.rest.first
  let b := i.rest.rest
  let n := i.first.subst hf
  exact CheckCode.zip (hf.marker.prepend hl) (hl.appendOne hf.marker)
    ((CheckCode.eqNat b.tx n).disj
      (((CheckCode.eqNat a.tx n).conj (CheckCode.eqNat b.pos (.const 0))).disj
        ((CheckCode.eqNat a.tx n).neg.conj
          (CheckCode.eqNat b.pos (a.pos.plus (.const 1))))))

private def sourceCode {f g : α → Row} (hf : MapCode f) (hg : MapCode g) :
    CheckCode (fun a => IsSource (f a) (g a)) :=
  (CheckCode.eqNat hg.pos hf.src).conj ((CheckCode.ltNat hg.pos hf.pos).conj
    ((CheckCode.flag hg.write).conj (CheckCode.eqNat hg.var hf.var)))

private def readCode {l : α → List Row} {f : α → Row} (hl : MapCode l) (hf : MapCode f) :
    CheckCode (fun a => ReadCheck (l a) (f a)) := by
  let i : MapCode (id : (α × Row) → α × Row) := .input
  let a := i.first.subst hf
  let b := i.rest
  exact hf.isRead.implies ((CheckCode.eqNat hf.src hf.pos).disj
    (CheckCode.any hl ((sourceCode a b).conj (CheckCode.eqNat b.cls a.cls))))

private def latestCode {l : α → List Row} {x p : α → ℕ} {f : α → Row}
    (hl : MapCode l) (hx : MapCode x) (hp : MapCode p) (hf : MapCode f) :
    CheckCode (fun a => Latest (l a) (x a) (p a) (f a)) := by
  let i : MapCode (id : (α × Row) → α × Row) := .input
  let b := i.rest
  exact (CheckCode.flag hf.write).conj ((CheckCode.eqNat hf.var hx).conj
    ((CheckCode.ltNat hf.pos hp).conj (CheckCode.all hl
      ((CheckCode.flag b.write).implies ((CheckCode.eqNat b.var (i.first.subst hx)).implies
        ((CheckCode.ltNat b.pos (i.first.subst hp)).implies
          (CheckCode.leNat b.pos (i.first.subst hf).pos)))))))

private def standardCode {l : α → List Row} {f : α → Row} (hl : MapCode l) (hf : MapCode f) :
    CheckCode (fun a => StandardCheck (l a) (f a)) := by
  let i : MapCode (id : (α × Row) → α × Row) := .input
  let a := i.first.subst hf
  let b := i.rest
  exact hf.isRead.implies (((CheckCode.eqNat hf.src hf.pos).conj
    (CheckCode.all hl ((CheckCode.flag b.write).implies
      ((CheckCode.eqNat b.var a.var).implies (CheckCode.leNat a.pos b.pos))))).disj
    (CheckCode.any hl ((CheckCode.eqNat b.pos a.src).conj
      (latestCode (i.first.subst hl) a.var a.pos b))))

private def finalCode {l : α → List Row} {f : α → Row} (hl : MapCode l) (hf : MapCode f) :
    CheckCode (fun a => FinalWrite (l a) (f a)) := by
  let i : MapCode (id : (α × Row) → α × Row) := .input
  let a := i.first.subst hf
  let b := i.rest
  exact (CheckCode.flag hf.write).conj (CheckCode.all hl ((CheckCode.flag b.write).implies
    ((CheckCode.eqNat b.var a.var).implies (CheckCode.leNat b.pos a.pos))))

private def rootCode {f : α → Row} (hf : MapCode f) : CheckCode (fun a => Root (f a)) :=
  (CheckCode.flag hf.write).disj (CheckCode.eqNat hf.src hf.pos)

private def priorCode {l : α → List Row} {f : α → Row} (hl : MapCode l) (hf : MapCode f) :
    MapCode (fun a => prior (l a) (f a)) := by
  let i : MapCode (id : (α × Row) → α × Row) := .input
  let a := i.first.subst hf
  let b := i.rest
  let h := hl.select ((CheckCode.ltNat b.pos a.pos).conj (CheckCode.eqNat b.tx a.tx))
  refine ⟨h.run, h.poly, fun ha => ?_⟩
  rw [h.valid ha]
  congr 1

private def argsCode {l : α → List Row} {f : α → Row} (hl : MapCode l) (hf : MapCode f) :
    MapCode (fun a => priorReads (l a) (f a)) := by
  let i : MapCode (id : (α × Row) → α × Row) := .input
  let h := (priorCode hl hf).select i.rest.isRead
  refine ⟨h.run, h.poly, fun ha => ?_⟩
  rw [h.valid ha]
  congr 1

private def shapeCode {r s : α → List Row} {f g : α → Row}
    (hr : MapCode r) (hs : MapCode s) (hf : MapCode f) (hg : MapCode g) :
    CheckCode (fun a => ShapeCheck (r a) (s a) (f a) (g a)) := by
  let i : MapCode (id : (α × Row × Row) → α × Row × Row) := .input
  let lengths := CheckCode.zip (priorCode hr hf) (priorCode hs hg) CheckCode.truth
  let args := CheckCode.zip (argsCode hr hf) (argsCode hs hg)
    (CheckCode.eqNat i.rest.first.cls i.rest.rest.cls)
  exact (hf.isRead.conj (hg.isRead.conj (CheckCode.eqNat hf.var hg.var))).disj
    ((CheckCode.flag hf.write).conj ((CheckCode.flag hg.write).conj
      ((CheckCode.eqNat hf.tx hg.tx).conj (lengths.conj args))))

private def txRowsCode {l : α → List Row} {t : α → ℕ} (hl : MapCode l) (ht : MapCode t) :
    MapCode (fun a => txRows (l a) (t a)) := by
  let i : MapCode (id : (α × Row) → α × Row) := .input
  let h := hl.select (CheckCode.eqNat i.rest.tx (i.first.subst ht))
  refine ⟨h.run, h.poly, fun he => ?_⟩
  rw [h.valid he]
  congr 1

private def blockCode {r s : α → List Row} {t : α → ℕ}
    (hr : MapCode r) (hs : MapCode s) (ht : MapCode t) :
    CheckCode (fun a => BlockCheck (r a) (s a) (t a)) :=
  let i : MapCode (id : (α × Row × Row) → α × Row × Row) := .input
  CheckCode.zip (txRowsCode hr ht) (txRowsCode hs ht)
    (CheckCode.eqAct i.rest.first.act i.rest.rest.act)

private def groupCode {s : α → List Row} (hs : MapCode s) : CheckCode (fun a => GroupCheck (s a)) :=
  let i : MapCode (id : (((α × Row) × Row) × Row) → (((α × Row) × Row) × Row)) := .input
  let a := i.first.first.rest
  let b := i.first.rest
  let c := i.rest
  CheckCode.all hs (CheckCode.all (MapCode.input.first.subst hs)
    (CheckCode.all (MapCode.input.first.first.subst hs)
      ((CheckCode.ltNat a.pos b.pos).implies ((CheckCode.ltNat b.pos c.pos).implies
        ((CheckCode.eqNat a.tx c.tx).implies (CheckCode.eqNat a.tx b.tx))))))

private def traceCode {n : α → ℕ} {s : α → List Row} (hn : MapCode n) (hs : MapCode s) :
    CheckCode (fun a => TraceCheck (n a) (s a)) :=
  let i : MapCode (id : (α × Row) → α × Row) := .input
  (CheckCode.all hs (CheckCode.ltNat i.rest.tx (i.first.subst hn))).conj
    ((numberCode hn hs).conj (CheckCode.all hs (readCode (i.first.subst hs) i.rest)))

private def classCode {r s : α → List Row} (hr : MapCode r) (hs : MapCode s) :
    CheckCode (fun a => Congruent (r a) (s a)) :=
  let i : MapCode (id : ((α × Row) × Row) → (α × Row) × Row) := .input
  let a := i.first.rest
  let b := i.rest
  let j := i.first.first
  CheckCode.all hr (CheckCode.all (MapCode.input.first.subst hs)
    ((CheckCode.eqNat a.cls b.cls).implies ((rootCode a).implies ((rootCode b).implies
      (shapeCode (j.subst hr) (j.subst hs) a b)))))

private def finalsCode {r s : α → List Row} (hr : MapCode r) (hs : MapCode s) :
    CheckCode (fun a => FinalClasses (r a) (s a)) :=
  let i : MapCode (id : ((α × Row) × Row) → (α × Row) × Row) := .input
  let a := i.first.rest
  let b := i.rest
  let j := i.first.first
  CheckCode.all hr (CheckCode.all (MapCode.input.first.subst hs)
    ((finalCode (j.subst hr) a).implies ((finalCode (j.subst hs) b).implies
      ((CheckCode.eqNat a.var b.var).implies (CheckCode.eqNat a.cls b.cls)))))

end

private def passCode : CheckCode (fun z : Transcript => Pass z.1 z.2) := by
  let i := MapCode.input (α := Transcript)
  let n := i.first.first
  let r := i.rest.first
  let s := i.rest.rest
  let pairArg := MapCode.input (α := Transcript × Row)
  let zipArg := MapCode.input (α := Transcript × (ℕ × ℕ × Bool) × Row)
  let align := CheckCode.zip i.first.rest r
    (CheckCode.eqAct zipArg.rest.first zipArg.rest.rest.act)
  let blocks := blockCode (pairArg.first.subst r) (pairArg.first.subst s) pairArg.rest.tx
  let std := CheckCode.all s (standardCode (pairArg.first.subst s) pairArg.rest)
  let checks := align.conj ((traceCode n r).conj ((traceCode n s).conj ((groupCode s).conj
    ((CheckCode.all r blocks).conj ((CheckCode.all s blocks).conj
      (std.conj ((classCode r s).conj (finalsCode r s))))))))
  refine ⟨checks.run, checks.poly, fun h => (checks.valid h).trans ?_⟩
  constructor <;> rintro ⟨a, b, c, d, e, f, g, h, j⟩ <;> exact ⟨a, b, c, d, e, f, g, h, j⟩

private def checkTranscript (data : Bits) : Bool :=
  (bitDecode (α := Transcript) data).isSome && passCode.run data

private theorem transcriptVerifier_poly :
    IsPolyTime (fun z : Bits × Bits => checkTranscript (delimit z.1 ++ z.2)) := by
  have decodeBoth : PolyDecodable Transcript := by
    repeat first | exact polyDecodable_nat | exact polyDecodable_bool
                 | apply polyDecodable_prod | apply polyDecodable_list
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have packInput : IsPolyTime (fun z : Bits × Bits => delimit z.1 ++ z.2) := by
    apply polyFromRaw (polyPack (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe))
    rintro ⟨x, w⟩
    change delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)) = _
    simp [unframeBits_encode]
  exact packInput.comp (combine Bool.and (decodeBoth id polyId) passCode.poly)

private theorem checkTranscript_iff (x w : Bits) :
    checkTranscript (delimit x ++ w) = true ↔ ∃ i : Inst, ∃ c : List Row × List Row,
      bitDecode x = some i ∧ bitDecode w = some c ∧ Pass i c := by
  simp only [checkTranscript, decode_pair_isSome (α := Inst) (β := List Row × List Row),
    undelimit_delimit,
    firstFrame_delimit, afterFrame_delimit, Option.isSome_some, Bool.true_and]
  cases hx : bitDecode (α := Inst) x with
  | none => simp
  | some i =>
    cases hw : bitDecode (α := List Row × List Row) w with
    | none => simp
    | some c => simp [passCode.valid (decode_packed hx hw)]

private noncomputable def certBound : Polynomial ℕ :=
  open Polynomial in 3 * (X * (16 * X + 23)) + 1

open Cslib.Complexity.PolynomialEncoding in
private theorem certificate_size {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) {V : ℕ → Option ℕ} (hV : IsInterpretation i.2 V)
    {π : List ℕ} (hπ : π.Perm (List.range i.1)) :
    let T := serial i.2 π
    let W := standard T
    let label := valueClass (values i.2 V ++ values T W)
    (bitEncode (annotate i.2 V label, annotate T W label)).length ≤ certBound.eval x.length := by
  dsimp only
  let T := serial i.2 π
  let W := standard T
  let catalog := values i.2 V ++ values T W
  have hs : i.2.length ≤ x.length := decoded_snd_list_length_le hx
  have hperm : T.Perm i.2 := serial_perm (hπ.nodup_iff.mpr List.nodup_range)
    (fun a ha => hπ.mem_iff.mpr (List.mem_range.mpr (hw a ha)))
  have ht := hperm.length_eq.le.trans hs
  have hc : catalog.length ≤ 2 * x.length := by
    simp only [catalog, List.length_append, values_length]
    omega
  have h₁ : (bitEncode (annotate i.2 V (valueClass catalog))).length ≤
      x.length * (16 * x.length + 23) :=
    annotate_bound hV hs (fun _ => decoded_action_bound hx)
      (fun v hv => List.mem_append_left _ hv) hc
  have h₂ : (bitEncode (annotate T W (valueClass catalog))).length ≤
      x.length * (16 * x.length + 23) :=
    annotate_bound (standard_interpretation T) ht
      (fun a ha => decoded_action_bound hx (hperm.subset ha))
      (fun v hv => List.mem_append_right _ hv) hc
  change (delimit (bitEncode (annotate i.2 V (valueClass catalog))) ++
    bitEncode (annotate T W (valueClass catalog))).length ≤ _
  simp only [certBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one, List.length_append, length_delimit]
  omega

/-- **MULTIVERSION SERIALIZABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiversionSerializability_mem_NP :
    multiversionSerializabilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certBound, fun z => checkTranscript (delimit z.1 ++ z.2), transcriptVerifier_poly,
    fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [multiversionSerializabilityDec, hx, checkTranscript_iff]
  | some i =>
    have hdec : multiversionSerializabilityDec x = true ↔
        WellFormed i ∧ MultiversionSerializabilityFeasible i := by
      simp [multiversionSerializabilityDec, hx]
    rw [hdec]
    constructor
    · rintro ⟨hw, V, hv, π, hπ, he⟩
      let T := serial i.2 π
      let W := standard T
      let label := valueClass (values i.2 V ++ values T W)
      let cert : List Row × List Row := (annotate i.2 V label, annotate T W label)
      exact ⟨bitEncode cert, certificate_size hx hw hv hπ, (checkTranscript_iff _ _).mpr
        ⟨i, cert, hx, bitDecode_bitEncode cert, pass_complete hw hv hπ he⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := (checkTranscript_iff _ _).mp hw
      have e : i = j := Option.some.inj (hx.symm.trans hj)
      exact e ▸ pass_sound hc

end MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
