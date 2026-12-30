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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)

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

private theorem numbered_iff (rs : List Row) :
    Numbered rs ↔ rs.map rowPos = List.range rs.length := by
  simp [Numbered, List.ext_getElem_iff]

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
      (prior rs a).length = (prior qs b).length ∧
      (priorReads rs a).map rowClass = (priorReads qs b).map rowClass)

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
  let atRow := fun j => rs.getD j default
  have h := take_indices rs default (p := rs.length) le_rfl
  simp only [List.take_length] at h
  calc
    _ = ((List.range rs.length).filter fun j => decide (j < p)).map atRow := by
      conv_lhs => rw [← h, List.filter_map]
      congr 1
      apply List.filter_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      change decide (rowPos (rs.getD j default) < p) = _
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
  rw [prior_eq hn ha, ← take_indices rs default hp.le, List.filter_map, List.filter_map,
    List.map_map, List.filter_filter]
  have eqp :
      ((List.range (rowPos a)).filter (fun q =>
        (action (schedules rs) q).1 == (rowAct a).1 && !(action (schedules rs) q).2.2)) =
      ((List.range (rowPos a)).filter (fun q =>
        !(rowWrite (rs.getD q default)) && rowTx (rs.getD q default) == rowTx a)) := by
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

private theorem map_agree {α β : Type} {u v : List Row} {f g : Row → α} {h k : Row → β}
    (he : u.map f = v.map g) (hk : ∀ a ∈ u, ∀ b ∈ v, f a = g b → h a = k b) :
    u.map h = v.map k := by
  simp only [List.ext_getElem_iff, List.length_map, List.getElem_map] at he ⊢
  exact ⟨he.1, fun i hi hj => hk _ (List.getElem_mem hi) _ (List.getElem_mem hj) (he.2 i hi hj)⟩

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
            rw [eval_write hr ha haw, eval_write hq hb hbw, ht, hnum]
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

private abbrev Inst := MultiversionSerializabilityInstance
private abbrev Transcript := Inst × List Row × List Row

private def TraceCheck (n : ℕ) (rs : List Row) : Prop :=
  (∀ a ∈ rs, rowTx a < n) ∧ rs.map rowPos = List.range rs.length ∧ (∀ a ∈ rs, ReadCheck rs a)

private def Pass (i : Inst) (c : List Row × List Row) : Prop :=
  i.2 = schedules c.1 ∧ TraceCheck i.1 c.1 ∧ TraceCheck i.1 c.2 ∧ GroupCheck c.2 ∧
    (∀ r ∈ c.1 ++ c.2, txBlock (schedules c.1) (rowTx r) = txBlock (schedules c.2) (rowTx r)) ∧
    (∀ r ∈ c.2, StandardCheck c.2 r) ∧ Congruent c.1 c.2 ∧ FinalClasses c.1 c.2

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
  obtain ⟨hs, ⟨hl, hn, hr⟩, ⟨hk, hm, hq⟩, hg, hb, hstd, hclass, hfinal⟩ := h
  have hnr := (numbered_iff _).mpr hn
  have hnq := (numbered_iff _).mpr hm
  have hblocks (t : ℕ) : txBlock (schedules c.1) t = txBlock (schedules c.2) t := by
    by_cases ha : ∃ r ∈ c.1 ++ c.2, rowTx r = t
    · obtain ⟨r, hr, rfl⟩ := ha
      exact hb r hr
    · rw [txBlock_empty, txBlock_empty]
      · rintro a ha' he
        obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha'
        exact ha ⟨r, List.mem_append_right _ hr', he⟩
      · rintro a ha' he
        obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha'
        exact ha ⟨r, List.mem_append_left _ hr', he⟩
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
  exact ⟨htx, (numbered_iff _).mp (annotate_numbered S V label), annotate_reads hV⟩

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
      refine Or.inr ⟨hwa, hwb, he.1, he.2.1, map_agree he.2.2 fun u hu v hv' hEq => ?_⟩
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
  have hblocks (t : ℕ) : txBlock (schedules r) t = txBlock (schedules q) t := by
    rw [hs, ht, serial_block hh]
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
  refine ⟨hs.symm, annotate_check hw hV, annotate_check hwt hW,
    (groupCheck_iff hq).mpr (by rw [ht]; exact grouped_serial S hh),
    fun a _ => hblocks (rowTx a), ?_, ?_, ?_⟩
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

/-! ## Encoded length of the two annotations built for completeness -/

private theorem annotate_bound {S : Schedule} {V : ℕ → Option ℕ} {B : ℕ} {catalog : List Value}
    (hv : IsInterpretation S V) (hl : S.length ≤ B)
    (ha : ∀ a ∈ S, (bitEncode a).length ≤ B)
    (hcat : ∀ v ∈ values S V, v ∈ catalog) (hcl : catalog.length ≤ 2 * B) :
    (bitEncode (annotate S V (valueClass catalog))).length ≤ B * (16 * B + 7) := by
  have h := PolyRaw.length_encode_list_le (annotate S V (valueClass catalog)) (8 * B + 3) ?_
  · exact h.trans (by
      have he : (annotate S V (valueClass catalog)).length ≤ B := by simpa [annotate] using hl
      rw [show 2 * (8 * B + 3) + 1 = 16 * B + 7 by omega]
      exact Nat.mul_le_mul_right _ he)
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := annotate_row hr
    have hp' : p < (values S V).length := by simpa [values_length] using hp
    have hpos : p.size ≤ B := (size_le_self p).trans (hp.le.trans hl)
    have hsrc : (sourceIndex S V p).size ≤ B := by
      apply (size_le_self _).trans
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
      apply (size_le_self _).trans
      apply (class_lt (hcat _ ?_)).le.trans hcl
      rw [getD_at hp']
      exact List.getElem_mem hp'
    have hac := ha S[p] (List.getElem_mem hp)
    change (delimit (bitEncode p) ++ (delimit (bitEncode S[p]) ++
      (delimit (bitEncode (sourceIndex S V p)) ++
        bitEncode (valueClass catalog ((values S V).getD p (.init 0)))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega

private noncomputable def certBound : Polynomial ℕ :=
  open Polynomial in 3 * (X * (16 * X + 7)) + 1

private theorem certificate_size {i : Inst} (hw : WellFormed i) {V : ℕ → Option ℕ}
    (hV : IsInterpretation i.2 V) {π : List ℕ} (hπ : π.Perm (List.range i.1)) :
    let T := serial i.2 π
    let W := standard T
    let label := valueClass (values i.2 V ++ values T W)
    (bitEncode (annotate i.2 V label, annotate T W label)).length ≤
      certBound.eval (bitEncode i).length := by
  dsimp only
  let T := serial i.2 π
  let W := standard T
  let catalog := values i.2 V ++ values T W
  let B := (bitEncode i).length
  have hs : i.2.length ≤ B :=
    (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_snd_le i)
  have ha : ∀ a ∈ i.2, (bitEncode a).length ≤ B := fun _ h =>
    (PolyRaw.length_encode_mem_le h).trans (PolyRaw.length_encode_snd_le i)
  have hperm : T.Perm i.2 := serial_perm (hπ.nodup_iff.mpr List.nodup_range)
    (fun a ha => hπ.mem_iff.mpr (List.mem_range.mpr (hw a ha)))
  have ht := hperm.length_eq.le.trans hs
  have hc : catalog.length ≤ 2 * B := by
    simp only [catalog, List.length_append, values_length]
    omega
  have h₁ := annotate_bound hV hs ha (catalog := catalog) (fun _ h => List.mem_append_left _ h) hc
  have h₂ := annotate_bound (standard_interpretation T) ht (fun a h => ha a (hperm.subset h))
    (catalog := catalog) (fun _ h => List.mem_append_right _ h) hc
  rw [PolyRaw.length_encode_prod]
  dsimp only [B, catalog, W, T] at h₁ h₂
  simp only [certBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

/-! ## Polynomial time on decoded schedules -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem poly_pass : PolyRaw (fun z : Transcript => decide (Pass z.1 z.2)) := by
  have imp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  unfold Pass TraceCheck GroupCheck ReadCheck IsSource StandardCheck Latest Congruent Root
    ShapeCheck FinalClasses FinalWrite txBlock schedules priorReads prior rowWrite rowTx rowVar
    rowAct rowClass rowPos rowSrc
  simp only [Bool.decide_and, Bool.decide_or, imp, List.decide_forall_mem, List.decide_exists_mem,
    Bool.beq_eq_decide_eq, Bool.decide_eq_true, Bool.decide_eq_false]
  fun_prop

/-- **MULTIVERSION SERIALIZABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiversionSerializability_mem_NP :
    multiversionSerializabilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MultiversionSerializabilityFeasible i)
    ?_ ?_ ?_ ?_ ?_ poly_pass (fun _ _ h => pass_sound (of_decide_eq_true h)) certBound ?_
  · repeat first | exact polyCanonical_nat | exact polyCanonical_bool
                 | apply polyCanonical_prod | apply polyCanonical_list
  · repeat first | exact polyDecodable_nat | exact polyDecodable_bool
                 | apply polyDecodable_prod | apply polyDecodable_list
  · repeat first | exact polyCanonical_nat | exact polyCanonical_bool
                 | apply polyCanonical_prod | apply polyCanonical_list
  · repeat first | exact polyDecodable_nat | exact polyDecodable_bool
                 | apply polyDecodable_prod | apply polyDecodable_list
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [multiversionSerializabilityDec, hx]
  · rintro i ⟨hw, V, hv, π, hπ, he⟩
    exact ⟨_, decide_eq_true (pass_complete hw hv hπ he), certificate_size hw hv hπ⟩

end MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
