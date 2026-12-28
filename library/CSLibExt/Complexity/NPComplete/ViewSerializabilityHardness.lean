/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ViewSerializabilityDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to VIEW SERIALIZABILITY

## Main results

* `satDec_polyManyOneRed_viewSerializability`: SAT reduces to VIEW SERIALIZABILITY by a
  polynomial-time many-one reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ViewSerializability

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability

/-! ### Values of schedules whose transactions only read or only write -/

-- Every element of a list together with the list of the elements before it.
private def withPrefix {α : Type*} : List α → List (List α × α)
  | [] => []
  | a :: l => ([], a) :: (withPrefix l).map fun e => (a :: e.1, e.2)

private theorem withPrefix_eq {α : Type*} (d : α) (l : List α) :
    withPrefix l = (List.range l.length).map fun p => (l.take p, l.getD p d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [withPrefix, ih, List.length_cons, List.range_succ_eq_map]
    simp [Function.comp_def]

private theorem withPrefix_append {α : Type*} (l₁ l₂ : List α) :
    withPrefix (l₁ ++ l₂) = withPrefix l₁ ++ (withPrefix l₂).map fun e => (l₁ ++ e.1, e.2) := by
  induction l₁ with
  | nil => simp [withPrefix]
  | cons a l ih =>
    simp only [List.cons_append, withPrefix, ih, List.map_append, List.map_map]
    rfl

private theorem map_snd_withPrefix {α : Type*} (l : List α) : (withPrefix l).map Prod.snd = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [withPrefix, Function.comp_def, ih]

private theorem filter_range_map_eq {α β : Type*} (d : α) (P : α → Bool) (l : List α)
    (f : List α → α → β) :
    ((List.range l.length).filter fun p => P (l.getD p d)).map
        (fun p => f (l.take p) (l.getD p d)) =
      ((withPrefix l).filter fun e => P e.2).map fun e => f e.1 e.2 := by
  rw [withPrefix_eq d, List.filter_map, List.map_map]
  rfl

private theorem foldl_snoc_take {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β) :
    (l.foldl (fun vals a => vals ++ [f vals a]) acc).take acc.length = acc ∧
      (l.foldl (fun vals a => vals ++ [f vals a]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (acc ++ [f acc a])
    rw [List.foldl_cons]
    refine ⟨?_, by rw [h2]; simp; omega⟩
    have h := congrArg (List.take acc.length) h1
    rwa [List.take_take, Nat.min_eq_left (by simp), List.take_left' (by simp)] at h

private theorem values_spec (S : Schedule) (V : ℕ → Option ℕ) (p : ℕ) (hp : p < S.length) :
    (values S V).take p = ((S.take p).foldl (fun vals a => vals ++ [stepValue S V vals a]) []) ∧
      (values S V)[p]? = some (stepValue S V ((values S V).take p) S[p]) := by
  have hS : S = S.take p ++ S[p] :: S.drop (p + 1) := by simp
  set A := (S.take p).foldl (fun vals a => vals ++ [stepValue S V vals a]) [] with hA
  have hAl : A.length = p := by
    have := (foldl_snoc_take (stepValue S V) (S.take p) []).2
    simp only [List.length_nil, List.length_take, Nat.zero_add] at this
    rw [hA, this]
    omega
  set B := A ++ [stepValue S V A S[p]] with hB
  have hR : values S V =
      (S.drop (p + 1)).foldl (fun vals a => vals ++ [stepValue S V vals a]) B := by
    have e : values S V = S.foldl (fun vals a => vals ++ [stepValue S V vals a]) [] := rfl
    rw [e]
    conv_lhs => arg 3; rw [hS]
    rw [List.foldl_append, List.foldl_cons]
  have hT := (foldl_snoc_take (stepValue S V) (S.drop (p + 1)) B).1
  rw [← hR] at hT
  have hBl : B.length = p + 1 := by simp [hB, hAl]
  have htake : (values S V).take p = A := by
    have h := congrArg (List.take p) hT
    rwa [List.take_take, Nat.min_eq_left (by omega), hB, List.take_left' hAl] at h
  refine ⟨htake, ?_⟩
  rw [htake]
  have h := congrArg (fun l => l[p]?) hT
  rw [List.getElem?_take_of_lt (by omega)] at h
  rw [h, hB, List.getElem?_append_right (by omega), hAl, Nat.sub_self]
  rfl

-- The values computed before a position `q` of the schedule are exactly `q` values.
private theorem values_take_length {S : Schedule} (V : ℕ → Option ℕ) {q : ℕ}
    (hq : q ≤ S.length) : ((values S V).take q).length = q := by
  have hv : (values S V).length = S.length := by
    unfold values
    simpa using (foldl_snoc_take (stepValue S V) S []).2
  rw [List.length_take, hv]
  omega

-- The last position of a write of item `x` in `P`.
private def lastW (P : Schedule) (x : ℕ) : Option ℕ :=
  ((List.range P.length).filter fun q => (action P q).2.2 && (action P q).2.1 == x).getLast?

-- The value of the action `a` after the actions `P`, when no transaction both reads and writes.
private def val (P : Schedule) (a : ℕ × ℕ × Bool) : Value :=
  if a.2.2 then .app a.1 (P.filter fun b => b.1 == a.1).length []
  else match lastW P a.2.1 with
    | none => .init a.2.1
    | some q => .app (action P q).1 ((P.take q).filter fun b => b.1 == (action P q).1).length []

-- No transaction both reads and writes.
private def Pure (S : Schedule) : Prop := ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2.2 = b.2.2

private theorem action_take {S : Schedule} {p q : ℕ} (hq : q < p) :
    action (S.take p) q = action S q := by
  unfold action
  by_cases h : q < S.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem mem_lastW {P : Schedule} {x q : ℕ} (h : lastW P x = some q) :
    q < P.length ∧ (action P q).2.2 = true ∧ (action P q).2.1 = x := by
  have hm := List.mem_of_getLast? h
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2⟩

private theorem standard_eq_lastW {S : Schedule} {p : ℕ} (hp : p ≤ S.length) :
    standard S p = lastW (S.take p) (action S p).2.1 := by
  unfold standard lastW
  rw [List.length_take, Nat.min_eq_left hp]
  congr 1
  refine List.filter_congr fun q hq => ?_
  rw [action_take (List.mem_range.1 hq)]

private theorem values_write {S : Schedule} (hS : Pure S) (V : ℕ → Option ℕ) {q : ℕ}
    (hq : q < S.length) (hw : S[q].2.2 = true) :
    (values S V)[q]? = some (.app S[q].1 ((S.take q).filter fun b => b.1 == S[q].1).length []) := by
  rw [(values_spec S V q hq).2]
  have hl : ((values S V).take q).length = q := values_take_length V hq.le
  simp only [stepValue, hw, ite_true, hl]
  congr 2
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro r hr
  have hr' := List.mem_range.1 hr
  rw [show action _ _ = _ from List.getD_eq_getElem _ _ (by omega)]
  have := hS S[r] (List.getElem_mem _) S[q] (List.getElem_mem _)
  by_cases h : S[r].1 = S[q].1
  · simp [h, this h, hw]
  · simp [h]

private theorem values_pure {S : Schedule} (hS : Pure S) {p : ℕ} (hp : p < S.length) :
    (values S (standard S))[p]? = some (val (S.take p) S[p]) := by
  by_cases hw : S[p].2.2 = true
  · rw [values_write hS _ hp hw]
    simp [val, hw]
  · have hr : S[p].2.2 = false := by simpa using hw
    rw [(values_spec S _ p hp).2]
    have hl : ((values S (standard S)).take p).length = p := values_take_length _ hp.le
    simp only [stepValue, hr, Bool.false_eq_true, ite_false, hl, val]
    rw [standard_eq_lastW hp.le, show action _ _ = _ from List.getD_eq_getElem _ _ hp]
    cases h : lastW (S.take p) S[p].2.1 with
    | none => rfl
    | some q =>
      obtain ⟨hq, hqw, -⟩ := mem_lastW h
      rw [List.length_take, Nat.min_eq_left hp.le] at hq
      dsimp only
      rw [action_take hq, show action _ _ = _ from List.getD_eq_getElem _ _ (by omega)] at hqw ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hq,
        values_write hS _ (by omega) hqw, Option.getD_some, List.take_take,
        Nat.min_eq_left hq.le]

private theorem readValues_pure {S : Schedule} (hS : Pure S) (t : ℕ) :
    readValues S t = ((withPrefix S).filter fun e => e.2.1 == t && !e.2.2.2).map
      fun e => val e.1 e.2 := by
  have key := filter_range_map_eq (0, 0, false) (fun a => a.1 == t && !a.2.2) S val
  rw [← key]
  unfold readValues action
  refine List.map_congr_left fun p hp => ?_
  have hp' := List.mem_range.1 (List.mem_filter.1 hp).1
  rw [List.getD_eq_getElem?_getD, values_pure hS hp', Option.getD_some,
    List.getD_eq_getElem _ _ hp']

private theorem finalValue_pure {S : Schedule} (hS : Pure S) (x : ℕ) :
    finalValue S (standard S) x = match lastW S x with
      | none => .init x
      | some q =>
        .app (action S q).1 ((S.take q).filter fun b => b.1 == (action S q).1).length [] := by
  unfold finalValue
  change (match lastW S x with
    | none => Value.init x
    | some q => (values S (standard S)).getD q (.init x)) = _
  cases h : lastW S x with
  | none => rfl
  | some q =>
    obtain ⟨hq, hw, -⟩ := mem_lastW h
    dsimp only
    rw [show action _ _ = _ from List.getD_eq_getElem _ _ hq] at hw ⊢
    rw [List.getD_eq_getElem?_getD, values_write hS _ hq hw, Option.getD_some]

/-! ### Serial schedules -/

-- The actions of transaction `t`, in schedule order.
private def blk (S : Schedule) (t : ℕ) : Schedule := S.filter fun a => a.1 == t

-- The last transaction of `L` that writes item `z` in `S`.
private def lastWriter (S : Schedule) (L : List ℕ) (z : ℕ) : Option ℕ :=
  (L.filter fun u => decide ((u, z, true) ∈ S)).getLast?

private theorem lastW_append (A B : Schedule) (x : ℕ) :
    lastW (A ++ B) x = match lastW B x with
      | some q => some (A.length + q)
      | none => lastW A x := by
  unfold lastW
  rw [List.length_append, List.range_add, List.filter_append, List.filter_map,
    List.getLast?_append]
  have hA : ((List.range A.length).filter fun q => (action (A ++ B) q).2.2 &&
      (action (A ++ B) q).2.1 == x) =
      (List.range A.length).filter fun q => (action A q).2.2 && (action A q).2.1 == x := by
    refine List.filter_congr fun q hq => ?_
    have hq := List.mem_range.1 hq
    unfold action
    rw [List.getD_append _ _ _ _ hq]
  have hB : ((List.range B.length).filter ((fun q => (action (A ++ B) q).2.2 &&
      (action (A ++ B) q).2.1 == x) ∘ fun q => A.length + q)) =
      (List.range B.length).filter fun q => (action B q).2.2 && (action B q).2.1 == x := by
    refine List.filter_congr fun q hq => ?_
    unfold action
    simp only [Function.comp_apply]
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rw [hA, hB, List.getLast?_map]
  cases ((List.range B.length).filter fun q => (action B q).2.2 && (action B q).2.1 == x).getLast?
    <;> rfl

private theorem lastW_eq_none {B : Schedule} {x : ℕ} (hB : ∀ b ∈ B, b.2.2 = true → b.2.1 ≠ x) :
    lastW B x = none := by
  unfold lastW
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  intro q hq
  have hq := List.mem_range.1 hq
  rw [show action _ _ = _ from List.getD_eq_getElem _ _ hq]
  have := hB _ (List.getElem_mem hq)
  by_cases h : B[q].2.2 = true
  · simp [h, this h]
  · simp [h]

private theorem val_append_reads (A B : Schedule) (a : ℕ × ℕ × Bool) (ha : a.2.2 = false)
    (hnone : lastW B a.2.1 = none) : val (A ++ B) a = val A a := by
  simp only [val, ha, Bool.false_eq_true, ite_false, lastW_append, hnone]
  cases h : lastW A a.2.1 with
  | none => rfl
  | some q =>
    obtain ⟨hq, -, -⟩ := mem_lastW h
    dsimp only
    have hq' : action (A ++ B) q = action A q := by
      unfold action
      rw [List.getD_append _ _ _ _ hq]
    rw [hq', List.take_append_of_le_length hq.le]

private theorem getLast?_filter_range (p : ℕ → Bool) (n q : ℕ) :
    ((List.range n).filter p).getLast? = some q ↔
      q < n ∧ p q = true ∧ ∀ r, q < r → r < n → p r = false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hn : p n = true
    · simp only [List.filter_singleton, hn, Bool.cond_true]
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      simp only [List.getLast?_singleton, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, hn, fun r h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3⟩
        by_contra hne
        have := h3 n (by omega) (by omega)
        rw [hn] at this
        exact absurd this (by simp)
    · have hn' : p n = false := by simpa using hn
      simp only [List.filter_singleton, hn', Bool.cond_false, List.append_nil]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun r h4 h5 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h5 with h | h
        · exact h3 r h4 h
        · rw [h]; exact hn'
      · rintro ⟨h1, h2, h3⟩
        have hq : q ≠ n := by rintro rfl; rw [hn'] at h2; exact absurd h2 (by simp)
        exact ⟨by omega, h2, fun r h4 h5 => h3 r h4 (by omega)⟩

private theorem mem_of_mem_withPrefix {α : Type*} {l : List α} {e : List α × α}
    (he : e ∈ withPrefix l) :
    e.2 ∈ l ∧ ∀ b ∈ e.1, b ∈ l := by
  rw [withPrefix_eq e.2] at he
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 he
  have hp := List.mem_range.1 hp
  rw [← hpe]
  refine ⟨by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _,
    fun b hb => List.mem_of_mem_take hb⟩

private theorem lastW_blk {S : Schedule} (hnd : S.Nodup) {u z : ℕ} (hw : (u, z, true) ∈ S) :
    lastW (blk S u) z = some ((blk S u).idxOf (u, z, true)) := by
  have hm : (u, z, true) ∈ blk S u := List.mem_filter.2 ⟨hw, by simp⟩
  have hnd' : (blk S u).Nodup := hnd.filter _
  have hi := List.idxOf_lt_length_of_mem hm
  unfold lastW
  rw [getLast?_filter_range]
  refine ⟨hi, ?_, fun r h1 h2 => ?_⟩
  · rw [show action _ _ = _ from List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
    simp
  · rw [show action _ _ = _ from List.getD_eq_getElem _ _ h2]
    by_contra hc
    have hc' : (blk S u)[r].2.2 = true ∧ (blk S u)[r].2.1 = z := by simpa using hc
    have hr1 : (blk S u)[r].1 = u := by
      have := (List.mem_filter.1 (List.getElem_mem h2)).2
      simpa using this
    have heq : (blk S u)[r] = (u, z, true) := by
      rcases h : (blk S u)[r] with ⟨a, b, c⟩
      rw [h] at hc' hr1
      simp_all
    have := hnd'.idxOf_getElem r h2
    rw [heq] at this
    omega

private theorem val_flatMap {S : Schedule} (hnd : S.Nodup) {L : List ℕ} (hL : L.Nodup)
    {a : ℕ × ℕ × Bool} (ha : a.2.2 = false) :
    val (L.flatMap (blk S)) a = match lastWriter S L a.2.1 with
      | none => .init a.2.1
      | some u => .app u ((blk S u).idxOf (u, a.2.1, true)) [] := by
  induction L using List.reverseRecOn with
  | nil => simp [val, ha, lastW, lastWriter]
  | append_singleton L u ih =>
    have hL' : L.Nodup := hL.sublist (List.sublist_append_left _ _)
    have hu : u ∉ L := by
      intro h
      have := List.nodup_append.1 hL
      exact this.2.2 u h u (List.mem_singleton_self u) rfl
    rw [List.flatMap_append, List.flatMap_singleton]
    by_cases hw : (u, a.2.1, true) ∈ S
    · have hlw : lastWriter S (L ++ [u]) a.2.1 = some u := by
        simp [lastWriter, List.filter_append, hw]
      rw [hlw]
      simp only [val, ha, Bool.false_eq_true, ite_false, lastW_append, lastW_blk hnd hw]
      have hm : (u, a.2.1, true) ∈ blk S u := List.mem_filter.2 ⟨hw, by simp⟩
      have hi := List.idxOf_lt_length_of_mem hm
      have hact : action (L.flatMap (blk S) ++ blk S u)
          ((L.flatMap (blk S)).length + (blk S u).idxOf (u, a.2.1, true)) = (u, a.2.1, true) := by
        unfold action
        rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
      rw [hact]
      simp only
      congr 1
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
        List.filter_append]
      have h1 : (L.flatMap (blk S)).filter (fun b => b.1 == u) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        obtain ⟨v, hv, hbv⟩ := List.mem_flatMap.1 hb
        have : b.1 = v := by simpa using (List.mem_filter.1 hbv).2
        simp only [beq_iff_eq]
        rintro rfl
        exact hu (this ▸ hv)
      have h2 : ((blk S u).take ((blk S u).idxOf (u, a.2.1, true))).filter (fun b => b.1 == u) =
          (blk S u).take ((blk S u).idxOf (u, a.2.1, true)) := by
        rw [List.filter_eq_self]
        intro b hb
        simpa using (List.mem_filter.1 (List.mem_of_mem_take hb)).2
      rw [h1, h2, List.nil_append, List.length_take, Nat.min_eq_left hi.le]
    · have hlw : lastWriter S (L ++ [u]) a.2.1 = lastWriter S L a.2.1 := by
        simp [lastWriter, List.filter_append, hw]
      rw [hlw, ← ih hL']
      refine val_append_reads _ _ _ ha (lastW_eq_none fun b hb hbw hbz => hw ?_)
      have hb1 : b.1 = u := by simpa using (List.mem_filter.1 hb).2
      have : b = (u, a.2.1, true) := by
        rcases b with ⟨x, y, w⟩
        simp_all
      exact this ▸ (List.mem_filter.1 hb).1

private theorem pure_serial {S : Schedule} (hS : Pure S) (π : List ℕ) : Pure (serial S π) := by
  intro a ha b hb
  have mem : ∀ c ∈ serial S π, c ∈ S := fun c hc => by
    obtain ⟨t, -, hc⟩ := List.mem_flatMap.1 hc
    exact (List.mem_filter.1 hc).1
  exact hS a (mem a ha) b (mem b hb)

private theorem filter_withPrefix_three {α : Type*} (A B C : List α) (P : α → Bool)
    (hA : ∀ a ∈ A, P a = false) (hB : ∀ b ∈ B, P b = true) (hC : ∀ c ∈ C, P c = false) :
    (withPrefix (A ++ (B ++ C))).filter (fun e => P e.2) =
      (withPrefix B).map fun e => (A ++ e.1, e.2) := by
  rw [withPrefix_append, withPrefix_append]
  simp only [List.filter_append, List.filter_map, List.map_append, Function.comp_def]
  have h1 : (withPrefix A).filter (fun e => P e.2) = [] :=
    List.filter_eq_nil_iff.2 fun e he => by simp [hA _ (mem_of_mem_withPrefix he).1]
  have h2 : (withPrefix B).filter (fun e => P e.2) = withPrefix B :=
    List.filter_eq_self.2 fun e he => hB _ (mem_of_mem_withPrefix he).1
  have h3 : (withPrefix C).filter (fun e => P e.2) = [] :=
    List.filter_eq_nil_iff.2 fun e he => by simp [hC _ (mem_of_mem_withPrefix he).1]
  rw [h1, h2, h3]
  simp

private theorem readValues_serial {S : Schedule} (hS : Pure S) (hnd : S.Nodup) {π : List ℕ}
    (hπ : π.Nodup) {t : ℕ} (ht : t ∈ π) (hr : ∀ a ∈ S, a.1 = t → a.2.2 = false) :
    readValues (serial S π) t = (blk S t).map fun a =>
      match lastWriter S (π.takeWhile (· ≠ t)) a.2.1 with
      | none => .init a.2.1
      | some u => .app u ((blk S u).idxOf (u, a.2.1, true)) [] := by
  obtain ⟨π₁, π₂, rfl⟩ := List.append_of_mem ht
  have hn := List.nodup_append.1 hπ
  have h1 : t ∉ π₁ := fun h => hn.2.2 t h t List.mem_cons_self rfl
  have h2 : t ∉ π₂ := (List.nodup_cons.1 hn.2.1).1
  have htw : (π₁ ++ t :: π₂).takeWhile (· ≠ t) = π₁ := by
    rw [List.takeWhile_append_of_pos (fun x hx => by
      simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact h1 hx)]
    simp
  rw [htw, readValues_pure (pure_serial hS _)]
  have hser : serial S (π₁ ++ t :: π₂) =
      π₁.flatMap (blk S) ++ (blk S t ++ π₂.flatMap (blk S)) := by
    change (π₁ ++ t :: π₂).flatMap (blk S) = _
    rw [List.flatMap_append, List.flatMap_cons]
  have hfilt := filter_withPrefix_three (π₁.flatMap (blk S)) (blk S t) (π₂.flatMap (blk S))
    (fun a => a.1 == t && !a.2.2)
    (fun a ha => by
      obtain ⟨v, hv, hav⟩ := List.mem_flatMap.1 ha
      have : a.1 = v := by simpa using (List.mem_filter.1 hav).2
      have : a.1 ≠ t := fun h => h1 (h ▸ this ▸ hv)
      simp [this])
    (fun b hb => by
      have h3 : b.1 = t := by simpa using (List.mem_filter.1 hb).2
      simp [h3, hr b (List.mem_filter.1 hb).1 h3])
    (fun c hc => by
      obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.1 hc
      have : c.1 = v := by simpa using (List.mem_filter.1 hcv).2
      have : c.1 ≠ t := fun h => h2 (h ▸ this ▸ hv)
      simp [this])
  rw [hser, hfilt, List.map_map]
  conv_rhs => rw [← map_snd_withPrefix (blk S t), List.map_map]
  refine List.map_congr_left fun e he => ?_
  have hm := mem_of_mem_withPrefix he
  have h3 : e.2.1 = t := by simpa using (List.mem_filter.1 hm.1).2
  have hread := hr e.2 (List.mem_filter.1 hm.1).1 h3
  simp only [Function.comp_apply]
  rw [val_append_reads _ _ _ hread (lastW_eq_none fun b hb hbw => ?_), val_flatMap hnd hn.1 hread]
  have hb' := hm.2 b hb
  have : b.1 = t := by simpa using (List.mem_filter.1 hb').2
  rw [hr b (List.mem_filter.1 hb').1 this] at hbw
  exact absurd hbw (by simp)

private theorem finalValue_serial {S : Schedule} (hS : Pure S) (hnd : S.Nodup) {π : List ℕ}
    (hπ : π.Nodup) (x : ℕ) :
    finalValue (serial S π) (standard (serial S π)) x = match lastWriter S π x with
      | none => .init x
      | some u => .app u ((blk S u).idxOf (u, x, true)) [] := by
  rw [finalValue_pure (pure_serial hS _)]
  have := val_flatMap (a := (0, x, false)) hnd hπ rfl
  simp only [val, Bool.false_eq_true, ite_false] at this
  exact this

/-! ### Schedules made of write-read pairs -/

-- The requirement `(w, r, z)`: transaction `w` writes item `z`, then transaction `r` reads it.
private def pairBlock (q : ℕ × ℕ × ℕ) : Schedule := [(q.1, q.2.2, true), (q.2.1, q.2.2, false)]

-- The requirements in order, then transaction `F` writing every item of `Z`.
private def pairSchedule (reqs : List (ℕ × ℕ × ℕ)) (F : ℕ) (Z : List ℕ) : Schedule :=
  reqs.flatMap pairBlock ++ Z.map fun z => (F, z, true)

private theorem count_eq_idxOf {S P Q : Schedule} {b : ℕ × ℕ × Bool} (hnd : S.Nodup)
    (h : S = P ++ b :: Q) :
    (P.filter fun a => a.1 == b.1).length = (blk S b.1).idxOf b := by
  have hb : b ∉ P := by
    rw [h] at hnd
    exact fun hm => (List.nodup_append.1 hnd).2.2 b hm b List.mem_cons_self rfl
  unfold blk
  rw [h, List.filter_append, List.filter_cons_of_pos (by simp),
    List.idxOf_append_of_notMem (fun hm => hb (List.mem_filter.1 hm).1), List.idxOf_cons_self,
    Nat.add_zero]

private theorem withPrefix_pairBlock (q : ℕ × ℕ × ℕ) :
    withPrefix (pairBlock q) =
      [([], (q.1, q.2.2, true)), ([(q.1, q.2.2, true)], (q.2.1, q.2.2, false))] :=
  rfl

private theorem readValues_pairs_aux {S : Schedule} (hnd : S.Nodup) (t : ℕ) (rs : List (ℕ × ℕ × ℕ))
    (R : Schedule) (hS : S = rs.flatMap pairBlock ++ R) :
    ((withPrefix (rs.flatMap pairBlock)).filter fun e => e.2.1 == t && !e.2.2.2).map
      (fun e => val e.1 e.2) =
      (rs.filter fun q => q.2.1 == t).map fun q =>
        .app q.1 ((blk S q.1).idxOf (q.1, q.2.2, true)) [] := by
  induction rs using List.reverseRecOn generalizing R with
  | nil => rfl
  | append_singleton rs q ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at hS ⊢
    rw [withPrefix_append, List.filter_append, List.map_append, ih (pairBlock q ++ R)
      (by rw [hS, List.append_assoc]), List.filter_append, List.map_append, withPrefix_pairBlock]
    congr 1
    by_cases hq : q.2.1 = t
    · simp only [List.map_cons, List.map_nil, List.filter_cons, List.append_nil, hq,
        beq_self_eq_true,
        Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_self,
        ite_true, List.filter_nil, List.map_cons, List.map_nil]
      congr 1
      simp only [val, Bool.false_eq_true, ite_false, lastW_append]
      have hl : lastW [(q.1, q.2.2, true)] q.2.2 = some 0 := by
        rw [lastW, getLast?_filter_range]
        refine ⟨by simp, by simp [action], fun r h1 h2 => by simp at h2; omega⟩
      rw [hl]
      dsimp only
      have hact : action (rs.flatMap pairBlock ++ [(q.1, q.2.2, true)])
          (rs.flatMap pairBlock).length = (q.1, q.2.2, true) := by
        simp [action]
      rw [Nat.add_zero, hact, List.take_left' rfl]
      congr 1
      exact count_eq_idxOf hnd (Q := (q.2.1, q.2.2, false) :: R) (by rw [hS]; simp [pairBlock])
    · simp [hq]

private theorem readValues_pairs {reqs : List (ℕ × ℕ × ℕ)} {F : ℕ} {Z : List ℕ}
    (hpure : Pure (pairSchedule reqs F Z)) (hnd : (pairSchedule reqs F Z).Nodup) (t : ℕ) :
    readValues (pairSchedule reqs F Z) t = (reqs.filter fun q => q.2.1 == t).map fun q =>
      .app q.1 ((blk (pairSchedule reqs F Z) q.1).idxOf (q.1, q.2.2, true)) [] := by
  rw [readValues_pure hpure]
  unfold pairSchedule
  rw [withPrefix_append, List.filter_append, List.map_append]
  have hF : ((withPrefix (Z.map fun z => (F, z, true))).map
      (fun e => (reqs.flatMap pairBlock ++ e.1, e.2))).filter
        (fun e => e.2.1 == t && !e.2.2.2) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨z, -, hz⟩ := List.mem_map.1 (mem_of_mem_withPrefix he').1
    rw [← hz]
    simp
  rw [hF, List.map_nil, List.append_nil]
  exact readValues_pairs_aux hnd t reqs _ rfl

private theorem mem_pairSchedule {reqs : List (ℕ × ℕ × ℕ)} {F : ℕ} {Z : List ℕ} {a : ℕ × ℕ × Bool} :
    a ∈ pairSchedule reqs F Z ↔
      (∃ q ∈ reqs, a = (q.1, q.2.2, true) ∨ a = (q.2.1, q.2.2, false)) ∨
        ∃ z ∈ Z, a = (F, z, true) := by
  unfold pairSchedule
  simp only [List.mem_append, List.mem_flatMap, pairBlock, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map]
  constructor
  · rintro (⟨q, hq, h⟩ | ⟨z, hz, rfl⟩)
    · exact Or.inl ⟨q, hq, h⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  · rintro (⟨q, hq, h⟩ | ⟨z, hz, rfl⟩)
    · exact Or.inl ⟨q, hq, h⟩
    · exact Or.inr ⟨z, hz, rfl⟩

private theorem blk_pairs_reader {reqs : List (ℕ × ℕ × ℕ)} {F : ℕ} {Z : List ℕ} {t : ℕ}
    (hw : ∀ q ∈ reqs, q.1 ≠ t) (hF : F ≠ t) :
    blk (pairSchedule reqs F Z) t =
      (reqs.filter fun q => q.2.1 == t).map fun q => (t, q.2.2, false) := by
  unfold blk pairSchedule
  rw [List.filter_append]
  have h2 : (Z.map fun z => (F, z, true)).filter (fun a => a.1 == t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha
    simp [hF]
  rw [h2, List.append_nil]
  induction reqs with
  | nil => rfl
  | cons q rs ih =>
    rw [List.flatMap_cons, List.filter_append,
      ih (fun q' hq' => hw q' (List.mem_cons_of_mem _ hq')), List.filter_cons]
    have hq := hw q List.mem_cons_self
    by_cases h : q.2.1 = t
    · simp [pairBlock, hq, h]
    · simp [pairBlock, hq, h]

private theorem lastW_pairs {reqs : List (ℕ × ℕ × ℕ)} {F : ℕ} {Z : List ℕ}
    (hnd : (pairSchedule reqs F Z).Nodup) {z : ℕ} (hz : z ∈ Z) :
    lastW (pairSchedule reqs F Z) z = some ((reqs.flatMap pairBlock).length + Z.idxOf z) := by
  have hZ : Z.Nodup := by
    have := (List.nodup_append.1 hnd).2.1
    exact List.Nodup.of_map _ this
  unfold pairSchedule
  rw [lastW_append]
  have hi := List.idxOf_lt_length_of_mem hz
  have : lastW (Z.map fun z => (F, z, true)) z = some (Z.idxOf z) := by
    rw [lastW, getLast?_filter_range]
    refine ⟨by simpa using hi, ?_, fun r h1 h2 => ?_⟩
    · rw [show action _ _ = _ from List.getD_eq_getElem _ _ (by simpa using hi)]
      simp [List.getElem_idxOf]
    · have h2' : r < Z.length := by simpa using h2
      rw [show action _ _ = _ from List.getD_eq_getElem _ _ h2]
      simp only [List.getElem_map, Bool.true_and, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := hZ.idxOf_getElem r h2'
      rw [he] at this
      omega
  rw [this]

private theorem finalValue_pairs {reqs : List (ℕ × ℕ × ℕ)} {F : ℕ} {Z : List ℕ}
    (hpure : Pure (pairSchedule reqs F Z)) (hnd : (pairSchedule reqs F Z).Nodup)
    (hZ : ∀ q ∈ reqs, q.2.2 ∈ Z) (x : ℕ) :
    finalValue (pairSchedule reqs F Z) (standard (pairSchedule reqs F Z)) x =
      if x ∈ Z then .app F ((blk (pairSchedule reqs F Z) F).idxOf (F, x, true)) []
      else .init x := by
  rw [finalValue_pure hpure]
  by_cases hx : x ∈ Z
  · simp only [hx, ↓reduceIte]
    rw [lastW_pairs hnd hx]
    dsimp only
    have hi := List.idxOf_lt_length_of_mem hx
    have hS : pairSchedule reqs F Z = (reqs.flatMap pairBlock ++ (Z.map fun z => (F, z, true)).take
        (Z.idxOf x)) ++ (F, x, true) :: (Z.map fun z => (F, z, true)).drop (Z.idxOf x + 1) := by
      unfold pairSchedule
      rw [List.append_assoc]
      congr 1
      conv_lhs => rw [← List.take_append_drop (Z.idxOf x) (Z.map fun z => (F, z, true))]
      congr 1
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      simp [List.getElem_idxOf]
    have hact : action (pairSchedule reqs F Z) ((reqs.flatMap pairBlock).length + Z.idxOf x) =
        (F, x, true) := by
      rw [hS]
      unfold action
      rw [List.getD_append_right _ _ _ _
        (by simp only [List.length_append, List.length_take, List.length_map]; omega)]
      simp only [List.length_append, List.length_take, List.length_map]
      rw [show (reqs.flatMap pairBlock).length + Z.idxOf x -
        ((reqs.flatMap pairBlock).length + min (Z.idxOf x) Z.length) = 0 by omega]
      rfl
    rw [hact]
    congr 1
    have := count_eq_idxOf hnd hS
    rw [← this]
    congr 2
    rw [hS, List.take_left']
    simp only [List.length_append, List.length_take, List.length_map]
    omega
  · simp only [hx, ↓reduceIte]
    rw [lastW_eq_none]
    intro b hb hbw hbx
    rcases mem_pairSchedule.1 hb with ⟨q, hq, h | h⟩ | ⟨z, hz, h⟩
    · exact hx (hbx ▸ h ▸ hZ q hq)
    · rw [h] at hbw; exact absurd hbw (by simp)
    · exact hx (hbx ▸ h ▸ hz)

private theorem viewEquivalent_pairs_iff {reqs : List (ℕ × ℕ × ℕ)} {F : ℕ} {Z : List ℕ} {n : ℕ}
    {π : List ℕ} (hpure : Pure (pairSchedule reqs F Z)) (hnd : (pairSchedule reqs F Z).Nodup)
    (hZ : ∀ q ∈ reqs, q.2.2 ∈ Z) (hF : ∀ q ∈ reqs, q.2.1 ≠ F)
    (hlt : ∀ a ∈ pairSchedule reqs F Z, a.1 < n) (hπ : π.Perm (List.range n)) :
    ((∀ x, finalValue (pairSchedule reqs F Z) (standard (pairSchedule reqs F Z)) x =
        finalValue (serial (pairSchedule reqs F Z) π)
          (standard (serial (pairSchedule reqs F Z) π)) x) ∧
      ∀ t, readValues (pairSchedule reqs F Z) t = readValues (serial (pairSchedule reqs F Z) π) t) ↔
    (∀ z ∈ Z, lastWriter (pairSchedule reqs F Z) π z = some F) ∧
      ∀ q ∈ reqs,
        lastWriter (pairSchedule reqs F Z) (π.takeWhile (· ≠ q.2.1)) q.2.2 = some q.1 := by
  set S := pairSchedule reqs F Z with hSdef
  have hπnd : π.Nodup := hπ.nodup_iff.2 List.nodup_range
  have hread : ∀ q ∈ reqs, (q.2.1, q.2.2, false) ∈ S := fun q hq =>
    mem_pairSchedule.2 (Or.inl ⟨q, hq, Or.inr rfl⟩)
  have hwrite : ∀ q ∈ reqs, (q.1, q.2.2, true) ∈ S := fun q hq =>
    mem_pairSchedule.2 (Or.inl ⟨q, hq, Or.inl rfl⟩)
  -- the reads of a reader
  have hreader : ∀ t, (∃ q ∈ reqs, q.2.1 = t) →
      readValues (serial S π) t = (reqs.filter fun q => q.2.1 == t).map fun q =>
        match lastWriter S (π.takeWhile (· ≠ t)) q.2.2 with
        | none => .init q.2.2
        | some u => .app u ((blk S u).idxOf (u, q.2.2, true)) [] := by
    rintro t ⟨q, hq, rfl⟩
    have hr : ∀ a ∈ S, a.1 = q.2.1 → a.2.2 = false := fun a ha h =>
      hpure a ha _ (hread q hq) h
    have hw : ∀ q' ∈ reqs, q'.1 ≠ q.2.1 := fun q' hq' h => by
      have := hpure _ (hwrite q' hq') _ (hread q hq) h
      exact absurd this (by simp)
    have ht : q.2.1 ∈ π := hπ.mem_iff.2 (List.mem_range.2 (hlt _ (hread q hq)))
    rw [readValues_serial hpure hnd hπnd ht hr, blk_pairs_reader hw (fun h => hF q hq h.symm),
      List.map_map]
    rfl
  have hnonreader : ∀ t, ¬ (∃ q ∈ reqs, q.2.1 = t) →
      readValues S t = [] ∧ readValues (serial S π) t = [] := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [hSdef, readValues_pairs hpure hnd, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro q hq
      simpa using fun h => ht ⟨q, hq, h⟩
    · rw [readValues_pure (pure_serial hpure π), List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro e he
      obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 (mem_of_mem_withPrefix he).1
      have hm := (List.mem_filter.1 hu).1
      rcases mem_pairSchedule.1 hm with ⟨q, hq, h | h⟩ | ⟨z, -, h⟩
      · rw [h]; simp
      · rw [h]
        have : q.2.1 ≠ t := fun h1 => ht ⟨q, hq, h1⟩
        simp [this]
      · rw [h]; simp
  constructor
  · rintro ⟨hfin, hrv⟩
    refine ⟨fun z hz => ?_, fun q hq => ?_⟩
    · have h := hfin z
      rw [finalValue_pairs hpure hnd hZ, finalValue_serial hpure hnd hπnd] at h
      simp only [hz, ↓reduceIte] at h
      cases hl : lastWriter S π z with
      | none => rw [hl] at h; exact absurd h (by simp)
      | some u => rw [hl] at h; simp only [Value.app.injEq] at h; rw [h.1]
    · have h := hrv q.2.1
      rw [hSdef, readValues_pairs hpure hnd, ← hSdef, hreader _ ⟨q, hq, rfl⟩,
        List.map_inj_left] at h
      have h' := h q (List.mem_filter.2 ⟨hq, by simp⟩)
      cases hl : lastWriter S (π.takeWhile (· ≠ q.2.1)) q.2.2 with
      | none => rw [hl] at h'; exact absurd h' (by simp)
      | some u => rw [hl] at h'; simp only [Value.app.injEq] at h'; rw [h'.1]
  · rintro ⟨hfin, hrv⟩
    refine ⟨fun x => ?_, fun t => ?_⟩
    · rw [finalValue_pairs hpure hnd hZ, finalValue_serial hpure hnd hπnd, ← hSdef]
      by_cases hx : x ∈ Z
      · simp only [hx, ↓reduceIte, hfin x hx]
      · simp only [hx, ↓reduceIte]
        have : lastWriter S π x = none := by
          unfold lastWriter
          rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
          intro u _
          simp only [decide_eq_true_eq]
          intro hm
          rcases mem_pairSchedule.1 hm with ⟨q, hq, h | h⟩ | ⟨z, hz, h⟩
          · simp only [Prod.mk.injEq] at h; exact hx (h.2.1 ▸ hZ q hq)
          · simp at h
          · simp only [Prod.mk.injEq] at h; exact hx (h.2.1 ▸ hz)
        rw [this]
    · by_cases ht : ∃ q ∈ reqs, q.2.1 = t
      · rw [hSdef, readValues_pairs hpure hnd, ← hSdef, hreader t ht, List.map_inj_left]
        intro q hq
        obtain ⟨hqr, hqt⟩ := List.mem_filter.1 hq
        have hqt : q.2.1 = t := by simpa using hqt
        subst hqt
        rw [hrv q hqr]
      · rw [(hnonreader t ht).1, (hnonreader t ht).2]

/-! ### The schedule built from a CNF formula -/

-- The reduction goes through MONOTONE 3-SAT and uses only that every clause has three literals.
-- Variable `v` has transactions `4v, 4v+1` (interval `A_v`) and `4v+2, 4v+3` (interval `B_v`);
-- `v` is true when `A_v` runs before `B_v`. Literal occurrence `j` has transactions
-- `x_j = 4n+2j` and `y_j = x_j+1`. An item that `r` reads from `w` forces `w` before `r`, and two
-- such pairs on one item keep their intervals apart. Item `j` keeps `[x_j, s]` and `[t, y_j]`
-- apart, where `s` before `t` means the literal holds, so a false literal forces `y_j` before
-- `x_j`. Item `3m + j` forces `x_j` before `y` of the next occurrence of the clause, so three
-- false literals in a clause make a cycle. Item `6m + j` keeps `A_v` and `B_v` apart for the
-- variable `v` of occurrence `j`. A last transaction writes every item.

-- Transaction `x_j` of literal occurrence `j`; transaction `y_j` is the next number.
private def occ (n j : ℕ) : ℕ := 4 * n + 2 * j

-- The transactions `s` and `t` of a literal: the literal holds when `s` runs before `t`.
private def sNode (l : ℕ × Bool) : ℕ := if l.2 then 4 * l.1 + 1 else 4 * l.1 + 3

private def tNode (l : ℕ × Bool) : ℕ := if l.2 then 4 * l.1 + 2 else 4 * l.1

-- Literal occurrence `j` is literal `j % 3` of clause `j / 3`.
private def lit (φ : List (List (ℕ × Bool))) (j : ℕ) : ℕ × Bool := φ.flatten.getD j (0, true)

private def nextOcc (j : ℕ) : ℕ := 3 * (j / 3) + (j % 3 + 1) % 3

-- The requirements on item `z`: the literal of occurrence `z`, the arc from occurrence `z - 3m`
-- to the next one in its clause, or a copy of the variable of occurrence `z - 6m`.
private def itemReqs (n m : ℕ) (φ : List (List (ℕ × Bool))) (z : ℕ) : List (ℕ × ℕ × ℕ) :=
  if z < 3 * m then
    [(occ n z, sNode (lit φ z), z), (tNode (lit φ z), occ n z + 1, z)]
  else if z < 6 * m then [(occ n (z - 3 * m), occ n (nextOcc (z - 3 * m)) + 1, z)]
  else
    [(4 * (lit φ (z - 6 * m)).1, 4 * (lit φ (z - 6 * m)).1 + 1, z),
      (4 * (lit φ (z - 6 * m)).1 + 2, 4 * (lit φ (z - 6 * m)).1 + 3, z)]

private def gadgetReqs (n : ℕ) (φ : List (List (ℕ × Bool))) : List (ℕ × ℕ × ℕ) :=
  (List.range (9 * φ.length)).flatMap (itemReqs n φ.length φ)

private def gadgetSchedule (n : ℕ) (φ : List (List (ℕ × Bool))) : Schedule :=
  pairSchedule (gadgetReqs n φ) (4 * n + 6 * φ.length) (List.range (9 * φ.length))

private theorem sNode_spec {n : ℕ} {l : ℕ × Bool} (h : l.1 < n) :
    sNode l % 2 = 1 ∧ sNode l < 4 * n := by
  unfold sNode; split <;> omega

private theorem tNode_spec {n : ℕ} {l : ℕ × Bool} (h : l.1 < n) :
    tNode l % 2 = 0 ∧ tNode l < 4 * n := by
  unfold tNode; split <;> omega

private theorem nextOcc_lt {m j : ℕ} (h : j < 3 * m) : nextOcc j < 3 * m := by
  unfold nextOcc; omega

private theorem itemReqs_spec {n m : ℕ} {φ : List (List (ℕ × Bool))} {z : ℕ} (hz : z < 9 * m)
    (hl : ∀ j < 3 * m, (lit φ j).1 < n) {q : ℕ × ℕ × ℕ} (hq : q ∈ itemReqs n m φ z) :
    q.2.2 = z ∧ q.1 % 2 = 0 ∧ q.1 < 4 * n + 6 * m ∧ q.2.1 % 2 = 1 ∧ q.2.1 < 4 * n + 6 * m := by
  unfold itemReqs at hq
  split at hq
  · obtain ⟨hs1, hs2⟩ := sNode_spec (hl z (by assumption))
    obtain ⟨ht1, ht2⟩ := tNode_spec (hl z (by assumption))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [occ] <;> omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [occ] <;> omega
  · split at hq
    · have hj : z - 3 * m < 3 * m := by omega
      have := nextOcc_lt hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [occ] <;> omega
    · have hv := hl (z - 6 * m) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem mem_gadgetReqs {n : ℕ} {φ : List (List (ℕ × Bool))} {q : ℕ × ℕ × ℕ} :
    q ∈ gadgetReqs n φ ↔ q.2.2 < 9 * φ.length ∧ q ∈ itemReqs n φ.length φ q.2.2 := by
  unfold gadgetReqs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨z, hz, hq⟩
    have hz' := List.mem_range.1 hz
    have : q.2.2 = z := by
      unfold itemReqs at hq
      split at hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl
      · split at hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl
          rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> rfl
    subst this
    exact ⟨hz', hq⟩
  · rintro ⟨hz, hq⟩
    exact ⟨q.2.2, List.mem_range.2 hz, hq⟩

private theorem gadget_action_spec {n : ℕ} {φ : List (List (ℕ × Bool))}
    (hl : ∀ j < 3 * φ.length, (lit φ j).1 < n) {a : ℕ × ℕ × Bool} (ha : a ∈ gadgetSchedule n φ) :
    a.2.2 = decide (a.1 % 2 = 0) ∧ a.1 < 4 * n + 6 * φ.length + 1 := by
  unfold gadgetSchedule at ha
  rcases mem_pairSchedule.1 ha with ⟨q, hq, h | h⟩ | ⟨z, -, h⟩
  · obtain ⟨hz, hq'⟩ := mem_gadgetReqs.1 hq
    have := itemReqs_spec hz hl hq'
    subst h
    simp only [this.2.1, decide_true, true_and]
    omega
  · obtain ⟨hz, hq'⟩ := mem_gadgetReqs.1 hq
    have := itemReqs_spec hz hl hq'
    subst h
    simp only [show q.2.1 % 2 ≠ 0 by omega, decide_false, true_and]
    omega
  · subst h
    dsimp only
    refine ⟨?_, by omega⟩
    rw [eq_comm, decide_eq_true_eq]
    omega

private theorem pure_gadget {n : ℕ} {φ : List (List (ℕ × Bool))}
    (hl : ∀ j < 3 * φ.length, (lit φ j).1 < n) : Pure (gadgetSchedule n φ) := by
  intro a ha b hb h
  rw [(gadget_action_spec hl ha).1, (gadget_action_spec hl hb).1, h]

private theorem item_of_mem_block {n m : ℕ} {φ : List (List (ℕ × Bool))} {z : ℕ} {a : ℕ × ℕ × Bool}
    (ha : a ∈ (itemReqs n m φ z).flatMap pairBlock) : a.2.1 = z := by
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.1 ha
  have hq2 : q.2.2 = z := by
    unfold itemReqs at hq
    split at hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
    · split at hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl
        rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl
  simp only [pairBlock, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact hq2

private theorem nodup_block {n m : ℕ} {φ : List (List (ℕ × Bool))} {z : ℕ}
    (hl : ∀ j < 3 * m, (lit φ j).1 < n) : ((itemReqs n m φ z).flatMap pairBlock).Nodup := by
  unfold itemReqs
  split
  · obtain ⟨hs1, hs2⟩ := sNode_spec (hl z (by assumption))
    obtain ⟨ht1, ht2⟩ := tNode_spec (hl z (by assumption))
    simp [pairBlock, occ]
    omega
  · split
    · simp [pairBlock]
    · simp [pairBlock]

private theorem nodup_gadget {n : ℕ} {φ : List (List (ℕ × Bool))}
    (hl : ∀ j < 3 * φ.length, (lit φ j).1 < n) : (gadgetSchedule n φ).Nodup := by
  unfold gadgetSchedule pairSchedule gadgetReqs
  rw [List.nodup_append, List.flatMap_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun z _ => nodup_block hl, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {z z'} _ _ hzz' => ?_) (List.pairwise_lt_range)
    intro a ha ha'
    have := item_of_mem_block ha
    have := item_of_mem_block ha'
    omega
  · exact (List.nodup_range).map fun z z' h => by simpa using h
  · intro a ha a' ha' h
    subst h
    obtain ⟨z, -, hz⟩ := List.mem_map.1 ha'
    obtain ⟨z', hz', ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨q, hq, ha⟩ := List.mem_flatMap.1 ha
    have := itemReqs_spec (List.mem_range.1 hz') hl hq
    simp only [pairBlock, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha <;> rw [← hz] at ha <;> simp only [Prod.mk.injEq] at ha <;> omega

/-! ### Last writers and positions in a serial order -/

private theorem takeWhile_ne_eq_take (L : List ℕ) (r : ℕ) :
    L.takeWhile (· ≠ r) = L.take (L.idxOf r) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : a = r
    · subst h; simp
    · rw [List.takeWhile_cons_of_pos (by simpa using h), List.idxOf_cons_ne _ (by simpa using h),
        List.take_succ_cons, ih]

private theorem take_eq_map_range (L : List ℕ) (k : ℕ) :
    L.take k = (List.range (min k L.length)).map fun i => L.getD i 0 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem]

private theorem getLast?_filter_take {L : List ℕ} (hL : L.Nodup) (P : ℕ → Bool) (k w : ℕ) :
    ((L.take k).filter P).getLast? = some w ↔
      w ∈ L ∧ P w = true ∧ L.idxOf w < k ∧
        ∀ u ∈ L, P u = true → L.idxOf w < L.idxOf u → k ≤ L.idxOf u := by
  rw [take_eq_map_range, List.filter_map, List.getLast?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [getLast?_filter_range] at hi
    obtain ⟨hi1, hi2, hi3⟩ := hi
    have hiL : i < L.length := by omega
    simp only [Function.comp_apply] at hi2
    rw [List.getD_eq_getElem _ _ hiL] at hi2 ⊢
    refine ⟨List.getElem_mem hiL, hi2, by rw [hL.idxOf_getElem]; omega, fun u hu hPu hlt => ?_⟩
    rw [hL.idxOf_getElem] at hlt
    by_contra hk
    have hu' := List.idxOf_lt_length_of_mem hu
    have := hi3 (L.idxOf u) hlt (by omega)
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ hu', List.getElem_idxOf] at this
    rw [hPu] at this
    exact absurd this (by simp)
  · rintro ⟨hw, hPw, hk, hmax⟩
    have hwL := List.idxOf_lt_length_of_mem hw
    refine ⟨L.idxOf w, ?_, by rw [List.getD_eq_getElem _ _ hwL, List.getElem_idxOf]⟩
    rw [getLast?_filter_range]
    refine ⟨by omega, by
      simp only [Function.comp_apply]
      rw [List.getD_eq_getElem _ _ hwL, List.getElem_idxOf]
      exact hPw, fun r h1 h2 => ?_⟩
    have hrL : r < L.length := by omega
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ hrL]
    by_contra hc
    have hc' : P L[r] = true := by simpa using hc
    have := hmax L[r] (List.getElem_mem hrL) hc' (by rw [hL.idxOf_getElem]; exact h1)
    rw [hL.idxOf_getElem] at this
    omega

private theorem lastWriter_before_iff {S : Schedule} {π : List ℕ} (hπ : π.Nodup) (r z w : ℕ) :
    lastWriter S (π.takeWhile (· ≠ r)) z = some w ↔
      (w, z, true) ∈ S ∧ w ∈ π ∧ π.idxOf w < π.idxOf r ∧
        ∀ u ∈ π, (u, z, true) ∈ S → π.idxOf w < π.idxOf u → π.idxOf r ≤ π.idxOf u := by
  unfold lastWriter
  rw [takeWhile_ne_eq_take, getLast?_filter_take hπ]
  simp only [decide_eq_true_eq]
  tauto

private theorem lastWriter_iff {S : Schedule} {π : List ℕ} (hπ : π.Nodup) (z w : ℕ) :
    lastWriter S π z = some w ↔
      (w, z, true) ∈ S ∧ w ∈ π ∧ ∀ u ∈ π, (u, z, true) ∈ S → π.idxOf u ≤ π.idxOf w := by
  unfold lastWriter
  conv_lhs => rw [← List.take_length (l := π)]
  rw [getLast?_filter_take hπ]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨h2, h1, fun u hu hw => ?_⟩
    by_contra h
    have := h4 u hu hw (by omega)
    have := List.idxOf_lt_length_of_mem hu
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, h1, List.idxOf_lt_length_of_mem h2, fun u hu hw hlt => ?_⟩
    have := h3 u hu hw
    omega

/-! ### From a view-equivalent serial order to a satisfying assignment -/

private theorem getD_flatten_three {φ : List (List (ℕ × Bool))} (hlen : ∀ C ∈ φ, C.length = 3)
    {c p : ℕ} (hc : c < φ.length) (hp : p < 3) (d : ℕ × Bool) :
    φ.flatten.getD (3 * c + p) d = φ[c][p]'(by rw [hlen _ (List.getElem_mem hc)]; exact hp) := by
  induction φ generalizing c with
  | nil => simp at hc
  | cons C φ ih =>
    have hC : C.length = 3 := hlen C List.mem_cons_self
    rw [List.flatten_cons]
    rcases c with _ | c
    · simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
      exact List.getD_eq_getElem _ _ _
    · rw [List.getD_append_right _ _ _ _ (by omega), show 3 * (c + 1) + p - C.length = 3 * c + p by
        omega, ih (fun C' hC' => hlen C' (List.mem_cons_of_mem _ hC')) (by simpa using hc)]
      simp

private theorem lit_eq {φ : List (List (ℕ × Bool))} (hlen : ∀ C ∈ φ, C.length = 3) {c p : ℕ}
    (hc : c < φ.length) (hp : p < 3) :
    lit φ (3 * c + p) = φ[c][p]'(by rw [hlen _ (List.getElem_mem hc)]; exact hp) :=
  getD_flatten_three hlen hc hp _

private theorem lit_var_lt {n : ℕ} {φ : List (List (ℕ × Bool))}
    (hwf : MonotoneThreeSat.WellFormed (n, φ)) : ∀ j < 3 * φ.length, (lit φ j).1 < n := by
  intro j hj
  have hlen : ∀ C ∈ φ, C.length = 3 := fun C hC => (hwf C hC).1
  have hc : j / 3 < φ.length := by omega
  have h := lit_eq hlen hc (show j % 3 < 3 by omega)
  rw [show 3 * (j / 3) + j % 3 = j by omega] at h
  rw [h]
  exact (hwf _ (List.getElem_mem hc)).2.1 _ (List.getElem_mem _)

private theorem mem_write_gadget {n : ℕ} {φ : List (List (ℕ × Bool))} {u z : ℕ}
    (hz : z < 9 * φ.length) :
    (u, z, true) ∈ gadgetSchedule n φ ↔
      (∃ q ∈ itemReqs n φ.length φ z, q.1 = u) ∨ u = 4 * n + 6 * φ.length := by
  unfold gadgetSchedule
  rw [mem_pairSchedule]
  constructor
  · rintro (⟨q, hq, h | h⟩ | ⟨z', -, h⟩)
    · simp only [Prod.mk.injEq, and_true] at h
      obtain ⟨-, hq'⟩ := mem_gadgetReqs.1 hq
      rw [← h.2] at hq'
      exact Or.inl ⟨q, hq', h.1.symm⟩
    · simp at h
    · simp only [Prod.mk.injEq, and_true] at h
      exact Or.inr h.1
  · rintro (⟨q, hq, rfl⟩ | rfl)
    · have hz' : q.2.2 = z := by
        have := item_of_mem_block (List.mem_flatMap.2 ⟨q, hq, List.mem_cons_self⟩)
        simpa [pairBlock] using this
      exact Or.inl ⟨q, mem_gadgetReqs.2 ⟨hz' ▸ hz, hz' ▸ hq⟩, Or.inl (by rw [hz'])⟩
    · exact Or.inr ⟨z, List.mem_range.2 hz, rfl⟩

private theorem feasible_of_order {n : ℕ} {φ : List (List (ℕ × Bool))}
    (hwf : MonotoneThreeSat.WellFormed (n, φ)) {π : List ℕ}
    (hπ : π.Perm (List.range (4 * n + 6 * φ.length + 1)))
    (hreq : ∀ q ∈ gadgetReqs n φ,
      lastWriter (gadgetSchedule n φ) (π.takeWhile (· ≠ q.2.1)) q.2.2 = some q.1) :
    MonotoneThreeSat.MonotoneThreeSatFeasible (n, φ) := by
  have hl := lit_var_lt hwf
  have hlen : ∀ C ∈ φ, C.length = 3 := fun C hC => (hwf C hC).1
  have hπnd : π.Nodup := hπ.nodup_iff.2 List.nodup_range
  have hmem : ∀ u < 4 * n + 6 * φ.length + 1, u ∈ π := fun u hu =>
    hπ.mem_iff.2 (List.mem_range.2 hu)
  have hne : ∀ u w, u < 4 * n + 6 * φ.length + 1 → w < 4 * n + 6 * φ.length + 1 → u ≠ w →
      π.idxOf u ≠ π.idxOf w := fun u w hu hw huw h =>
    huw ((List.idxOf_inj (hmem u hu)).1 h)
  have key : ∀ q ∈ gadgetReqs n φ, π.idxOf q.1 < π.idxOf q.2.1 ∧
      ∀ u < 4 * n + 6 * φ.length + 1, (u, q.2.2, true) ∈ gadgetSchedule n φ →
        π.idxOf q.1 < π.idxOf u → π.idxOf q.2.1 ≤ π.idxOf u := by
    intro q hq
    obtain ⟨-, -, h3, h4⟩ := (lastWriter_before_iff hπnd q.2.1 q.2.2 q.1).1 (hreq q hq)
    exact ⟨h3, fun u hu hw hlt => h4 u (hmem u hu) hw hlt⟩
  -- the requirements used below
  have hcopy1 : ∀ j < 3 * φ.length,
      (4 * (lit φ j).1, 4 * (lit φ j).1 + 1, 6 * φ.length + j) ∈ gadgetReqs n φ := fun j hj =>
    mem_gadgetReqs.2 ⟨by dsimp only; omega, by
      simp only [itemReqs, show ¬ 6 * φ.length + j < 3 * φ.length by omega,
        show ¬ 6 * φ.length + j < 6 * φ.length by omega, ite_false, Nat.add_sub_cancel_left]
      simp⟩
  have hcopy2 : ∀ j < 3 * φ.length,
      (4 * (lit φ j).1 + 2, 4 * (lit φ j).1 + 3, 6 * φ.length + j) ∈ gadgetReqs n φ := fun j hj =>
    mem_gadgetReqs.2 ⟨by dsimp only; omega, by
      simp only [itemReqs, show ¬ 6 * φ.length + j < 3 * φ.length by omega,
        show ¬ 6 * φ.length + j < 6 * φ.length by omega, ite_false, Nat.add_sub_cancel_left]
      simp⟩
  have hblock : ∀ j < 3 * φ.length, itemReqs n φ.length φ j =
      [(occ n j, sNode (lit φ j), j), (tNode (lit φ j), occ n j + 1, j)] := fun j hj => by
    simp only [itemReqs, hj, ite_true]
  have hlit1 : ∀ j < 3 * φ.length, (occ n j, sNode (lit φ j), j) ∈ gadgetReqs n φ := fun j hj =>
    mem_gadgetReqs.2 ⟨by dsimp only; omega, by dsimp only; rw [hblock j hj]; simp⟩
  have hlit2 : ∀ j < 3 * φ.length, (tNode (lit φ j), occ n j + 1, j) ∈ gadgetReqs n φ :=
    fun j hj => mem_gadgetReqs.2 ⟨by dsimp only; omega, by dsimp only; rw [hblock j hj]; simp⟩
  have hcross : ∀ j < 3 * φ.length,
      (occ n j, occ n (nextOcc j) + 1, 3 * φ.length + j) ∈ gadgetReqs n φ := fun j hj =>
    mem_gadgetReqs.2 ⟨by dsimp only; omega, by
      simp only [itemReqs, show ¬ 3 * φ.length + j < 3 * φ.length by omega,
        show 3 * φ.length + j < 6 * φ.length by omega, ite_false, ite_true,
        Nat.add_sub_cancel_left]
      simp⟩
  -- the assignment
  let σ : ℕ → Bool := fun v => decide (π.idxOf (4 * v + 1) < π.idxOf (4 * v + 2))
  -- a false literal makes `y_j` run before `x_j`
  have hfalse : ∀ j < 3 * φ.length, σ (lit φ j).1 ≠ (lit φ j).2 →
      π.idxOf (occ n j + 1) < π.idxOf (occ n j) := by
    intro j hj hf
    have hv : (lit φ j).1 < n := hl j hj
    obtain ⟨hs1, hs2⟩ := sNode_spec hv
    obtain ⟨ht1, ht2⟩ := tNode_spec hv
    have hN : ∀ u, u < 4 * n → u < 4 * n + 6 * φ.length + 1 := fun u hu => by omega
    have hxN : occ n j < 4 * n + 6 * φ.length + 1 := by unfold occ; omega
    have hyN : occ n j + 1 < 4 * n + 6 * φ.length + 1 := by unfold occ; omega
    -- `t` runs before `s`
    have hts : π.idxOf (tNode (lit φ j)) < π.idxOf (sNode (lit φ j)) := by
      have hst : π.idxOf (sNode (lit φ j)) ≠ π.idxOf (tNode (lit φ j)) :=
        hne _ _ (hN _ hs2) (hN _ ht2) (by omega)
      rcases hb : (lit φ j).2 with _ | _
      · have hσ : σ (lit φ j).1 = true := by rw [hb] at hf; simpa using hf
        have h1 := (key _ (hcopy1 j hj)).1
        have h2 := (key _ (hcopy2 j hj)).1
        dsimp only at h1 h2
        have h3 : π.idxOf (4 * (lit φ j).1 + 1) < π.idxOf (4 * (lit φ j).1 + 2) := by
          simpa [σ] using hσ
        simp only [sNode, tNode, hb, Bool.false_eq_true, ite_false] at h1 h2 h3 hst ⊢
        omega
      · have hσ : σ (lit φ j).1 = false := by rw [hb] at hf; simpa using hf
        have h3 : ¬ π.idxOf (4 * (lit φ j).1 + 1) < π.idxOf (4 * (lit φ j).1 + 2) := by
          simpa [σ] using hσ
        simp only [sNode, tNode, hb, ite_true] at hst h3 ⊢
        omega
    obtain ⟨hxs, hxs'⟩ := key _ (hlit1 j hj)
    obtain ⟨hty, hty'⟩ := key _ (hlit2 j hj)
    dsimp only at hxs hxs' hty hty'
    have htw : (tNode (lit φ j), j, true) ∈ gadgetSchedule n φ :=
      (mem_write_gadget (by omega)).2 (Or.inl ⟨(tNode (lit φ j), occ n j + 1, j),
        by rw [hblock j hj]; simp, rfl⟩)
    have hxw : (occ n j, j, true) ∈ gadgetSchedule n φ :=
      (mem_write_gadget (by omega)).2 (Or.inl ⟨(occ n j, sNode (lit φ j), j),
        by rw [hblock j hj]; simp, rfl⟩)
    have h1 : ¬ π.idxOf (occ n j) < π.idxOf (tNode (lit φ j)) := fun h => by
      have := hxs' _ (hN _ ht2) htw h
      omega
    have h2 : π.idxOf (tNode (lit φ j)) < π.idxOf (occ n j) := by
      have := hne _ _ (hN _ ht2) hxN (by unfold occ; omega)
      omega
    have h3 := hty' _ hxN hxw h2
    have := hne _ _ hyN hxN (by omega)
    omega
  refine ⟨(List.range n).map σ, by simp, fun C hC => ?_⟩
  change C ∈ φ at hC
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hC
  have hC3 : φ[c].length = 3 := hlen _ hC
  by_contra hsat
  simp only [Cslib.Logic.LegacyPL.CNFClause.satisfies_def, not_exists, not_and] at hsat
  have hlitf : ∀ p (hp : p < 3), σ (lit φ (3 * c + p)).1 ≠ (lit φ (3 * c + p)).2 := by
    intro p hp
    rw [lit_eq hlen hc hp]
    have hv : (φ[c][p]'(by omega)).1 < n := (hwf _ hC).2.1 _ (List.getElem_mem _)
    have := hsat _ (List.getElem_mem (by omega : p < φ[c].length))
    rwa [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range] at this
  have e0 := hfalse (3 * c) (by omega) (by simpa using hlitf 0 (by omega))
  have e1 := hfalse (3 * c + 1) (by omega) (hlitf 1 (by omega))
  have e2 := hfalse (3 * c + 2) (by omega) (hlitf 2 (by omega))
  have c0 := (key _ (hcross (3 * c) (by omega))).1
  have c1 := (key _ (hcross (3 * c + 1) (by omega))).1
  have c2 := (key _ (hcross (3 * c + 2) (by omega))).1
  dsimp only at c0 c1 c2
  simp only [nextOcc, show 3 * c / 3 = c by omega, show 3 * c % 3 = 0 by omega,
    show (3 * c + 1) / 3 = c by omega, show (3 * c + 1) % 3 = 1 by omega,
    show (3 * c + 2) / 3 = c by omega, show (3 * c + 2) % 3 = 2 by omega] at c0 c1 c2
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero] at c0 c1 c2
  omega

/-! ### From a satisfying assignment to a view-equivalent serial order -/

-- The transactions `0, …, N - 1` sorted by `rank`.
private def sortBy (rank : ℕ → ℕ) (N : ℕ) : List ℕ :=
  (List.range N).mergeSort fun a b => decide (rank a ≤ rank b)

private theorem sortBy_perm (rank : ℕ → ℕ) (N : ℕ) : (sortBy rank N).Perm (List.range N) :=
  List.mergeSort_perm _ _

private theorem idxOf_sortBy_lt_iff {rank : ℕ → ℕ} {N : ℕ}
    (hinj : ∀ a < N, ∀ b < N, rank a = rank b → a = b) {a b : ℕ} (ha : a < N) (hb : b < N) :
    (sortBy rank N).idxOf a < (sortBy rank N).idxOf b ↔ rank a < rank b := by
  have hperm := sortBy_perm rank N
  have hnd : (sortBy rank N).Nodup := hperm.nodup_iff.2 List.nodup_range
  have hma : a ∈ sortBy rank N := hperm.mem_iff.2 (List.mem_range.2 ha)
  have hmb : b ∈ sortBy rank N := hperm.mem_iff.2 (List.mem_range.2 hb)
  have hsort : (sortBy rank N).Pairwise fun a b => decide (rank a ≤ rank b) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) _
  have hle : ∀ x ∈ sortBy rank N, ∀ y ∈ sortBy rank N,
      (sortBy rank N).idxOf x < (sortBy rank N).idxOf y → rank x ≤ rank y := by
    intro x hx y hy hxy
    have hx' := List.idxOf_lt_length_of_mem hx
    have hy' := List.idxOf_lt_length_of_mem hy
    have := List.pairwise_iff_getElem.1 hsort _ _ hx' hy' hxy
    simpa [List.getElem_idxOf] using this
  constructor
  · intro h
    have h1 := hle a hma b hmb h
    have h2 : a ≠ b := by rintro rfl; omega
    have h3 : rank a ≠ rank b := fun h' => h2 (hinj a ha b hb h')
    omega
  · intro h
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h' | h'
    · have := hle b hmb a hma h'
      omega
    · have := (List.idxOf_inj hmb).1 h'
      subst this
      omega

-- The first literal of clause `c` that holds under `σ` (`2` when none does before it).
private def firstTrue (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) (c : ℕ) : ℕ :=
  if σ (lit φ (3 * c)).1 = (lit φ (3 * c)).2 then 0
  else if σ (lit φ (3 * c + 1)).1 = (lit φ (3 * c + 1)).2 then 1 else 2

-- The position class of each transaction in the serial order built from `σ`: the phases
-- `1, …, 8` of the order, scaled, plus an index within the phase.
private def orderKey (n m : ℕ) (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) (u : ℕ) : ℕ :=
  if u < 4 * n then
    (if σ (u / 4) then [2, 4, 5, 7] else [5, 7, 2, 4]).getD (u % 4) 0 * (8 * (n + 3 * m + 1)) +
      u / 4
  else if u < 4 * n + 6 * m then
    if σ (lit φ ((u - 4 * n) / 2)).1 = (lit φ ((u - 4 * n) / 2)).2 then
      (if (u - 4 * n) % 2 = 1 then 6 else 1) * (8 * (n + 3 * m + 1)) + (u - 4 * n) / 2
    else 3 * (8 * (n + 3 * m + 1)) +
      (3 * ((u - 4 * n) / 2 / 3) +
        ((u - 4 * n) / 2 % 3 + 3 - firstTrue φ σ ((u - 4 * n) / 2 / 3)) % 3) * 2 +
        (if (u - 4 * n) % 2 = 1 then 0 else 1)
  else 8 * (8 * (n + 3 * m + 1))

private theorem orderKey_var {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {v r : ℕ}
    (hv : v < n) (hr : r < 4) :
    orderKey n m φ σ (4 * v + r) =
      (if σ v then [2, 4, 5, 7] else [5, 7, 2, 4]).getD r 0 * (8 * (n + 3 * m + 1)) + v := by
  unfold orderKey
  rw [show (4 * v + r) / 4 = v by omega, show (4 * v + r) % 4 = r by omega]
  simp only [show 4 * v + r < 4 * n by omega, ↓reduceIte]

private theorem orderKey_occ {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {j r : ℕ}
    (hj : j < 3 * m) (hr : r < 2) :
    orderKey n m φ σ (occ n j + r) =
      if σ (lit φ j).1 = (lit φ j).2 then
        (if r = 1 then 6 else 1) * (8 * (n + 3 * m + 1)) + j
      else 3 * (8 * (n + 3 * m + 1)) +
        (3 * (j / 3) + (j % 3 + 3 - firstTrue φ σ (j / 3)) % 3) * 2 + (if r = 1 then 0 else 1) := by
  unfold orderKey occ
  rw [show (4 * n + 2 * j + r - 4 * n) / 2 = j by omega,
    show (4 * n + 2 * j + r - 4 * n) % 2 = r by omega]
  simp only [show ¬ 4 * n + 2 * j + r < 4 * n by omega,
    show 4 * n + 2 * j + r < 4 * n + 6 * m by omega, ↓reduceIte]

private theorem orderKey_fin {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} :
    orderKey n m φ σ (4 * n + 6 * m) = 8 * (8 * (n + 3 * m + 1)) := by
  unfold orderKey
  simp only [show ¬ 4 * n + 6 * m < 4 * n by omega, show ¬ 4 * n + 6 * m < 4 * n + 6 * m by omega,
    ↓reduceIte]

private theorem orderKey_lt_fin {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {u : ℕ}
    (hu : u < 4 * n + 6 * m) : orderKey n m φ σ u < 8 * (8 * (n + 3 * m + 1)) := by
  unfold orderKey
  split
  · have h1 : u / 4 < n := by omega
    have h2 : (if σ (u / 4) then [2, 4, 5, 7] else [5, 7, 2, 4]).getD (u % 4) 0 ≤ 7 := by
      obtain h | h | h | h : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
      all_goals rw [h]; split <;> simp
    have := Nat.mul_le_mul_right (8 * (n + 3 * m + 1)) h2
    omega
  · have h0 : (u - 4 * n) / 2 < 3 * m := by omega
    have h1 : (u - 4 * n) / 2 / 3 < m := by omega
    have h2 : ((u - 4 * n) / 2 % 3 + 3 - firstTrue φ σ ((u - 4 * n) / 2 / 3)) % 3 < 3 :=
      Nat.mod_lt _ (by omega)
    split_ifs <;> omega

private theorem firstTrue_spec {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {c : ℕ}
    (h : ∃ p < 3, σ (lit φ (3 * c + p)).1 = (lit φ (3 * c + p)).2) :
    firstTrue φ σ c < 3 ∧
      σ (lit φ (3 * c + firstTrue φ σ c)).1 = (lit φ (3 * c + firstTrue φ σ c)).2 := by
  unfold firstTrue
  split
  · exact ⟨by omega, by simpa⟩
  · split
    · exact ⟨by omega, by assumption⟩
    · obtain ⟨p, hp, hpt⟩ := h
      refine ⟨by omega, ?_⟩
      obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      · simp_all
      · simp_all
      · exact hpt

private theorem orderKey_var' {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {v : ℕ}
    (hv : v < n) :
    orderKey n m φ σ (4 * v) = (if σ v then 2 else 5) * (8 * (n + 3 * m + 1)) + v ∧
      orderKey n m φ σ (4 * v + 1) = (if σ v then 4 else 7) * (8 * (n + 3 * m + 1)) + v ∧
      orderKey n m φ σ (4 * v + 2) = (if σ v then 5 else 2) * (8 * (n + 3 * m + 1)) + v ∧
      orderKey n m φ σ (4 * v + 3) = (if σ v then 7 else 4) * (8 * (n + 3 * m + 1)) + v := by
  have h0 := orderKey_var (m := m) (φ := φ) (σ := σ) hv (show 0 < 4 by omega)
  have h1 := orderKey_var (m := m) (φ := φ) (σ := σ) hv (show 1 < 4 by omega)
  have h2 := orderKey_var (m := m) (φ := φ) (σ := σ) hv (show 2 < 4 by omega)
  have h3 := orderKey_var (m := m) (φ := φ) (σ := σ) hv (show 3 < 4 by omega)
  rw [Nat.add_zero] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; split <;> rfl
  · rw [h1]; split <;> rfl
  · rw [h2]; split <;> rfl
  · rw [h3]; split <;> rfl

private theorem orderKey_x {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {j : ℕ}
    (hj : j < 3 * m) :
    orderKey n m φ σ (occ n j) =
      if σ (lit φ j).1 = (lit φ j).2 then 8 * (n + 3 * m + 1) + j
      else 3 * (8 * (n + 3 * m + 1)) +
        (3 * (j / 3) + (j % 3 + 3 - firstTrue φ σ (j / 3)) % 3) * 2 + 1 := by
  have h := orderKey_occ (n := n) (φ := φ) (σ := σ) hj (show 0 < 2 by omega)
  rw [Nat.add_zero] at h
  rw [h]
  split <;> simp

private theorem orderKey_y {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {j : ℕ}
    (hj : j < 3 * m) :
    orderKey n m φ σ (occ n j + 1) =
      if σ (lit φ j).1 = (lit φ j).2 then 6 * (8 * (n + 3 * m + 1)) + j
      else 3 * (8 * (n + 3 * m + 1)) +
        (3 * (j / 3) + (j % 3 + 3 - firstTrue φ σ (j / 3)) % 3) * 2 := by
  rw [orderKey_occ (n := n) (φ := φ) (σ := σ) hj (show 1 < 2 by omega)]
  split <;> simp

private theorem orderKey_sNode {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {l : ℕ × Bool}
    (hv : l.1 < n) :
    orderKey n m φ σ (sNode l) = (if σ l.1 = l.2 then 4 else 7) * (8 * (n + 3 * m + 1)) + l.1 := by
  obtain ⟨-, k1, -, k3⟩ := orderKey_var' (m := m) (φ := φ) (σ := σ) hv
  unfold sNode
  rcases l with ⟨v, _ | _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, k3]
    cases σ v <;> rfl
  · simp only [↓reduceIte, k1]

private theorem orderKey_tNode {n m : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {l : ℕ × Bool}
    (hv : l.1 < n) :
    orderKey n m φ σ (tNode l) = (if σ l.1 = l.2 then 5 else 2) * (8 * (n + 3 * m + 1)) + l.1 := by
  obtain ⟨k0, -, k2, -⟩ := orderKey_var' (m := m) (φ := φ) (σ := σ) hv
  unfold tNode
  rcases l with ⟨v, _ | _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, k0]
    cases σ v <;> rfl
  · simp only [↓reduceIte, k2]

private theorem gadget_keys {n : ℕ} {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool}
    (hl : ∀ j < 3 * φ.length, (lit φ j).1 < n)
    (hσ : ∀ c < φ.length, ∃ p < 3, σ (lit φ (3 * c + p)).1 = (lit φ (3 * c + p)).2)
    {z : ℕ} (hz : z < 9 * φ.length) {q : ℕ × ℕ × ℕ} (hq : q ∈ itemReqs n φ.length φ z) :
    orderKey n φ.length φ σ q.1 < orderKey n φ.length φ σ q.2.1 ∧
      ∀ q' ∈ itemReqs n φ.length φ z,
        orderKey n φ.length φ σ q'.1 < orderKey n φ.length φ σ q.1 ∨
          orderKey n φ.length φ σ q.2.1 < orderKey n φ.length φ σ q'.1 ∨ q'.1 = q.1 := by
  set m := φ.length with hm
  by_cases hz3 : z < 3 * m
  · -- the literal of occurrence `z`
    simp only [itemReqs, hz3, ↓reduceIte] at hq ⊢
    have hv := hl z hz3
    have ks := orderKey_sNode (m := m) (φ := φ) (σ := σ) hv
    have kt := orderKey_tNode (m := m) (φ := φ) (σ := σ) hv
    have kx := orderKey_x (n := n) (φ := φ) (σ := σ) hz3
    have ky := orderKey_y (n := n) (φ := φ) (σ := σ) hz3
    have hd : (z % 3 + 3 - firstTrue φ σ (z / 3)) % 3 < 3 := Nat.mod_lt _ (by omega)
    have hzc : z / 3 < m := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    by_cases ht : σ (lit φ z).1 = (lit φ z).2 <;>
      simp only [ht, ↓reduceIte] at ks kt kx ky <;>
      rcases hq with rfl | rfl <;> dsimp only <;> omega
  · by_cases h2 : z < 6 * m
    · -- the arc from occurrence `z - 3m` to the next one
      simp only [itemReqs, hz3, h2, ↓reduceIte] at hq ⊢
      set j := z - 3 * m with hj
      have hj3 : j < 3 * m := by omega
      have hn3 := nextOcc_lt hj3
      have kx := orderKey_x (n := n) (φ := φ) (σ := σ) hj3
      have ky := orderKey_y (n := n) (φ := φ) (σ := σ) hn3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      refine ⟨?_, fun q' hq' => ?_⟩
      · dsimp only
        rw [kx, ky]
        have hc : j / 3 < m := by omega
        obtain ⟨hk3, hk⟩ := firstTrue_spec (hσ (j / 3) hc)
        have hnj3 : nextOcc j / 3 = j / 3 := by unfold nextOcc; omega
        have hnjm : nextOcc j % 3 = (j % 3 + 1) % 3 := by unfold nextOcc; omega
        rw [hnj3, hnjm]
        by_cases htj : σ (lit φ j).1 = (lit φ j).2
        · simp only [htj, ↓reduceIte]
          split <;> omega
        · simp only [htj, ↓reduceIte]
          by_cases htn : σ (lit φ (nextOcc j)).1 = (lit φ (nextOcc j)).2
          · simp only [htn, ↓reduceIte]; omega
          · simp only [htn, ↓reduceIte]
            have hkj : firstTrue φ σ (j / 3) ≠ j % 3 := fun h => htj (by
              rw [show j = 3 * (j / 3) + firstTrue φ σ (j / 3) by omega]; exact hk)
            have hkn : firstTrue φ σ (j / 3) ≠ (j % 3 + 1) % 3 := fun h => htn (by
              rw [show nextOcc j = 3 * (j / 3) + firstTrue φ σ (j / 3) by unfold nextOcc; omega]
              exact hk)
            omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        exact Or.inr (Or.inr rfl)
    · -- a copy of the variable of occurrence `z - 6m`
      simp only [itemReqs, hz3, h2, ↓reduceIte] at hq ⊢
      have hv := hl (z - 6 * m) (by omega)
      obtain ⟨k0, k1, k2, k3⟩ := orderKey_var' (m := m) (φ := φ) (σ := σ) hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rcases hs : σ (lit φ (z - 6 * m)).1 <;>
        simp only [hs, Bool.false_eq_true, ite_false, ite_true] at k0 k1 k2 k3 <;>
        rcases hq with rfl | rfl <;> dsimp only <;> omega

private theorem order_of_sat {n : ℕ} {φ : List (List (ℕ × Bool))}
    (hwf : MonotoneThreeSat.WellFormed (n, φ)) {σ : ℕ → Bool}
    (hσ : ∀ c < φ.length, ∃ p < 3, σ (lit φ (3 * c + p)).1 = (lit φ (3 * c + p)).2) :
    ∃ π : List ℕ, π.Perm (List.range (4 * n + 6 * φ.length + 1)) ∧
      (∀ z ∈ List.range (9 * φ.length),
        lastWriter (gadgetSchedule n φ) π z = some (4 * n + 6 * φ.length)) ∧
      ∀ q ∈ gadgetReqs n φ,
        lastWriter (gadgetSchedule n φ) (π.takeWhile (· ≠ q.2.1)) q.2.2 = some q.1 := by
  have hl := lit_var_lt hwf
  set m := φ.length with hm
  set N := 4 * n + 6 * m + 1 with hN
  let key := orderKey n m φ σ
  let rank : ℕ → ℕ := fun u => u + key u * N
  have hinj : ∀ a < N, ∀ b < N, rank a = rank b → a = b := by
    intro a ha b hb h
    have := congrArg (· % N) h
    simp only [rank, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  set π := sortBy rank N with hπdef
  have hperm := sortBy_perm rank N
  have hπnd : π.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hmemπ : ∀ u < N, u ∈ π := fun u hu => hperm.mem_iff.2 (List.mem_range.2 hu)
  have hltN : ∀ u ∈ π, u < N := fun u hu => List.mem_range.1 (hperm.mem_iff.1 hu)
  have hidx : ∀ a < N, ∀ b < N, key a < key b → π.idxOf a < π.idxOf b := by
    intro a ha b hb h
    rw [hπdef, idxOf_sortBy_lt_iff hinj ha hb]
    change a + key a * N < b + key b * N
    have h1 : (key a + 1) * N ≤ key b * N := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at h1
    omega
  have hbetween : ∀ a < N, ∀ b < N, ∀ u < N, (key u < key a ∨ key b < key u ∨ u = a) →
      π.idxOf a < π.idxOf u → π.idxOf b ≤ π.idxOf u := by
    intro a ha b hb u hu h h'
    rcases h with h | h | rfl
    · have := hidx u hu a ha h; omega
    · have := hidx b hb u hu h; omega
    · omega
  have hF : key (4 * n + 6 * m) = 8 * (8 * (n + 3 * m + 1)) := orderKey_fin
  refine ⟨π, hperm, fun z hz => ?_, fun q hq => ?_⟩
  · have hz' := List.mem_range.1 hz
    rw [lastWriter_iff hπnd]
    refine ⟨(mem_write_gadget hz').2 (Or.inr rfl), hmemπ _ (by omega), fun u hu _ => ?_⟩
    by_cases huF : u = 4 * n + 6 * m
    · rw [huF]
    · have hu' : u < 4 * n + 6 * m := by have := hltN u hu; omega
      have := hidx u (by omega) (4 * n + 6 * m) (by omega)
        (by rw [hF]; exact orderKey_lt_fin hu')
      omega
  · obtain ⟨hz, hq'⟩ := mem_gadgetReqs.1 hq
    obtain ⟨-, hq1e, hq1, hq2o, hq2⟩ := itemReqs_spec hz hl hq'
    obtain ⟨hk, hk'⟩ := gadget_keys hl hσ hz hq'
    rw [lastWriter_before_iff hπnd]
    refine ⟨(mem_write_gadget hz).2 (Or.inl ⟨q, hq', rfl⟩), hmemπ _ (by omega),
      hidx _ (by omega) _ (by omega) hk, fun u hu hw hlt => ?_⟩
    have huN := hltN u hu
    refine hbetween _ (by omega) _ (by omega) _ huN ?_ hlt
    rcases (mem_write_gadget hz).1 hw with ⟨q', hq'', rfl⟩ | rfl
    · exact hk' q' hq''
    · refine Or.inr (Or.inl ?_)
      rw [hF]
      exact orderKey_lt_fin hq2

/-! ### Correctness of the reduction on well-formed instances -/

-- The VIEW SERIALIZABILITY instance built from a MONOTONE 3-SAT instance.
private def gadgetInstance (i : MonotoneThreeSat.MonotoneThreeSatInstance) :
    MultiversionSerializabilityInstance :=
  (4 * i.1 + 6 * i.2.length + 1, gadgetSchedule i.1 i.2)

private theorem wellFormed_gadgetInstance {i : MonotoneThreeSat.MonotoneThreeSatInstance}
    (hwf : MonotoneThreeSat.WellFormed i) : WellFormed (gadgetInstance i) := fun _ ha =>
  (gadget_action_spec (lit_var_lt (n := i.1) (φ := i.2) hwf) ha).2

private theorem feasible_gadgetInstance_iff {i : MonotoneThreeSat.MonotoneThreeSatInstance}
    (hwf : MonotoneThreeSat.WellFormed i) :
    ViewSerializabilityFeasible (gadgetInstance i) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  obtain ⟨n, φ⟩ := i
  have hl := lit_var_lt hwf
  have hpure := pure_gadget hl
  have hnd := nodup_gadget hl
  have hZ : ∀ q ∈ gadgetReqs n φ, q.2.2 ∈ List.range (9 * φ.length) := fun q hq =>
    List.mem_range.2 (mem_gadgetReqs.1 hq).1
  have hF : ∀ q ∈ gadgetReqs n φ, q.2.1 ≠ 4 * n + 6 * φ.length := fun q hq => by
    obtain ⟨hz, hq'⟩ := mem_gadgetReqs.1 hq
    have := itemReqs_spec hz hl hq'
    omega
  have hlt : ∀ a ∈ gadgetSchedule n φ, a.1 < 4 * n + 6 * φ.length + 1 := fun a ha =>
    (gadget_action_spec hl ha).2
  constructor
  · rintro ⟨π, hπ, hfin, hrv⟩
    have h := (viewEquivalent_pairs_iff hpure hnd hZ hF hlt hπ).1 ⟨hfin, hrv⟩
    exact feasible_of_order hwf hπ h.2
  · rintro ⟨assign, -, hsat⟩
    let σ : ℕ → Bool := fun x => assign.getD x false
    have hσ : ∀ c < φ.length, ∃ p < 3, σ (lit φ (3 * c + p)).1 = (lit φ (3 * c + p)).2 := by
      intro c hc
      have hC := List.getElem_mem hc
      have h3 := (hwf _ hC).1
      obtain ⟨l, hl', hlt'⟩ := (Cslib.Logic.LegacyPL.CNFClause.satisfies_def).1 (hsat _ hC)
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hl'
      refine ⟨p, by omega, ?_⟩
      rw [lit_eq (fun C hC => (hwf C hC).1) hc (by omega)]
      exact hlt'
    obtain ⟨π, hπ, h1, h2⟩ := order_of_sat hwf hσ
    obtain ⟨hfin, hrv⟩ := (viewEquivalent_pairs_iff hpure hnd hZ hF hlt hπ).2 ⟨h1, h2⟩
    exact ⟨π, hπ, hfin, hrv⟩

/-! ### The reduction is polynomial-time -/

section Poly

open Cslib.Complexity.PolynomialEncoding

private theorem polyRaw_all {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw (fun q : α × δ => p q.1 q.2)) :
    PolyRaw (fun a => (h a).all (p a)) := by
  have hm := PolyRaw.listMap hh hp
  have hf : PolyRaw (fun q : Bool × Bool => q.1 && q.2) :=
    PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd
  have hfold := PolyRaw.foldl hf 1 (fun c l => by simp [PolyRaw.encode_bool])
  -- Folding `&&` over the mapped list from `c` gives `c` and the `all` test.
  have key : ∀ (f : δ → Bool) (l : List δ) (c : Bool),
      (l.map f).foldl (fun c b => c && b) c = (c && l.all f) := by
    intro f l
    induction l with
    | nil => simp
    | cons x l ih => intro c; simp [ih, Bool.and_assoc]
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.const true) hm) hfold).congr fun a => ?_
  simp only
  rw [key]
  simp

-- Well-formedness of a MONOTONE 3-SAT instance, as a Boolean test.
private def clauseOK (n : ℕ) (C : List (ℕ × Bool)) : Bool :=
  decide (C.length = 3) && C.all (fun l => decide (l.1 < n)) &&
    (C.all (fun l => l.2) || C.all (fun l => !l.2))

private def wfb (i : MonotoneThreeSat.MonotoneThreeSatInstance) : Bool := i.2.all (clauseOK i.1)

private theorem wfb_iff (i : MonotoneThreeSat.MonotoneThreeSatInstance) :
    wfb i = true ↔ MonotoneThreeSat.WellFormed i := by
  unfold wfb clauseOK MonotoneThreeSat.WellFormed
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h C hC
    obtain ⟨⟨h1, h2⟩, h3⟩ := h C hC
    exact ⟨h1, h2, h3.imp (fun h l hl => h l hl) (fun h l hl => by simpa using h l hl)⟩
  · intro h C hC
    obtain ⟨h1, h2, h3⟩ := h C hC
    exact ⟨⟨h1, h2⟩, h3.imp (fun h l hl => h l hl) (fun h l hl => by simp [h l hl])⟩

private theorem polyRaw_wfb : PolyRaw wfb := by
  -- the context `(i, C)` and a literal `l`
  have hlt : PolyRaw (fun q : ((ℕ × List (List (ℕ × Bool))) × List (ℕ × Bool)) × (ℕ × Bool) =>
      decide (q.2.1 < q.1.1.1)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.comp PolyRaw.fst (PolyRaw.comp PolyRaw.fst PolyRaw.fst))) PolyRaw.natLt
  have hpos : PolyRaw (fun q : ((ℕ × List (List (ℕ × Bool))) × List (ℕ × Bool)) × (ℕ × Bool) =>
      q.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hneg : PolyRaw (fun q : ((ℕ × List (List (ℕ × Bool))) × List (ℕ × Bool)) × (ℕ × Bool) =>
      !q.2.2) := PolyRaw.boolOp (fun a _ => !a) hpos hpos
  have hC : PolyRaw (fun q : (ℕ × List (List (ℕ × Bool))) × List (ℕ × Bool) => q.2) :=
    PolyRaw.snd
  have h3 : PolyRaw (fun q : (ℕ × List (List (ℕ × Bool))) × List (ℕ × Bool) =>
      decide (q.2.length = 3)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.length) (PolyRaw.const 3))
      PolyRaw.natEq
  have hok : PolyRaw (fun q : (ℕ × List (List (ℕ × Bool))) × List (ℕ × Bool) =>
      clauseOK q.1.1 q.2) := by
    have a1 := polyRaw_all (p := fun q l => decide (l.1 < q.1.1)) hC hlt
    have a2 := polyRaw_all (p := fun _ l => l.2) hC hpos
    have a3 := polyRaw_all (p := fun _ l => !l.2) hC hneg
    exact (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) h3 a1)
      (PolyRaw.boolOp (· || ·) a2 a3)).congr fun q => rfl
  exact (polyRaw_all (h := fun i : ℕ × List (List (ℕ × Bool)) => i.2)
    (p := fun i C => clauseOK i.1 C) PolyRaw.snd hok).congr fun i => rfl

-- The requirements listed by occurrence, in the form the polynomial-time map builds them.
private def litReqsF (n : ℕ) (φ : List (List (ℕ × Bool))) : List (ℕ × ℕ × ℕ) :=
  φ.flatten.zipIdx.flatMap fun p =>
    [(occ n p.2, sNode p.1, p.2), (tNode p.1, occ n p.2 + 1, p.2)]

private def crossReqsF (n m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (3 * m)).map fun j => (occ n j, occ n (nextOcc j) + 1, 3 * m + j)

private def copyReqsF (m : ℕ) (φ : List (List (ℕ × Bool))) : List (ℕ × ℕ × ℕ) :=
  φ.flatten.zipIdx.flatMap fun p =>
    [(4 * p.1.1, 4 * p.1.1 + 1, 6 * m + p.2), (4 * p.1.1 + 2, 4 * p.1.1 + 3, 6 * m + p.2)]

private theorem zipIdx_eq_map_range {α : Type*} (l : List α) (d : α) :
    l.zipIdx = (List.range l.length).map fun j => (l.getD j d, j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < l.length := by simpa using h1
    simp [List.getElem_zipIdx, List.getElem?_eq_getElem hi]

private theorem gadgetReqs_eq {n : ℕ} {φ : List (List (ℕ × Bool))}
    (hlen : φ.flatten.length = 3 * φ.length) :
    gadgetReqs n φ = litReqsF n φ ++ crossReqsF n φ.length ++ copyReqsF φ.length φ := by
  unfold gadgetReqs litReqsF crossReqsF copyReqsF
  rw [show 9 * φ.length = 3 * φ.length + (3 * φ.length + 3 * φ.length) by omega, List.range_add,
    List.range_add, List.map_append, List.map_map, List.flatMap_append, List.flatMap_append,
    List.flatMap_map, List.flatMap_map, zipIdx_eq_map_range _ (0, true), hlen, List.flatMap_map,
    List.flatMap_map, List.append_assoc]
  congr 1
  · refine List.flatMap_congr fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [itemReqs, hj, ↓reduceIte, lit]
  · congr 1
    · rw [List.map_eq_flatMap]
      refine List.flatMap_congr fun j hj => ?_
      have hj := List.mem_range.1 hj
      simp only [itemReqs, show ¬ 3 * φ.length + j < 3 * φ.length by omega,
        show 3 * φ.length + j < 6 * φ.length by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    · refine List.flatMap_congr fun j hj => ?_
      have hj := List.mem_range.1 hj
      simp only [Function.comp_apply]
      rw [show 3 * φ.length + (3 * φ.length + j) = 6 * φ.length + j by omega]
      simp only [itemReqs, show ¬ 6 * φ.length + j < 3 * φ.length by omega,
        show ¬ 6 * φ.length + j < 6 * φ.length by omega, ↓reduceIte, Nat.add_sub_cancel_left, lit]

private def gadgetInstanceF (i : MonotoneThreeSat.MonotoneThreeSatInstance) :
    MultiversionSerializabilityInstance :=
  (4 * i.1 + 6 * i.2.length + 1,
    pairSchedule (litReqsF i.1 i.2 ++ crossReqsF i.1 i.2.length ++ copyReqsF i.2.length i.2)
      (4 * i.1 + 6 * i.2.length) (List.range (9 * i.2.length)))

private theorem length_flatten_three {φ : List (List (ℕ × Bool))} (hlen : ∀ C ∈ φ, C.length = 3) :
    φ.flatten.length = 3 * φ.length := by
  induction φ with
  | nil => rfl
  | cons C φ ih =>
    rw [List.flatten_cons, List.length_append, hlen C List.mem_cons_self,
      ih (fun C' hC' => hlen C' (List.mem_cons_of_mem _ hC')), List.length_cons]
    ring

private theorem gadgetInstanceF_eq {i : MonotoneThreeSat.MonotoneThreeSatInstance}
    (hwf : MonotoneThreeSat.WellFormed i) : gadgetInstanceF i = gadgetInstance i := by
  obtain ⟨n, φ⟩ := i
  have hlen := length_flatten_three (fun C hC => (hwf C hC).1)
  simp only [gadgetInstanceF, gadgetInstance, gadgetSchedule, gadgetReqs_eq hlen]

private theorem polyRaw_gadgetInstanceF : PolyRaw gadgetInstanceF := by
  have hbound : ∀ i : MonotoneThreeSat.MonotoneThreeSatInstance,
      i.2.length ≤ (BitstringEncoding.bitEncode i).length := fun i => by
    rw [PolyRaw.encode_prod, List.length_append]
    have := PolyRaw.length_le_encode_list i.2
    omega
  have hm : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance => i.2.length) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.length
  have hzip : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance => i.2.flatten.zipIdx) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.flatten) PolyRaw.zipIdx
  have hrange : ∀ k : ℕ, PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      List.range (k * i.2.length)) := fun k =>
    PolyRaw.range (PolyRaw.natMul (PolyRaw.const k) hm) (Polynomial.C k * Polynomial.X)
      (fun i => by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact Nat.mul_le_mul_left _ (hbound i))
  -- the requirements of the literals
  have hlit : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance => litReqsF i.1 i.2) := by
    have hj : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        q.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have hv : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        q.2.1.1) := PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
    have hb : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        q.2.1.2) := PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd
    have hn : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        q.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
    have hocc : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        occ q.1.1 q.2.2) :=
      (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hn)
        (PolyRaw.natMul (PolyRaw.const 2) hj)).congr fun q => rfl
    have hs : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        sNode q.2.1) :=
      (PolyRaw.ite hb (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hv) (PolyRaw.const 1))
        (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hv) (PolyRaw.const 3))).congr
          fun q => rfl
    have ht : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        tNode q.2.1) :=
      (PolyRaw.ite hb (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hv) (PolyRaw.const 2))
        (PolyRaw.natMul (PolyRaw.const 4) hv)).congr fun q => rfl
    exact (PolyRaw.listFlatMap (h := fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      i.2.flatten.zipIdx) (f := fun i p =>
        [(occ i.1 p.2, sNode p.1, p.2), (tNode p.1, occ i.1 p.2 + 1, p.2)]) hzip
      (PolyRaw.cons (PolyRaw.pair hocc (PolyRaw.pair hs hj)) (PolyRaw.singleton
        (PolyRaw.pair ht (PolyRaw.pair (PolyRaw.natAdd hocc (PolyRaw.const 1)) hj))))).congr
      fun i => rfl
  -- the arcs between consecutive occurrences of a clause
  have hcross : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      crossReqsF i.1 i.2.length) := by
    have hj : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ℕ => q.2) :=
      PolyRaw.snd
    have hn : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ℕ => q.1.1) :=
      PolyRaw.comp PolyRaw.fst PolyRaw.fst
    have hmq : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ℕ => q.1.2.length) :=
      (PolyRaw.comp (PolyRaw.fst (α := MonotoneThreeSat.MonotoneThreeSatInstance) (β := ℕ))
        hm).congr fun _ => rfl
    have hq3 : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ℕ => 3 * (q.2 / 3)) :=
      PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.natDiv hj (PolyRaw.const 3))
    have hr : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ℕ =>
        q.2 - 3 * (q.2 / 3) + 1) := PolyRaw.natAdd (PolyRaw.natSub hj hq3) (PolyRaw.const 1)
    have hnext : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ℕ => nextOcc q.2) :=
      (PolyRaw.natAdd hq3 (PolyRaw.ite
        (PolyRaw.comp (PolyRaw.pair hr (PolyRaw.const 3)) PolyRaw.natLt) hr
        (PolyRaw.const 0))).congr fun q => by
          unfold nextOcc
          split <;> simp_all <;> omega
    have hocc : ∀ {g : MonotoneThreeSat.MonotoneThreeSatInstance × ℕ → ℕ}, PolyRaw g →
        PolyRaw (fun q => occ q.1.1 (g q)) := fun hg =>
      (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hn)
        (PolyRaw.natMul (PolyRaw.const 2) hg)).congr fun q => rfl
    exact (PolyRaw.listMap (h := fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      List.range (3 * i.2.length)) (f := fun i j =>
        (occ i.1 j, occ i.1 (nextOcc j) + 1, 3 * i.2.length + j)) (hrange 3)
      (PolyRaw.pair (hocc hj) (PolyRaw.pair (PolyRaw.natAdd (hocc hnext) (PolyRaw.const 1))
        (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) hmq) hj)))).congr fun i => rfl
  -- the copies of the variables
  have hcopy : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      copyReqsF i.2.length i.2) := by
    have hj : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        q.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have hv : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        q.2.1.1) := PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
    have hmq : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        q.1.2.length) :=
      (PolyRaw.comp (PolyRaw.fst (α := MonotoneThreeSat.MonotoneThreeSatInstance)
        (β := (ℕ × Bool) × ℕ)) hm).congr fun _ => rfl
    have h4 : ∀ k : ℕ, PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance ×
        ((ℕ × Bool) × ℕ) => 4 * q.2.1.1 + k) := fun k =>
      PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hv) (PolyRaw.const k)
    have hz : PolyRaw (fun q : MonotoneThreeSat.MonotoneThreeSatInstance × ((ℕ × Bool) × ℕ) =>
        6 * q.1.2.length + q.2.2) := PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 6) hmq) hj
    exact (PolyRaw.listFlatMap (h := fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      i.2.flatten.zipIdx) (f := fun i p =>
        [(4 * p.1.1, 4 * p.1.1 + 1, 6 * i.2.length + p.2),
          (4 * p.1.1 + 2, 4 * p.1.1 + 3, 6 * i.2.length + p.2)]) hzip
      (PolyRaw.cons (PolyRaw.pair ((h4 0).congr fun q => by simp) (PolyRaw.pair (h4 1) hz))
        (PolyRaw.singleton (PolyRaw.pair (h4 2) (PolyRaw.pair (h4 3) hz))))).congr fun i => rfl
  -- the write-read pairs and the final writes
  have hreqs := PolyRaw.append (PolyRaw.append hlit hcross) hcopy
  have hpairs : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      (litReqsF i.1 i.2 ++ crossReqsF i.1 i.2.length ++ copyReqsF i.2.length i.2).flatMap
        pairBlock) := by
    have hq1 : PolyRaw (fun x : MonotoneThreeSat.MonotoneThreeSatInstance × (ℕ × ℕ × ℕ) =>
        x.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have hq2 : PolyRaw (fun x : MonotoneThreeSat.MonotoneThreeSatInstance × (ℕ × ℕ × ℕ) =>
        x.2.2.1) :=
      (PolyRaw.comp (PolyRaw.snd (α := MonotoneThreeSat.MonotoneThreeSatInstance)
        (β := ℕ × ℕ × ℕ)) (PolyRaw.snd_fst (β := ℕ) (γ := ℕ) (δ := ℕ))).congr fun _ => rfl
    have hq3 : PolyRaw (fun x : MonotoneThreeSat.MonotoneThreeSatInstance × (ℕ × ℕ × ℕ) =>
        x.2.2.2) :=
      (PolyRaw.comp (PolyRaw.snd (α := MonotoneThreeSat.MonotoneThreeSatInstance)
        (β := ℕ × ℕ × ℕ)) (PolyRaw.snd_snd (β := ℕ) (γ := ℕ) (δ := ℕ))).congr fun _ => rfl
    exact PolyRaw.listFlatMap (f := fun _ q => pairBlock q) hreqs
      (PolyRaw.cons (PolyRaw.pair hq1 (PolyRaw.pair hq3 (PolyRaw.const true)))
        (PolyRaw.singleton (PolyRaw.pair hq2 (PolyRaw.pair hq3 (PolyRaw.const false)))))
  have hF : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      4 * i.1 + 6 * i.2.length) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) PolyRaw.fst)
      (PolyRaw.natMul (PolyRaw.const 6) hm)
  have hfin : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance =>
      (List.range (9 * i.2.length)).map fun z => (4 * i.1 + 6 * i.2.length, z, true)) :=
    PolyRaw.listMap (f := fun i z => (4 * i.1 + 6 * i.2.length, z, true)) (hrange 9)
      (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hF) (PolyRaw.pair PolyRaw.snd (PolyRaw.const true)))
  exact (PolyRaw.pair (PolyRaw.natAdd hF (PolyRaw.const 1)) (PolyRaw.append hpairs hfin)).congr
    fun i => rfl

/-! ### The reduction -/

-- The unsatisfiable formula `x ∧ ¬x`, a well-formed MONOTONE 3-SAT instance.
private def noInstance : MonotoneThreeSat.MonotoneThreeSatInstance :=
  (1, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]])

private theorem wellFormed_noInstance : MonotoneThreeSat.WellFormed noInstance :=
  (wfb_iff noInstance).1 rfl

private theorem not_feasible_noInstance :
    ¬ MonotoneThreeSat.MonotoneThreeSatFeasible noInstance := by
  rintro ⟨assign, -, hsat⟩
  have h1 := hsat [(0, true), (0, true), (0, true)] (by simp [noInstance])
  have h2 := hsat [(0, false), (0, false), (0, false)] (by simp [noInstance])
  simp only [Cslib.Logic.LegacyPL.CNFClause.satisfies_def, List.mem_cons, List.not_mem_nil,
    or_false, or_self, exists_eq_left] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by simp)

-- A malformed instance is replaced by `x ∧ ¬x`.
private def fixInstance (i : MonotoneThreeSat.MonotoneThreeSatInstance) :
    MonotoneThreeSat.MonotoneThreeSatInstance := if wfb i then i else noInstance

private theorem wellFormed_fixInstance (i : MonotoneThreeSat.MonotoneThreeSatInstance) :
    MonotoneThreeSat.WellFormed (fixInstance i) := by
  unfold fixInstance
  split
  · exact (wfb_iff i).1 (by assumption)
  · exact wellFormed_noInstance

-- Decode a MONOTONE 3-SAT instance and build the schedule; a bit string that does not decode
-- goes to the schedule of `x ∧ ¬x`.
private def reduceVS (x : List Bool) : List Bool :=
  BitstringEncoding.bitEncode ((BitstringEncoding.bitDecode
    (α := MonotoneThreeSat.MonotoneThreeSatInstance) x).elim (gadgetInstanceF noInstance)
      fun i => gadgetInstanceF (fixInstance i))

private theorem isPolyTime_reduceVS : MetaMathlibExt.ComplexityTheory.IsPolyTime reduceVS :=
  (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_bool))))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_bool))))
    ((PolyRaw.comp (PolyRaw.ite polyRaw_wfb PolyRaw.id (PolyRaw.const noInstance))
      polyRaw_gadgetInstanceF).congr fun _ => rfl) _).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem monotoneThreeSatDec_eq (x : List Bool) :
    MonotoneThreeSat.monotoneThreeSatDec x = viewSerializabilityDec (reduceVS x) := by
  classical
  have hno : viewSerializabilityDec (BitstringEncoding.bitEncode (gadgetInstanceF noInstance)) =
      false := by
    simp only [viewSerializabilityDec, BitstringEncoding.bitDecode_bitEncode,
      gadgetInstanceF_eq wellFormed_noInstance, decide_eq_false_iff_not, not_and]
    exact fun _ h =>
      not_feasible_noInstance ((feasible_gadgetInstance_iff wellFormed_noInstance).1 h)
  unfold reduceVS MonotoneThreeSat.monotoneThreeSatDec
  cases h : BitstringEncoding.bitDecode (α := MonotoneThreeSat.MonotoneThreeSatInstance) x with
  | none => exact hno.symm
  | some i =>
    simp only [Option.elim]
    by_cases hw : wfb i = true
    · have hwf := (wfb_iff i).1 hw
      simp only [fixInstance, hw, ↓reduceIte, viewSerializabilityDec,
        BitstringEncoding.bitDecode_bitEncode, gadgetInstanceF_eq hwf]
      exact decide_eq_decide.mpr ⟨fun h => ⟨wellFormed_gadgetInstance hwf,
        (feasible_gadgetInstance_iff hwf).2 h.2⟩,
        fun h => ⟨hwf, (feasible_gadgetInstance_iff hwf).1 h.2⟩⟩
    · have hw' : wfb i = false := by simpa using hw
      simp only [fixInstance, hw', Bool.false_eq_true, ↓reduceIte]
      rw [hno]
      exact decide_eq_false fun h => hw ((wfb_iff i).2 h.1)

/-- **SAT reduces to VIEW SERIALIZABILITY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Johnson (1983), Section 3; Yannakakis (1984); Papadimitriou
(1979). -/
public theorem satDec_polyManyOneRed_viewSerializability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec viewSerializabilityDec := by
  obtain ⟨f, hf, hfx⟩ := MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨reduceVS ∘ f, hf.comp isPolyTime_reduceVS, fun x => by
    rw [hfx, Function.comp_apply, monotoneThreeSatDec_eq]⟩

end Poly

end MetaMathlibExt.Complexity.NPComplete.ViewSerializability
