/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Forall2

/-!
# Three-processor job-shop scheduling with at most two tasks per job belongs to NP

Each certificate row gives a job tag and a list of triples (processor, start, finish).
The verifier reads jobs and rows in lockstep, checking each task against its triple.
Increasing tags distinguish even identical jobs in the cross-job comparisons. Within a job,
two different tasks necessarily use different processors. A machine cannot have two equal
start times, even for tasks of length zero.

The times are binary and bounded by the deadline. The verifier compares them directly,
without enumerating any time slots.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open JobShopScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Slot := ℕ × ℕ × ℕ
private abbrev Row := ℕ × List Slot
private abbrev Job := List (ℕ × ℕ)

private def Fits (D : ℕ) (t : ℕ × ℕ) (s : Slot) : Prop :=
  1 ≤ t.2 ∧ t.2 ≤ 3 ∧ s.1 = t.2 ∧ s.2.1 + t.1 = s.2.2 ∧ s.2.2 ≤ D

private def Local (D : ℕ) (a : Job) (r : Row) : Prop :=
  a ≠ [] ∧ a.length ≤ 2 ∧ (a.IsChain fun t u => t.2 ≠ u.2) ∧
    (r.2.IsChain fun s v => s.2.2 ≤ v.2.1) ∧ List.Forall₂ (Fits D) a r.2

private def Separated (s v : Slot) : Prop :=
  s.1 = v.1 → s.2.1 ≠ v.2.1 ∧ (s.2.1 < v.2.1 → s.2.2 ≤ v.2.1)

private def Valid (i : JobShopSchedulingInstance) (c : List Row) : Prop :=
  i.1 = 3 ∧ 0 < i.2.2 ∧ List.Forall₂ (Local i.2.2) i.2.1 c ∧
    (c.IsChain fun r q => r.1 < q.1) ∧
    ∀ r ∈ c, ∀ q ∈ c, r.1 ≠ q.1 → ∀ s ∈ r.2, ∀ v ∈ q.2, Separated s v

private theorem sound {i : JobShopSchedulingInstance} {c : List Row} (hc : Valid i c) :
    RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  obtain ⟨hm, hd, hr, htags, hcross⟩ := hc
  let row (j : Fin i.2.1.length) := c.get (j.cast hr.length_eq)
  have loc (j : Fin i.2.1.length) : Local i.2.2 (i.2.1.get j) (row j) :=
    (List.forall₂_iff_get.mp hr).2 j.val j.isLt (j.cast hr.length_eq).isLt
  have matchRow (j : Fin i.2.1.length) := (loc j).2.2.2.2
  let slot (t : Task i) := (row t.1).2.get (t.2.cast (matchRow t.1).length_eq)
  have fits (t : Task i) : Fits i.2.2 ((i.2.1.get t.1).get t.2) (slot t) :=
    (List.forall₂_iff_get.mp (matchRow t.1)).2 t.2.val t.2.isLt
      (t.2.cast (matchRow t.1).length_eq).isLt
  have finish (t : Task i) : (slot t).2.1 + taskLength i t = (slot t).2.2 :=
    (fits t).2.2.2.1
  constructor
  · refine ⟨⟨by omega, List.forall_mem_iff_get.mpr fun j => (loc j).1, ?_,
        List.forall_mem_iff_get.mpr fun j => (loc j).2.2.1, hd⟩, hm,
      List.forall_mem_iff_get.mpr fun j => (loc j).2.1⟩
    rw [hm]
    exact List.forall_mem_iff_get.mpr fun j => List.forall_mem_iff_get.mpr fun k =>
      ⟨(fits ⟨j, k⟩).1, (fits ⟨j, k⟩).2.1⟩
  have tags : (c.map Prod.fst).Nodup := by
    have h : (c.map Prod.fst).IsChain (· < ·) := (List.isChain_map _).mpr htags
    exact h.pairwise.imp fun hlt => ne_of_lt hlt
  have sep (t u : Task i) (hp : taskProcessor i t = taskProcessor i u) (hne : t ≠ u) :
      (slot t).2.1 ≠ (slot u).2.1 ∧ ((slot t).2.1 < (slot u).2.1 →
        (slot t).2.2 ≤ (slot u).2.1) := by
    have htag : (row t.1).1 ≠ (row u.1).1 := by
      intro he
      have hj : t.1 = u.1 := by
        have hl : i.2.1.length = (c.map Prod.fst).length := by rw [List.length_map, hr.length_eq]
        have h := tags.get_inj_iff (i := t.1.cast hl) (j := u.1.cast hl)
        have hh := h.mp (by simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast,
          row] using he)
        have hv := congrArg Fin.val hh
        exact Fin.ext hv
      obtain ⟨j, k⟩ := t
      obtain ⟨j', l⟩ := u
      change j = j' at hj
      subst j'
      have hl := (loc j).2.1
      have ha := (loc j).2.2.1
      have hk : k.val ≠ l.val := fun h => hne (by rw [Fin.ext h])
      change ((i.2.1.get j).get k).2 = ((i.2.1.get j).get l).2 at hp
      rcases show l.val = k.val + 1 ∨ k.val = l.val + 1 by omega with h | h
      · exact (ha.getElem k.val (by omega)) (by simpa only [List.get_eq_getElem, h] using hp)
      · exact (ha.getElem l.val (by omega)) (by simpa only [List.get_eq_getElem, h] using hp.symm)
    exact hcross (row t.1) (List.get_mem ..) (row u.1) (List.get_mem ..) htag
      (slot t) (List.get_mem ..) (slot u) (List.get_mem ..)
      ((fits t).2.2.1.trans (hp.trans (fits u).2.2.1.symm))
  refine ⟨fun t => (slot t).2.1, fun t u hp he => by_contra fun hn => (sep t u hp hn).1 he,
    fun t u hp hlt => ?_, fun j k l h => ?_, fun j k _ => ?_⟩
  · rw [finish]
    exact (sep u t hp.symm (fun he => (ne_of_lt hlt) (by rw [he]))).2 hlt
  · rw [finish]
    have hl := (matchRow j).length_eq
    have hh := (loc j).2.2.2.1.getElem k.val (by omega)
    simpa only [slot, List.get_eq_getElem, Fin.val_cast, h] using hh
  · rw [finish]
    exact (fits ⟨j, k⟩).2.2.2.2

private def recordSlot {i : JobShopSchedulingInstance} (σ : Task i → ℕ) (t : Task i) : Slot :=
  (taskProcessor i t, σ t, σ t + taskLength i t)

private def recordRow {i : JobShopSchedulingInstance} (σ : Task i → ℕ)
    (j : Fin i.2.1.length) : Row :=
  (j.val, List.ofFn fun k => recordSlot σ ⟨j, k⟩)

private theorem complete {i : JobShopSchedulingInstance} (hw : RestrictedWellFormed i)
    (hf : JobShopSchedulingFeasible i) :
    ∃ c : List Row, (∀ r ∈ c, r.1 < i.2.1.length) ∧ Valid i c := by
  obtain ⟨⟨-, hne, hp, ha, hd⟩, hm, hlen⟩ := hw
  obtain ⟨σ, hinj, hmach, hstep, hlast⟩ := hf
  have bound (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2 := by
    have := hlen _ (i.2.1.get_mem j)
    by_cases h : k.val + 1 = (i.2.1.get j).length
    · exact hlast j k h
    let l : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
    exact (hstep j k l rfl).trans ((Nat.le_add_right _ _).trans
      (hlast j l (by change k.val + 1 + 1 = _; omega)))
  refine ⟨List.ofFn (recordRow σ), ?_, hm, hd, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact j.isLt
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    rw [List.get_ofFn]
    let a : Fin i.2.1.length := ⟨j, hj⟩
    refine ⟨hne _ (List.get_mem _ a), hlen _ (List.get_mem _ a), ha _ (List.get_mem _ a), ?_, ?_⟩
    · change (recordRow σ a).2.IsChain _
      simp only [recordRow, List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn]
      exact fun k hk => hstep a ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
    · change List.Forall₂ _ (i.2.1.get a) (recordRow σ a).2
      refine List.forall₂_iff_get.mpr ⟨by simp [recordRow], fun k hk hk' => ?_⟩
      simp only [recordRow, List.get_ofFn]
      let b : Fin (i.2.1.get a).length := ⟨k, hk⟩
      have hb := hp _ (List.get_mem _ a) _ (List.get_mem _ b)
      exact ⟨hb.1, hb.2.trans_eq hm, rfl, rfl, bound a b⟩
  · apply List.Pairwise.isChain
    exact List.pairwise_ofFn.mpr fun _ _ h => h
  · intro r hr q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hq
    intro hne s hs v hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hv
    intro he
    exact ⟨fun h => hne (congrArg (fun t : Task i => t.1.val) (hinj ⟨j, k⟩ ⟨l, b⟩ he h)),
      hmach ⟨l, b⟩ ⟨j, k⟩ he.symm⟩

/-! ### Certificate size -/

private theorem listBound {α : Type} [BitstringEncoding α] {xs : List α} {m : ℕ}
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ m) :
    (bitEncode xs).length ≤ xs.length * (2 * m + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length, Nat.add_comm]
    exact Nat.add_le_add (ih h.2) (by omega)

private theorem short {x : List Bool} {i : JobShopSchedulingInstance} {c : List Row}
    (hx : bitDecode x = some i) (htags : ∀ r ∈ c, r.1 < i.2.1.length) (hv : Valid i c) :
    (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hd : i.2.2.size ≤ x.length + 1 := by
    obtain ⟨p, q, h, -, hq⟩ := decoded_pair_parts hx
    obtain ⟨r, d, hr, -, hd⟩ := decoded_pair_parts hq
    have he : decodeNat d = i.2.2 := Option.some.inj hd
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le d).trans
    rw [h, hr, List.length_append, List.length_append]
    omega
  have hr := hv.2.2.1
  have hc : c.length ≤ x.length := hr.length_eq ▸ hn
  have slotBound (a : Job) (r : Row) (hl : Local i.2.2 a r) :
      (bitEncode r.2).length ≤ 2 * (2 * (3 * x.length + 9) + 1) := by
    have hf := hl.2.2.2.2
    refine le_trans (listBound (m := 3 * x.length + 9) ?_)
      (Nat.mul_le_mul_right _ (hf.length_eq.symm.le.trans hl.2.1))
    intro s hs
    obtain ⟨k, rfl⟩ := List.get_of_mem hs
    have ht := (List.forall₂_iff_get.mp hf).2 k.val (by rw [hf.length_eq]; exact k.isLt) k.isLt
    generalize r.2.get k = u at ht ⊢
    have hp : u.1.size ≤ 2 := Nat.size_le.mpr (by have := ht.2.2.1; have := ht.2.1; omega)
    have he := (Nat.size_le_size ht.2.2.2.2).trans hd
    have hs : u.2.1.size ≤ u.2.2.size := Nat.size_le_size (by have := ht.2.2.2.1; omega)
    change (delimit (encodeNat u.1) ++ (delimit (encodeNat u.2.1) ++ encodeNat u.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega
  refine le_trans (listBound (m := 14 * x.length + 39) ?_) ?_
  · intro r h
    have ht : r.1.size ≤ x.length := Nat.size_le.mpr
      ((lt_of_lt_of_le (htags r h) hn).trans (Nat.lt_two_pow_self))
    obtain ⟨k, rfl⟩ := List.get_of_mem h
    have hl := (List.forall₂_iff_get.mp hr).2 k.val (by rw [hr.length_eq]; exact k.isLt) k.isLt
    have hs := slotBound _ (c.get k) hl
    change (delimit (encodeNat (c.get k).1) ++ bitEncode (c.get k).2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega
  · apply (Nat.mul_le_mul_right _ hc).trans
    nlinarith

/-! ### Reading framed lists -/

private abbrev Bits := List Bool

private theorem every_iff {α : Type} [BitstringEncoding α] {xs : List α} {x c : Bits}
    {P : Bits → Bits → Bool} {R : α → Prop} (hx : bitDecode x = some xs)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ R a)) :
    allF P c x = true ↔ ∀ a ∈ xs, R a := by
  classical
  rw [allF_decode (Q := fun a => decide (R a)) hx fun b a hb =>
    Bool.eq_iff_iff.mpr ((h b a hb).trans (by simp))]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem lockstep_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs : List α} {ys : List β} {x y c : Bits} {P : Bits → Bits → Bits → Bool}
    {R : α → β → Prop} (hx : bitDecode x = some xs) (hy : bitDecode y = some ys)
    (h : ∀ p q a b, bitDecode p = some a → bitDecode q = some b → (P c p q = true ↔ R a b)) :
    all2 P c x y = true ↔ List.Forall₂ R xs ys := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy fun p q a b hp hq =>
    Bool.eq_iff_iff.mpr ((h p q a b hp hq).trans (by simp)), List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

-- Shift the list by one frame. An empty payload at each end cannot encode a pair.
private def adjacent (P : Bits → Bits → Bool) (w : Bits) : Bool :=
  all2 (fun _ p q => p.isEmpty || q.isEmpty || P p q) [] (delimit [] ++ w) (w ++ delimit [])

private theorem adjacent_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {w : Bits} {xs : List (α × β)} {P : Bits → Bits → Bool} {R : α × β → α × β → Prop}
    (hw : bitDecode w = some xs)
    (h : ∀ p q a b, bitDecode p = some a → bitDecode q = some b → (P p q = true ↔ R a b)) :
    adjacent P w = true ↔ xs.IsChain R := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some xs at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [adjacent, blocks_decode_sound hb, show delimit [] ++ (bs.map delimit).flatten =
    (([] :: bs).map delimit).flatten by simp, show (bs.map delimit).flatten ++ delimit [] =
    ((bs ++ [[]]).map delimit).flatten by simp, all2_frames]
  have nonempty {p : Bits} {a : α × β} (hp : bitDecode p = some a) : p.isEmpty = false := by
    cases p with
    | nil => exact nomatch (show (none : Option (α × β)) = some a from hp)
    | cons => rfl
  clear hb hm hw
  induction hf with
  | nil => simp
  | @cons p a bs as hp hs ih =>
    cases hs with
    | nil => simp
    | @cons q b cs ds hq _ =>
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, List.length_cons,
        List.length_append, List.length_nil, decide_eq_true_eq, eq_self, true_and,
        List.isEmpty_nil, Bool.true_or, Bool.true_and, Bool.and_eq_true, nonempty hp,
        nonempty hq, Bool.false_or, h p q a b hp hq, List.isChain_cons_cons] at ih ⊢
      exact and_congr_right fun _ => ih

/-! ### The verifier on bit strings -/

private def slotTest (d t s : Bits) : Bool :=
  decide (0 < decodeNat (afterFrame t)) &&
    (!decide (3 < decodeNat (afterFrame t)) &&
    (decide (decodeNat (firstFrame s) = decodeNat (afterFrame t)) &&
    (decide (decodeNat (firstFrame (afterFrame s)) + decodeNat (firstFrame t) =
      decodeNat (afterFrame (afterFrame s))) &&
    !decide (decodeNat d < decodeNat (afterFrame (afterFrame s))))))

private def localTest (d a r : Bits) : Bool :=
  frameLt [] a && (!frameLt (encodeNat 2) a &&
    (adjacent (fun t u => !decide (decodeNat (afterFrame t) = decodeNat (afterFrame u))) a &&
    (adjacent (fun s v => !decide (decodeNat (firstFrame (afterFrame v)) <
      decodeNat (afterFrame (afterFrame s)))) (afterFrame r) &&
    all2 slotTest d a (afterFrame r))))

private def separateTest (s v : Bits) : Bool :=
  !decide (decodeNat (firstFrame s) = decodeNat (firstFrame v)) ||
    (!decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (firstFrame (afterFrame v))) &&
    (!decide (decodeNat (firstFrame (afterFrame s)) < decodeNat (firstFrame (afterFrame v))) ||
    !decide (decodeNat (firstFrame (afterFrame v)) < decodeNat (afterFrame (afterFrame s)))))

private def crossTest (r q : Bits) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame q)) ||
    allF (fun vs s => allF separateTest s vs) (afterFrame q) (afterFrame r)

private def check (x w : Bits) : Bool :=
  decide (decodeNat (firstFrame x) = 3) && (decide (0 < decodeNat (afterFrame (afterFrame x))) &&
    (all2 localTest (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) w &&
    (adjacent (fun r q => decide (decodeNat (firstFrame r) < decodeNat (firstFrame q))) w &&
    allF (fun rows r => allF crossTest r rows) w w)))

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := JobShopSchedulingInstance) p.1).isSome &&
    (bitDecode (α := List Row) p.2).isSome && check p.1 p.2

private theorem natVal {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem slotTest_iff {d t s : Bits} {D : ℕ} {a : ℕ × ℕ} {u : Slot}
    (hd : bitDecode d = some D) (ht : bitDecode t = some a) (hs : bitDecode s = some u) :
    slotTest d t s = true ↔ Fits D a u := by
  obtain ⟨ht₁, ht₂⟩ := decode_pair_fields ht
  obtain ⟨hs₁, hsf⟩ := decode_pair_fields hs
  obtain ⟨hs₂, hs₃⟩ := decode_pair_fields hsf
  simp only [slotTest, Fits, natVal hd, natVal ht₁, natVal ht₂, natVal hs₁, natVal hs₂,
    natVal hs₃, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt]
  rfl

private theorem localTest_iff {d a r : Bits} {D : ℕ} {j : Job} {q : Row}
    (hd : bitDecode d = some D) (ha : bitDecode a = some j) (hr : bitDecode r = some q) :
    localTest d a r = true ↔ Local D j q := by
  have hs := (decode_pair_fields hr).2
  simp only [localTest, Local, Bool.and_eq_true, frameLt_decode ha,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq]
  refine and_congr List.length_pos_iff (and_congr Iff.rfl (and_congr (adjacent_iff ha ?_)
    (and_congr (adjacent_iff hs ?_) (lockstep_iff ha hs fun _ _ _ _ => slotTest_iff hd))))
  · intro p q a b hp hq
    simp [natVal (decode_pair_fields hp).2, natVal (decode_pair_fields hq).2]
  · intro p q a b hp hq
    simp [natVal (decode_pair_fields (decode_pair_fields hp).2).2,
      natVal (decode_pair_fields (decode_pair_fields hq).2).1]

private theorem separateTest_iff {s v : Bits} {a b : Slot} (hs : bitDecode s = some a)
    (hv : bitDecode v = some b) : separateTest s v = true ↔ Separated a b := by
  obtain ⟨ha, ha'⟩ := decode_pair_fields hs
  obtain ⟨hb, hb'⟩ := decode_pair_fields hv
  obtain ⟨has, haf⟩ := decode_pair_fields ha'
  have hbs := (decode_pair_fields hb').1
  simp only [separateTest, Separated, natVal ha, natVal hb, natVal has, natVal haf, natVal hbs,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    ← imp_iff_not_or, ne_eq]
  simp only [not_lt]

private theorem crossTest_iff {r q : Bits} {a b : Row} (hr : bitDecode r = some a)
    (hq : bitDecode q = some b) :
    crossTest r q = true ↔ (a.1 ≠ b.1 → ∀ s ∈ a.2, ∀ v ∈ b.2, Separated s v) := by
  obtain ⟨ha, hs⟩ := decode_pair_fields hr
  obtain ⟨hb, hv⟩ := decode_pair_fields hq
  rw [crossTest, Bool.or_eq_true, natVal ha, natVal hb, decide_eq_true_eq, imp_iff_not_or,
    not_not]
  refine or_congr_right (every_iff hs ?_)
  exact fun _ _ hp => every_iff hv fun _ _ hu => separateTest_iff hp hu

private theorem verify_iff {x w : Bits} {i : JobShopSchedulingInstance} {c : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = true ↔ Valid i c := by
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨ha, hd⟩ := decode_pair_fields hr
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, Valid, natVal hm,
    natVal hd, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (lockstep_iff ha hw fun _ _ _ _ => localTest_iff hd) (and_congr (adjacent_iff hw ?_) ?_)))
  · intro p q a b hp hq
    simp [natVal (decode_pair_fields hp).1, natVal (decode_pair_fields hq).1]
  · exact every_iff hw fun _ _ hp => every_iff hw fun _ _ hq => crossTest_iff hp hq

/-! ### Polynomial time on arbitrary inputs -/

private theorem polyAdjacent {P : Bits → Bits → Bool} {w : Bits → Bits}
    (h : IsPolyTime fun s => P (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    (hw : IsPolyTime w) : IsPolyTime fun s => adjacent P (w s) := by
  unfold adjacent
  apply polyAll2 _ (polyConst []) (polyPack (polyConst []) hw)
    (StreamScan.polyAppend hw (polyConst (delimit [])))
  exact combine Bool.or (combine Bool.or ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty)
    ((polyAfterFrame.comp polyAfterFrame).comp polyIsEmpty)) h

-- Asking whether the two selected summands meet the target checks the claimed finish time.
open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF in
private theorem polyFinish {s l f : Bits → Bits} (hs : IsPolyTime s) (hl : IsPolyTime l)
    (hf : IsPolyTime f) :
    IsPolyTime fun x => decide (decodeNat (s x) + decodeNat (l x) = decodeNat (f x)) := by
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have input := polyPack (hf.comp norm) (polyPack (hs.comp norm)
    ((hl.comp norm).comp StreamScan.polyDelimit))
  have test := (StreamScan.polyPair input (polyConst [true, true])).comp isPolyTime_ssCheck
  convert test using 2 with x
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff]
  simpa [encodeSS, SSVerify.pick] using
    (SSVerify.ssCheck_encode [decodeNat (s x), decodeNat (l x)] (decodeNat (f x)) [true, true]).symm

private theorem polyLocal : IsPolyTime fun s => localTest (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := a.comp f
  have q := a.comp a
  have hslot : IsPolyTime fun s => slotTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have proc := p.comp a
    have start := (q.comp a).comp f
    have finish := (q.comp a).comp a
    exact combine Bool.and (polyNatLt (polyConst []) proc)
      (combine Bool.and (polyNotB (polyNatLt (polyConst (encodeNat 3)) proc))
      (combine Bool.and (polyNatEq (q.comp f) proc)
      (combine Bool.and (polyFinish start (p.comp f) finish) (polyNotB (polyNatLt f finish)))))
  unfold localTest
  refine combine Bool.and (polyFrameLt (polyConst []) p)
    (combine Bool.and (polyNotB (polyFrameLt (polyConst (encodeNat 2)) p))
    (combine Bool.and (polyAdjacent ?_ p) (combine Bool.and (polyAdjacent ?_ (q.comp a))
      (polyAll2 hslot f p (q.comp a)))))
  · exact polyNotB (polyNatEq (p.comp a) (q.comp a))
  · exact polyNotB (polyNatLt ((q.comp a).comp f) ((p.comp a).comp a))

private theorem polyCross : IsPolyTime fun s => crossTest (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := (f.comp a).comp f
  have v := (a.comp a).comp f
  have hp := polyNatEq (f.comp f) (a.comp f)
  have hsep : IsPolyTime fun s => separateTest (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB hp) (combine Bool.and (polyNotB (polyNatEq u v))
      (combine Bool.or (polyNotB (polyNatLt u v)) (polyNotB (polyNatLt v ((f.comp a).comp a)))))
  exact combine Bool.or hp (polyAllF (P := fun vs s => allF separateTest s vs)
    (polyAllF hsep a f) (a.comp a) (f.comp a))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have d := (hx.comp polyAfterFrame).comp polyAfterFrame
  have rows := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hcross := polyAllF (P := fun rows r => allF crossTest r rows)
    (polyAllF polyCross polyAfterFrame polyFirstFrame) hw hw
  unfold check
  refine combine Bool.and (polyNatEq (hx.comp polyFirstFrame) (polyConst (encodeNat 3)))
    (combine Bool.and (polyNatLt (polyConst []) d) (combine Bool.and (polyAll2 polyLocal d rows hw)
    (combine Bool.and (polyAdjacent ?_ hw) hcross)))
  exact polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem polyVerify : IsPolyTime verify := by
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list pair)) polyDecodable_nat)
  have cert := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair)))
  have readBits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    (polyCheck x w)) ?_
  rintro ⟨b, c⟩
  simp only [show bitEncode (b, c) = delimit (bitEncode b) ++ bitEncode c from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors and at most two tasks per job.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorJobShopTwoTasks_mem_NP :
    threeProcessorJobShopTwoTasksDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [threeProcessorJobShopTwoTasksDec, hx, verify]
  | some i =>
    simp only [threeProcessorJobShopTwoTasksDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, ht, hc⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using short hx ht hc,
        (verify_iff hx (bitDecode_bitEncode c)).2 hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).1 hv)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks
