/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.BigOperators

/-!
# Three-job multipurpose job shop

`multiPurposeJobShopThreeJobs_mem_NP` uses a list of job, position, machine and start
tuples. Successor checks ensure coverage. Comparing every pair makes it safe to select
one representative per operation, even when several rows name the same operation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs

open BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

section Helpers

private abbrev Word := List Bool
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Shop := MPMJobShopInstance
private abbrev DataSet := Shop × List Row

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

-- Track decoding separately from computation so noncanonical input words are allowed.
private def Readable (f : A → B) : Prop :=
  ∃ u : Word → Word, IsPolyTime u ∧ ∀ {x a}, bitDecode x = some a →
    bitDecode (u x) = some (f a)

private def Testable (P : A → Prop) : Prop :=
  ∃ v : Word → Bool, IsPolyTime v ∧ ∀ {x a}, bitDecode x = some a → (v x ↔ P a)

private theorem rootData (A : Type) [BitstringEncoding A] : Readable (@id A) :=
  ⟨id, polyDecode (f := id) polyEncode, fun h => h⟩

private theorem num (n : ℕ) : Readable (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ => bitDecode_bitEncode n⟩

private theorem Readable.left {f : A → B × D} (p : Readable f) :
    Readable (fun a => (f a).1) := by
  rcases p with ⟨u, hu, e⟩
  exact ⟨_, hu.comp polyFirstFrame, fun h => (decode_pair_fields (e h)).1⟩

private theorem Readable.right {f : A → B × D} (p : Readable f) :
    Readable (fun a => (f a).2) := by
  rcases p with ⟨u, hu, e⟩
  exact ⟨_, hu.comp polyAfterFrame, fun h => (decode_pair_fields (e h)).2⟩

private theorem Readable.weaken {f : A → B} (p : Readable f) (D : Type) [BitstringEncoding D] :
    Readable (fun a : A × D => f a.1) := by
  rcases p with ⟨u, hu, e⟩
  exact ⟨_, polyFirstFrame.comp hu, fun h => e (decode_pair_fields h).1⟩

private theorem unpack {x : Word} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

variable {f g : A → ℕ} {l : A → List B} {P Q : A → Prop}

private theorem Readable.plus (p : Readable f) (q : Readable g) :
    Readable (fun a => f a + g a) := by
  obtain ⟨u, hu, e⟩ := p
  obtain ⟨v, hv, d⟩ := q
  refine ⟨_, polyEncodeAdd hu hv, ?_⟩
  intro x a h
  rw [unpack (e h), unpack (d h)]
  exact bitDecode_bitEncode _

private theorem Readable.eq (p : Readable f) (q : Readable g) :
    Testable (fun a => f a = g a) := by
  obtain ⟨u, hu, e⟩ := p
  obtain ⟨v, hv, d⟩ := q
  refine ⟨_, polyNatEq hu hv, ?_⟩
  intro x a h
  simp [unpack (e h), unpack (d h)]

private theorem Readable.lt (p : Readable f) (q : Readable g) :
    Testable (fun a => f a < g a) := by
  obtain ⟨u, hu, e⟩ := p
  obtain ⟨v, hv, d⟩ := q
  refine ⟨_, polyNatLt hu hv, ?_⟩
  intro x a h
  simp [unpack (e h), unpack (d h)]

private theorem Readable.count (p : Readable l) (n : ℕ) :
    Testable (fun a => (l a).length = n) := by
  obtain ⟨u, hu, e⟩ := p
  refine ⟨_, polyFrameCountEq (polyConst (encodeNat n)) hu, ?_⟩
  intro x a h
  simp [frameCountEq_decode (e h)]

private theorem Readable.inside (p : Readable f) (q : Readable l) :
    Testable (fun a => f a < (l a).length) := by
  obtain ⟨u, hu, e⟩ := p
  obtain ⟨v, hv, d⟩ := q
  refine ⟨_, polyFrameLt hu hv, ?_⟩
  intro x a h
  simp [frameLt_decode (d h), unpack (e h)]

private theorem Readable.index (p : Readable l) (q : Readable f) (b : B) :
    Readable (fun a => (l a).getD (f a) b) := by
  obtain ⟨u, hu, e⟩ := p
  obtain ⟨v, hv, d⟩ := q
  refine ⟨_, polyIte (polyFrameLt hv hu) (polyFrameAt hv hu) (polyConst (bitEncode b)), ?_⟩
  intro x a h
  simp only [frameLt_decode (e h), decide_eq_true_eq, ← unpack (d h)]
  split
  next ht => rw [List.getD_eq_getElem _ _ ht]; exact frameAt_decode (e h) ht
  next ht => simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt ht)]

private theorem Testable.both (p : Testable P) (q : Testable Q) :
    Testable (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, e⟩ := p
  obtain ⟨v, hv, d⟩ := q
  refine ⟨_, IsPolyTime.combine Bool.and hu hv, ?_⟩
  intro x a h
  simp only [Bool.and_eq_true, e h, d h]

private theorem Testable.neg (p : Testable P) : Testable (fun a => ¬ P a) := by
  obtain ⟨u, hu, e⟩ := p
  refine ⟨_, polyNotB hu, ?_⟩
  intro x a h
  simp [← e h]

private theorem Testable.imp (p : Testable P) (q : Testable Q) :
    Testable (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (p.both q.neg).neg

private theorem Testable.either (p : Testable P) (q : Testable Q) :
    Testable (fun a => P a ∨ Q a) := by
  simpa only [imp_iff_not_or, not_not] using p.neg.imp q

private theorem Readable.le (p : Readable f) (q : Readable g) :
    Testable (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (q.lt p).neg

private theorem pairDecode {x y : Word} {a : A} {b : B}
    (ha : bitDecode x = some a) (hb : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (s, t) => match bitDecode (α := A) s, bitDecode (α := B) t with
      | some m, some n => some (m, n)
      | _, _ => none) = _
  simp [ha, hb]

private theorem Readable.every (p : Readable l) {R : A → B → Prop}
    (q : Testable (fun z : A × B => R z.1 z.2)) :
    Testable (fun a => ∀ b ∈ l a, R a b) := by
  classical
  obtain ⟨u, hu, e⟩ := p
  obtain ⟨v, hv, d⟩ := q
  let k := fun x y => v (delimit x ++ y)
  have hk : IsPolyTime (fun x => k (firstFrame x) (afterFrame x)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hv
  refine ⟨_, polyAllF (P := k) hk (polyDecode (f := id) polyEncode) hu, ?_⟩
  intro x a h
  rw [allF_decode (P := k) (Q := fun b => decide (R a b)) (e h) (by
    intro y b hy
    exact Bool.eq_iff_iff.mpr ((d (pairDecode h hy)).trans (iff_of_eq decide_eq_true_eq).symm))]
  simp

private theorem Readable.existsIn (p : Readable l) {R : A → B → Prop}
    (q : Testable (fun z : A × B => R z.1 z.2)) :
    Testable (fun a => ∃ b ∈ l a, R a b) := by
  simpa only [not_forall, not_not, exists_prop] using
    (p.every (R := fun a b => ¬ R a b) q.neg).neg

private def Present (w : List Row) (j k : ℕ) :=
  ∃ r ∈ w, r.1 = j ∧ r.2.1 = k

private def stepData (i : Shop) (r : Row) :=
  (i.2.1.getD r.1 []).getD r.2.1 (0, [])

private def ends (i : Shop) (r : Row) := r.2.2.2 + (stepData i r).1

private def Compatible (i : Shop) (r s : Row) : Prop :=
  (r.1 = s.1 → s.2.1 = r.2.1 + 1 → ends i r ≤ s.2.2.2) ∧
  (¬ (r.1 = s.1 ∧ r.2.1 = s.2.1) → r.2.2.1 = s.2.2.1 →
    0 < (stepData i r).1 → 0 < (stepData i s).1 →
    ends i r ≤ s.2.2.2 ∨ ends i s ≤ r.2.2.2)

private def Valid (i : Shop) (w : List Row) : Prop :=
  WellFormed i ∧ Present w 0 0 ∧ Present w 1 0 ∧ Present w 2 0 ∧
    ∀ r ∈ w, r.2.2.1 ∈ (stepData i r).2 ∧ ends i r ≤ i.2.2 ∧
      (r.2.1 + 1 < (i.2.1.getD r.1 []).length → Present w r.1 (r.2.1 + 1)) ∧
      ∀ s ∈ w, Compatible i r s

private theorem testPresent {w : A → List Row} (hw : Readable w)
    (hf : Readable f) (hg : Readable g) : Testable (fun a => Present (w a) (f a) (g a)) := by
  unfold Present
  apply hw.existsIn
  have r := (rootData (A × Row)).right
  exact (r.left.eq (hf.weaken Row)).both (r.right.left.eq (hg.weaken Row))

private theorem testForm {i : A → Shop} (p : Readable i) :
    Testable (fun a => WellFormed (i a)) := by
  let Op := ℕ × List ℕ
  let Job := List Op
  have js := p.right.left
  have j := (rootData (A × Job)).right
  have o := (rootData ((A × Job) × Op)).right
  have m := (rootData (((A × Job) × Op) × ℕ)).right
  unfold WellFormed MPMWellFormed
  refine Testable.both ((p.left.eq (num 2)).both ?_) (js.count 3)
  refine Testable.both (js.every ?_) (Testable.both (js.every ?_) (js.every ?_))
  · simpa only [List.length_eq_zero_iff, id_eq, ne_eq] using (j.count 0).neg
  · apply j.every
    simpa only [List.length_eq_zero_iff, id_eq, ne_eq] using (o.right.count 0).neg
  · apply j.every
    apply o.right.every
    exact ((num 1).le m).both (m.le (((p.left.weaken Job).weaken Op).weaken ℕ))

private theorem testPair {i : A → Shop} {r s : A → Row} (p : Readable i)
    (a : Readable r) (b : Readable s) : Testable (fun x => Compatible (i x) (r x) (s x)) := by
  have dur {t : A → Row} (h : Readable t) : Readable (fun x => (stepData (i x) (t x)).1) :=
    ((p.right.left.index h.left []).index h.right.left (0, [])).left
  have u := a.right.right.right
  have v := b.right.right.right
  have x := (u.plus (dur a)).le v
  have y := (v.plus (dur b)).le u
  have j := a.left.eq b.left
  have k := a.right.left.eq b.right.left
  have succ := b.right.left.eq (a.right.left.plus (num 1))
  have same := a.right.right.left.eq b.right.right.left
  exact (j.imp (succ.imp x)).both ((j.both k).neg.imp (same.imp
    (((num 0).lt (dur a)).imp (((num 0).lt (dur b)).imp (x.either y)))))

private theorem testValid : Testable (fun z : DataSet => Valid z.1 z.2) := by
  have i := (rootData DataSet).left
  have w := (rootData DataSet).right
  have first (n : ℕ) := testPresent w (num n) (num 0)
  unfold Valid
  refine (testForm i).both ((first 0).both ((first 1).both ((first 2).both (w.every ?_))))
  have r := (rootData (DataSet × Row)).right
  have jobs := (i.weaken Row).right.left.index r.left []
  have o := jobs.index r.right.left (0, [])
  have k := r.right.left.plus (num 1)
  have nextRow := (k.inside jobs).imp (testPresent (w.weaken Row) r.left k)
  have bound := (r.right.right.right.plus o.left).le (i.weaken Row).right.right
  refine Testable.both ?_ (bound.both (nextRow.both ((w.weaken Row).every ?_)))
  · have aux {A : Type} [BitstringEncoding A] {xs : A → List ℕ} {n : A → ℕ}
        (px : Readable xs) (pn : Readable n) :
        Testable (fun a => n a ∈ xs a) := by
      have t : Testable (fun a => ∃ m ∈ xs a, m = n a) :=
        px.existsIn ((rootData (A × ℕ)).right.eq (pn.weaken ℕ))
      simpa using t
    exact aux o.right r.right.right.left
  · exact testPair ((i.weaken Row).weaken Row) (r.weaken Row)
      (rootData ((DataSet × Row) × Row)).right

variable {i : MPMJobShopInstance} {w : List (ℕ × ℕ × ℕ × ℕ)}

private def entry (t : Operation i) (m s : ℕ) : Row := (t.1.val, t.2.val, m, s)

private theorem job_eq (j : Fin i.2.1.length) :
    i.2.1.getD j.val [] = i.2.1.get j := List.getD_eq_getElem _ _ j.isLt

private theorem entry_data (t : Operation i) (m s : ℕ) :
    stepData i (entry t m s) = (opLength i t, eligible i t) := by
  unfold stepData entry
  dsimp only
  rw [job_eq, List.getD_eq_getElem _ _ t.2.isLt]
  rfl

private theorem sameIndex (t u : Operation i) :
    (t.1.val = u.1.val ∧ t.2.val = u.2.val) ↔ t = u := by
  obtain ⟨j, k⟩ := t
  obtain ⟨l, b⟩ := u
  constructor
  · rintro ⟨h, e⟩
    obtain rfl : j = l := Fin.ext h
    obtain rfl : k = b := Fin.ext e
    rfl
  · rintro h
    cases h
    exact ⟨rfl, rfl⟩

private theorem covers (h : Valid i w) (t : Operation i) :
    ∃ m s, entry t m s ∈ w := by
  obtain ⟨hf, h₀, h₁, h₂, rows⟩ := h
  obtain ⟨j, k⟩ := t
  have all (n : ℕ) (hn : n < (i.2.1.get j).length) : Present w j n := by
    induction n with
    | zero =>
      have hj : j.val < 3 := j.isLt.trans_le hf.2.le
      rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with e | e | e
      · rw [e]; exact h₀
      · rw [e]; exact h₁
      · rw [e]; exact h₂
    | succ n ih =>
      obtain ⟨r, hr, hj, hk⟩ := ih (by omega)
      have next := (rows r hr).2.2.1
      rw [hj, hk, job_eq] at next
      exact next hn
  obtain ⟨⟨a, b, m, s⟩, hr, hj, hk⟩ := all k k.isLt
  change a = j.val at hj
  change b = k.val at hk
  subst a b
  exact ⟨m, s, hr⟩

private theorem realize (h : Valid i w) : MultiPurposeJobShopThreeJobsFeasible i := by
  choose a σ ha using covers h
  have localCheck (t : Operation i) :
      a t ∈ eligible i t ∧ σ t + opLength i t ≤ i.2.2 := by
    have e := h.2.2.2.2 _ (ha t)
    simp only [ends, entry_data] at e
    exact ⟨e.1, e.2.1⟩
  have pair (t u : Operation i) := (h.2.2.2.2 _ (ha t)).2.2.2 _ (ha u)
  refine ⟨a, σ, ⟨fun t => (localCheck t).1, ?_, ?_⟩, fun j k _ => (localCheck ⟨j, k⟩).2⟩
  · intro t u hne
    have e := (pair t u).2 (mt (sameIndex t u).mp hne)
    simp only [ends, entry_data] at e
    exact e
  · intro j k l hkl
    have e := (pair ⟨j, k⟩ ⟨j, l⟩).1 rfl hkl
    rw [ends, entry_data] at e
    exact e

private noncomputable def plan (a σ : Operation i → ℕ) :=
  (Finset.univ : Finset (Operation i)).toList.map fun t => entry t (a t) (σ t)

private theorem makePlan (hf : WellFormed i) {a σ : Operation i → ℕ}
    (hs : IsMPMJobShopSchedule i a σ) (hb : ∀ t, σ t + opLength i t ≤ i.2.2) :
    Valid i (plan a σ) := by
  have has (t : Operation i) : Present (plan a σ) t.1 t.2 :=
    ⟨entry t (a t) (σ t), List.mem_map.mpr ⟨t, by simp, rfl⟩, rfl, rfl⟩
  have init (j : ℕ) (hj : j < 3) : Present (plan a σ) j 0 := by
    let b : Fin i.2.1.length := ⟨j, hj.trans_le hf.2.ge⟩
    have ne := hf.1.2.1 _ (i.2.1.get_mem b)
    exact has ⟨b, ⟨0, List.length_pos_iff.mpr ne⟩⟩
  refine ⟨hf, init 0 (by decide), init 1 (by decide), init 2 (by decide), ?_⟩
  intro r hr
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [entry_data]
    exact hs.1 t
  · rw [ends, entry_data]
    exact hb t
  · change t.2.val + 1 < (i.2.1.getD t.1.val []).length → _
    rw [job_eq]
    exact fun h => has ⟨t.1, ⟨t.2.val + 1, h⟩⟩
  · intro s hw
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    simp only [Compatible, ends, entry_data]
    constructor
    · rcases t with ⟨j, k⟩
      rcases u with ⟨l, b⟩
      intro hj hk
      obtain rfl : j = l := Fin.ext hj
      exact hs.2.2 j k b hk
    · intro h
      exact hs.2.1 t u (mt (sameIndex t u).mpr h)

private theorem finishBound {a σ : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a σ)
    (last : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ i.2.2) (t : Operation i) :
    σ t + opLength i t ≤ i.2.2 := by
  obtain ⟨j, k⟩ := t
  generalize hd : (i.2.1.get j).length - k.val = d
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    by_cases h : k.val + 1 = (i.2.1.get j).length
    · exact last j k h
    let u : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
    exact (hs.2.2 j k u rfl).trans ((Nat.le_add_right _ _).trans (ih u (by dsimp only [u]; omega)))

private theorem rowCost (w : List Row) (b : ℕ)
    (h : ∀ r ∈ w, (bitEncode r).length ≤ b) :
    (bitEncode w).length ≤ w.length * (2 * b + 1) := by
  induction w with
  | nil => simp only [List.length_nil, Nat.zero_mul]; exact le_rfl
  | cons r w ih =>
    have head := h r List.mem_cons_self
    have tail := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    change (delimit (bitEncode r) ++ bitEncode w).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem inputBounds {x : Word} (hx : bitDecode x = some i) :
    i.2.2.size ≤ x.length + 1 ∧ ∀ j : Fin i.2.1.length, (i.2.1.get j).length ≤ x.length := by
  obtain ⟨p, q, rfl, _, hq⟩ := decoded_pair_parts hx
  obtain ⟨y, z, rfl, hy, hz⟩ := decoded_pair_parts hq
  simp only [List.length_append, length_delimit]
  constructor
  · rw [← unpack hz, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le z
    omega
  · intro j
    have total := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hy
    have one := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (i.2.1.get_mem j))
    exact (one.trans total).trans (by omega)

private theorem cost {x : Word} (hx : bitDecode x = some i) (hf : WellFormed i)
    {a σ : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a σ)
    (hb : ∀ t, σ t + opLength i t ≤ i.2.2) :
    (bitEncode (plan a σ)).length ≤ 90 * (x.length + 1) ^ 2 := by
  obtain ⟨deadline, jobs⟩ := inputBounds hx
  have count : (plan a σ).length ≤ 3 * x.length := by
    simp only [plan, List.length_map, Finset.length_toList, Finset.card_univ, Operation,
      Fintype.card_sigma]
    simp only [Fintype.card_fin]
    simpa [hf.2] using Finset.sum_le_card_nsmul Finset.univ
      (fun j => (i.2.1.get j).length) x.length (fun j _ => jobs j)
  have small (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have rows (r : Row) (hr : r ∈ plan a σ) : (bitEncode r).length ≤ 7 * x.length + 12 := by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    have j := (small t.1.val).trans (t.1.isLt.le.trans (decoded_middle_list_length_le hx))
    have k := (small t.2.val).trans (t.2.isLt.le.trans (jobs t.1))
    have m := (small (a t)).trans ((hf.1.2.2.2 _ (i.2.1.get_mem t.1)
      _ ((i.2.1.get t.1).get_mem t.2) _ (hs.1 t)).2.trans hf.1.1.le)
    have s := (Nat.size_le_size ((Nat.le_add_right _ _).trans (hb t))).trans deadline
    change (delimit (bitEncode t.1.val) ++ (delimit (bitEncode t.2.val) ++
      (delimit (bitEncode (a t)) ++ bitEncode (σ t)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  refine (rowCost _ _ rows).trans ?_
  calc
    _ ≤ (3 * (x.length + 1)) * (30 * (x.length + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [Nat.mul_mul_mul_comm, sq]

private theorem verifier :
    ∃ v : Word × Word → Bool, IsPolyTime v ∧ ∀ x w,
      v (x, w) ↔ ∃ i rs, bitDecode x = some i ∧ bitDecode w = some rs ∧ Valid i rs := by
  obtain ⟨check, hc, spec⟩ := testValid
  have nat := polyDecodable_nat
  have shop : PolyDecodable Shop := polyDecodable_prod nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod nat (polyDecodable_list nat)))) nat)
  have cert : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nat nat)))
  let v := fun z : Word × Word => (bitDecode (α := Shop) z.1).isSome &&
    (bitDecode (α := List Row) z.2).isSome && check (delimit z.1 ++ z.2)
  refine ⟨v, ?_, ?_⟩
  · have raw : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp raw
    have w := polyAfterFrame.comp raw
    apply polyFromRaw (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (shop _ x) (cert _ w)) ((polyPack x w).comp hc))
    rintro ⟨a, b⟩
    rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, v]
  · intro x w
    cases hi : bitDecode (α := Shop) x with
    | none => simp [v, hi]
    | some i =>
      cases hw : bitDecode (α := List Row) w with
      | none => simp [v, hw]
      | some rs => simp [v, hi, hw, spec (pairDecode hi hw)]

end Helpers

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|n=3|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeJobShopThreeJobs_mem_NP :
    multiPurposeJobShopThreeJobsDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 90 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  constructor
  · intro yes
    unfold multiPurposeJobShopThreeJobsDec at yes
    split at yes
    next i hi =>
      obtain ⟨hf, a, σ, hs, hl⟩ := of_decide_eq_true yes
      have hb := finishBound hs hl
      exact ⟨bitEncode (plan a σ), by simpa using cost hi hf hs hb,
        (spec _ _).mpr ⟨i, _, hi, bitDecode_bitEncode _, makePlan hf hs hb⟩⟩
    next => contradiction
  · rintro ⟨w, _, ok⟩
    obtain ⟨i, rs, hi, _, h⟩ := (spec x w).mp ok
    simp [multiPurposeJobShopThreeJobsDec, hi, h.1, realize h]

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
