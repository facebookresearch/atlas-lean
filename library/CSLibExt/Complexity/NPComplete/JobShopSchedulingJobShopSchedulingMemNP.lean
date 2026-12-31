/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Data.List.Basic
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.JobShopSchedulingDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Forall2

/-!
# JOB-SHOP SCHEDULING belongs to NP

`jobShopScheduling_mem_NP` uses a certificate of start and finish times, with the
processor repeated in each certificate entry so that conflicts can be checked across jobs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.JobShopScheduling

open BitstringEncoding Cslib.Complexity.PolynomialEncoding

section Helpers

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Certificate := List (List Entry)

private abbrev TaskCheck (m d : ℕ) (t : ℕ × ℕ) (e : Entry) : Prop :=
  t.2 = e.1 ∧ 0 < e.1 ∧ e.1 ≤ m ∧ e.2.1 + t.1 = e.2.2 ∧ e.2.2 ≤ d

private abbrev Adjacent (a b : Entry) : Prop := a.1 ≠ b.1 ∧ a.2.2 ≤ b.2.1

private abbrev Separate (a b : Entry) : Prop :=
  a.1 ≠ b.1 ∨ (a.2.1 < b.2.1 ∧ a.2.2 ≤ b.2.1) ∨ (b.2.1 < a.2.1 ∧ b.2.2 ≤ a.2.1)

private theorem separate_symm {a b : Entry} : Separate a b → Separate b a := by
  rintro (h | h | h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private abbrev RowGood (m d : ℕ) (j : List (ℕ × ℕ)) (r : List Entry) : Prop :=
  j ≠ [] ∧ List.Forall₂ (TaskCheck m d) j r ∧ r.IsChain Adjacent

-- Check precedence within each job, but check processor conflicts across all tasks at once.
private abbrev Good (i : JobShopSchedulingInstance) (cs : Certificate) : Prop :=
  0 < i.1 ∧ 0 < i.2.2 ∧ List.Forall₂ (RowGood i.1 i.2.2) i.2.1 cs ∧
    cs.flatten.Pairwise Separate

private theorem decide_forall₂ {α β : Type} (R : α → β → Prop) [DecidableRel R]
    (as : List α) (bs : List β) :
    decide (List.Forall₂ R as bs) =
      (decide (as.length = bs.length) && (as.zip bs).all fun p => decide (R p.1 p.2)) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.forall₂_iff_zip, Bool.and_eq_true, List.all_eq_true,
    Prod.forall]

private theorem decide_adjacent (r : List Entry) :
    decide (r.IsChain Adjacent) = (r.zip r.tail).all fun p => decide (Adjacent p.1 p.2) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      rw [List.tail_cons] at ih
      rw [List.tail_cons, List.zip_cons_cons, List.all_cons, ← ih]
      simp [List.isChain_cons_cons]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.tail

private theorem polyGood : PolyRaw (fun z : JobShopSchedulingInstance × Certificate =>
    decide (Good z.1 z.2)) := by
  unfold Good
  simp only [Bool.decide_and]
  apply PolyRaw.and_comp (by fun_prop)
  apply PolyRaw.and_comp (by fun_prop)
  apply PolyRaw.and_comp
  · simp only [decide_forall₂, RowGood, TaskCheck, decide_adjacent, Adjacent, ne_eq,
      Bool.decide_and, decide_not]
    fun_prop
  · refine (PolyRaw.listPairwise (h := fun z : JobShopSchedulingInstance × Certificate =>
        z.2.flatten) (R := fun _ a b => decide (Separate a b)) (by fun_prop) ?_).congr ?_
    · simp only [Separate, ne_eq, Bool.decide_or, Bool.decide_and, decide_not]
      fun_prop
    · intro z
      simp

private theorem start_finish_le {i : JobShopSchedulingInstance} {s : Task i → ℕ}
    (hc : ∀ j (k k' : Fin (i.2.1.get j).length), k'.1 = k.1 + 1 →
      s ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ s ⟨j, k'⟩)
    (hd : ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
      s ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2) (t : Task i) :
    s t + taskLength i t ≤ i.2.2 := by
  obtain ⟨j, k⟩ := t
  generalize hh : (i.2.1.get j).length - k.val = n
  induction n generalizing k with
  | zero => have := k.isLt; omega
  | succ n ih =>
    by_cases h : k.val + 1 < (i.2.1.get j).length
    · let k' : Fin (i.2.1.get j).length := ⟨k.val + 1, h⟩
      have h' := ih k' (by
        change (i.2.1.get j).length - (k.val + 1) = n
        omega)
      exact (hc j k k' rfl).trans ((Nat.le_add_right _ _).trans h')
    · exact hd j k (by have := k.isLt; omega)

private def scheduleEntry {i : JobShopSchedulingInstance} (s : Task i → ℕ) (t : Task i) :
    Entry := (taskProcessor i t, s t, s t + taskLength i t)

private def scheduleRows {i : JobShopSchedulingInstance} (s : Task i → ℕ) : Certificate :=
  List.ofFn fun j : Fin i.2.1.length => List.ofFn fun k => scheduleEntry s ⟨j, k⟩

private theorem scheduleRows_length {i : JobShopSchedulingInstance} (s : Task i → ℕ) :
    (scheduleRows s).length = i.2.1.length := List.length_ofFn

private theorem scheduleRows_row {i : JobShopSchedulingInstance} (s : Task i → ℕ)
    (j : Fin i.2.1.length) :
    (scheduleRows s)[j.val]'(by rw [scheduleRows_length]; exact j.isLt) =
      List.ofFn fun k => scheduleEntry s ⟨j, k⟩ := by
  simp [scheduleRows]

private theorem good_iff {i : JobShopSchedulingInstance} :
    (∃ cs, Good i cs) ↔ WellFormed i ∧ JobShopSchedulingFeasible i := by
  classical
  constructor
  · rintro ⟨cs, hm, hd, hrows, hpair⟩
    obtain ⟨hwithin, hcross⟩ := List.pairwise_flatten.mp hpair
    let row (j : Fin i.2.1.length) : List Entry := cs[j.val]'(hrows.length_eq ▸ j.isLt)
    have hr (j : Fin i.2.1.length) : RowGood i.1 i.2.2 (i.2.1.get j) (row j) :=
      hrows.get j.isLt (hrows.length_eq ▸ j.isLt)
    let e (t : Task i) : Entry := (row t.1)[t.2.val]'((hr t.1).2.1.length_eq ▸ t.2.isLt)
    have ht (t : Task i) : TaskCheck i.1 i.2.2
        (i.2.1.get t.1 |>.get t.2) (e t) := (hr t.1).2.1.get t.2.isLt _
    have hsep (t u : Task i) (hne : t ≠ u) : Separate (e t) (e u) := by
      obtain ⟨j, k⟩ := t
      obtain ⟨l, n⟩ := u
      rcases lt_trichotomy j.val l.val with h | h | h
      · exact (List.pairwise_iff_getElem.mp hcross _ _ _ _ h) _ (List.getElem_mem _)
          _ (List.getElem_mem _)
      · have heq : j = l := Fin.ext h
        subst l
        have hw : (row j).Pairwise Separate := hwithin _ (List.getElem_mem _)
        rcases lt_trichotomy k.val n.val with h | h | h
        · exact List.pairwise_iff_getElem.mp hw _ _ _ _ h
        · have heq : k = n := Fin.ext h
          subst n
          exact (hne rfl).elim
        · exact separate_symm (List.pairwise_iff_getElem.mp hw _ _ _ _ h)
      · exact separate_symm ((List.pairwise_iff_getElem.mp hcross _ _ _ _ h)
          _ (List.getElem_mem _) _ (List.getElem_mem _))
    have hh (t : Task i) : taskProcessor i t = (e t).1 ∧
        (e t).2.1 + taskLength i t = (e t).2.2 ∧ (e t).2.2 ≤ i.2.2 :=
      ⟨(ht t).1, (ht t).2.2.2.1, (ht t).2.2.2.2⟩
    have ha (j : Fin i.2.1.length) (k n : Fin (i.2.1.get j).length) (h : n.val = k.val + 1) :
        Adjacent (e ⟨j, k⟩) (e ⟨j, n⟩) := by
      have hp : k.val + 1 < (row j).length := by
        rw [← (hr j).2.1.length_eq, ← h]
        exact n.isLt
      have he := List.isChain_iff_getElem.mp (hr j).2.2 k.val hp
      simpa only [e, h] using he
    refine ⟨⟨hm, ?_, ?_, ?_, hd⟩, fun t => (e t).2.1, ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      exact (hr ⟨k, hk⟩).1
    · intro j hj t hmem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hmem
      have h := ht ⟨⟨k, hk⟩, ⟨n, hn⟩⟩
      exact ⟨h.1 ▸ h.2.1, h.1 ▸ h.2.2.1⟩
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      rw [List.isChain_iff_getElem]
      intro n hn
      let j : Fin i.2.1.length := ⟨k, hk⟩
      have hn' : n + 1 < (i.2.1.get j).length := hn
      let a : Fin (i.2.1.get j).length := ⟨n, Nat.lt_of_succ_lt hn'⟩
      let b : Fin (i.2.1.get j).length := ⟨n + 1, hn'⟩
      have he := ha j a b rfl
      intro hp
      change taskProcessor i ⟨j, a⟩ = taskProcessor i ⟨j, b⟩ at hp
      exact he.1 ((hh ⟨j, a⟩).1.symm.trans (hp.trans (hh ⟨j, b⟩).1))
    · intro t u hp hs
      by_contra hne
      have h := hsep t u hne
      rw [Separate, ← (hh t).1, ← (hh u).1] at h
      rcases h with h | h | h <;> simp_all
    · intro t u hp hs
      have hne : u ≠ t := by intro h; subst u; exact (Nat.lt_irrefl _) hs
      have h := hsep u t hne
      rw [Separate, ← (hh u).1, ← (hh t).1] at h
      rw [(hh u).2.1]
      rcases h with h | h | h
      · exact (h hp.symm).elim
      · exact h.2
      · exact (Nat.not_lt_of_ge hs.le h.1).elim
    · intro j k n h
      rw [(hh ⟨j, k⟩).2.1]
      exact (ha j k n h).2
    · intro j k _
      rw [(hh ⟨j, k⟩).2.1]
      exact (hh ⟨j, k⟩).2.2
  · rintro ⟨⟨hm, hnonempty, hproc, hchain, hd⟩, s, hinj, hmach, hprec, hlast⟩
    have hsep (t u : Task i) (hne : t ≠ u) : Separate (scheduleEntry s t) (scheduleEntry s u) := by
      unfold Separate scheduleEntry
      by_cases hp : taskProcessor i t = taskProcessor i u
      · rcases lt_trichotomy (s t) (s u) with h | h | h
        · exact Or.inr (Or.inl ⟨h, hmach u t hp.symm h⟩)
        · exact (hne (hinj t u hp h)).elim
        · exact Or.inr (Or.inr ⟨h, hmach t u hp h⟩)
      · exact Or.inl hp
    refine ⟨scheduleRows s, hm, hd, List.forall₂_of_length_eq_of_get
      (scheduleRows_length s).symm ?_, List.pairwise_flatten.mpr ⟨?_, ?_⟩⟩
    · intro j hj hj'
      rw [List.get_eq_getElem, List.get_eq_getElem, scheduleRows_row s ⟨j, hj⟩]
      refine ⟨hnonempty _ (List.getElem_mem hj), List.forall₂_of_length_eq_of_get (by simp) ?_,
        List.isChain_iff_getElem.mpr ?_⟩
      · intro k hk hk'
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        have hp := hproc _ (List.getElem_mem hj) _ (List.getElem_mem hk)
        exact ⟨rfl, hp.1, hp.2, rfl, start_finish_le hprec hlast ⟨⟨j, hj⟩, ⟨k, hk⟩⟩⟩
      · intro k hk
        simp only [List.length_ofFn] at hk
        simp only [List.getElem_ofFn, Adjacent, scheduleEntry]
        exact ⟨List.isChain_iff_getElem.mp (hchain _ (List.getElem_mem hj)) k hk,
          hprec ⟨j, hj⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl⟩
    · intro r hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      rw [List.pairwise_iff_getElem]
      intro k n hk hn hkn
      simp only [List.length_ofFn] at hk hn
      simp only [List.getElem_ofFn]
      exact hsep _ _ (fun h => (Nat.ne_of_lt hkn) (congrArg (fun t : Task i => t.2.val) h))
    · rw [List.pairwise_iff_getElem]
      intro j l hj hl hjl
      have hj' : j < i.2.1.length := by simpa only [scheduleRows_length] using hj
      have hl' : l < i.2.1.length := by simpa only [scheduleRows_length] using hl
      rw [scheduleRows_row s ⟨j, hj'⟩, scheduleRows_row s ⟨l, hl'⟩]
      intro a ha b hb
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hb
      exact hsep _ _ (fun h => (Nat.ne_of_lt hjl) (congrArg (fun t : Task i => t.1.val) h))

open PolyRaw in
private theorem cert_bound {i : JobShopSchedulingInstance} {cs : Certificate} (hg : Good i cs) :
    (bitEncode cs).length ≤ (bitEncode i).length * (6 * (bitEncode i).length + 1) := by
  -- Charge each row to its matching job, so the number of jobs is not a second factor.
  have bound (jobs : List (List (ℕ × ℕ))) (rows : Certificate)
      (h : List.Forall₂ (RowGood i.1 i.2.2) jobs rows) :
      (bitEncode rows).length ≤ (bitEncode jobs).length * (6 * (bitEncode i).length + 1) := by
    induction h with
    | nil => simp [encode_nil]
    | @cons j r js rs hr _ ih =>
      have hlen := hr.2.1.length_eq.symm.trans_le (length_le_encode_list j)
      have hrow : (bitEncode r).length ≤ (bitEncode j).length * (6 * (bitEncode i).length + 1) := by
        rw [show 6 * (bitEncode i).length = 2 * (3 * (bitEncode i).length) by omega]
        refine (length_encode_list_le r _ ?_).trans (Nat.mul_le_mul_right _ hlen)
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        have ht := hr.2.1.get (hr.2.1.length_eq.symm ▸ hk) hk
        simp only [List.get_eq_getElem] at ht
        have hp := length_encode_nat_mono ht.2.2.1
        have hf := length_encode_nat_mono ht.2.2.2.2
        have hs := (length_encode_nat_mono ((Nat.le_add_right _ _).trans_eq ht.2.2.2.1)).trans hf
        simp only [length_encode_prod]
        omega
      rw [encode_cons, encode_cons, List.length_append, List.length_append, length_delimit,
        length_delimit, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
  exact (bound _ _ hg.2.2.1).trans
    (Nat.mul_le_mul_right _ ((length_encode_fst_le i.2).trans (length_encode_snd_le i)))

end Helpers

open Cslib.Complexity.PolynomialEncoding.FrameLoop in
/-- **JOB-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem jobShopScheduling_mem_NP :
    jobShopSchedulingDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ JobShopSchedulingFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod hc hc))) hc))
    (polyDecodable_prod hd (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod hd hd))) hd))
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc))))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd))))
    ?_ polyGood ?_ (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 1)) ?_
  · intro x
    cases hx : bitDecode (α := JobShopSchedulingInstance) x <;> simp [jobShopSchedulingDec, hx]
  · intro i cs h
    exact good_iff.mp ⟨cs, of_decide_eq_true h⟩
  · intro i hi
    obtain ⟨cs, hg⟩ := good_iff.mpr hi
    exact ⟨cs, decide_eq_true hg, by simpa using cert_bound hg⟩

end MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
