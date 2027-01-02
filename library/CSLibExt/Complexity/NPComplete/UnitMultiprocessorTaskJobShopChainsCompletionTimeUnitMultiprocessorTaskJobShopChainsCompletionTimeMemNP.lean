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
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTimeTwoProcessorUnitJobShopChainsCompletionTimeMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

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

open Cslib.Complexity.PolynomialEncoding.Decoded

variable {A : Type}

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
private theorem ckValid : Tests (fun s : Inst × Cert => valid s.1 s.2) := by
  unfold valid
  repeat' first
    | apply Tests.both
    | apply Reads.all
    | apply Reads.ex
    | apply Tests.neg
    | apply Tests.imp
    | apply Reads.ltLen
    | apply Reads.lenEq
    | apply Reads.lt
    | apply Reads.eq
    | apply source
    | apply Reads.left
    | apply Reads.right
    | apply Reads.getD
    | apply Reads.total
    | apply Reads.add
    | apply fixed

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

end Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open TwoProcessorUnitJobShopChainsCompletionTime (inputBounds short)

/-- **MULTIPROCESSOR-TASK JOB SHOP `JMPT2|chains;p_ij=1|ΣC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiprocessorTaskJobShopChainsCompletionTime_mem_NP :
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine DecodedInputTests.mem_NP_of_checks (check := valid)
    (good := fun i => WellFormed i ∧ UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i)
    ?input ?witness (Polynomial.C 20 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    ckValid (fun _ _ => sound) ?_
  case input | witness =>
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · cases hx : bitDecode (α := Inst) x <;>
      simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, hx]
  · rintro x i hx ⟨hw, hf⟩
    obtain ⟨hn, hl, hk⟩ := inputBounds hx
    obtain ⟨C, σ, hc, hs, hv⟩ := complete hn hl hw hf
    exact ⟨_, hv, by simpa using! (short hn hl hk σ C hs hc).2⟩

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime
