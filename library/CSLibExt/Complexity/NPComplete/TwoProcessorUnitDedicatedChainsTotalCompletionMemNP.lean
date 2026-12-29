/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# Membership in NP for two processors, dedicated unit tasks, chains and total completion time

The certificate gives binary completion times in task order and a list of indices. The verifier
checks that this list contains the lengths it needs and is closed under predecessors, so nested
loops over it see every pair of distinct positions, even when two entries coincide. Strictly
increasing completion times certify acyclicity. The verifier sums those times and compares
with the given bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion

open TwoProcessorUnitDedicatedChainsMakespan (TwoProcessorUnitDedicatedChainsInstance WellFormed
  IsSchedule)
open Computability BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open DecodedInputTests (mem_NP_of_checks)

-- The auxiliary list comes first, then the completion times. Only the honest certificate
-- needs to be short; soundness permits repetitions or extra indices in the first list.
private abbrev Certificate := List ℕ × List ℕ

/-! ### Loops over decoded data -/

private def ClosedUnderPred (l : List ℕ) : Prop := ∀ n, n + 1 ∈ l → n ∈ l

private theorem closed_iff {l : List ℕ} :
    (∀ n ∈ l, n = 0 ∨ ∃ m ∈ l, m + 1 = n) ↔ ClosedUnderPred l := by
  constructor
  · intro h n hn
    obtain ⟨m, hm, he⟩ := (h _ hn).resolve_left (Nat.succ_ne_zero n)
    exact Nat.succ.inj he ▸ hm
  · rintro h (_ | n) hn
    · exact Or.inl rfl
    · exact Or.inr ⟨n, h n hn, rfl⟩

-- Check by position, not by value: equal entries at distinct positions must still be compared.
private def pairs (l : List ℕ) (n : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  n ∈ l ∧ ∀ i ∈ l, ∀ j ∈ l, i < n → j < n → i ≠ j → P i j

private theorem pairs_iff {l : List ℕ} (hl : ClosedUnderPred l) (n : ℕ) (P : ℕ → ℕ → Prop) :
    pairs l n P ↔ n ∈ l ∧ ∀ i j : Fin n, i ≠ j → P i.val j.val := by
  unfold pairs
  refine and_congr_right fun hn => ⟨?_, ?_⟩
  · have mem (i : Fin n) : i.val ∈ l :=
      Nat.decreasingInduction (motive := fun k _ => k ∈ l) (fun k _ => hl k) hn i.isLt.le
    exact fun H i j hij => H _ (mem i) _ (mem j) i.isLt j.isLt (fun e => hij (Fin.ext e))
  · exact fun H i _ j _ hi hj hij => H ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e))

/-! ### The scheduling checks -/

private def Separated (a : List (ℕ × ℕ)) : Prop :=
  ∀ i j : Fin a.length, i ≠ j → (a.get i).1 ≠ (a.get j).1 ∧ (a.get i).2 ≠ (a.get j).2

private def NoClash (rows : List (List ℕ)) (c : List ℕ) : Prop :=
  ∀ i j : Fin rows.length, i ≠ j → c.getD i.val 0 ≠ c.getD j.val 0 ∨
    ∀ k ∈ rows.get i, k ∉ rows.get j

private def Passing (i : TwoProcessorUnitDedicatedChainsInstance) (l c : List ℕ) : Prop :=
  ClosedUnderPred l ∧ (i.1.2.1.length ∈ l ∧ i.1.2.1.length = c.length) ∧
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧
  (∀ f ∈ i.1.2.1, f ≠ [] ∧ f.length ∈ l ∧ f.Nodup ∧ ∀ k ∈ f, k < 2) ∧
  (i.2.length ∈ l ∧ Separated i.2) ∧
  (∀ a ∈ i.2, a.1 < c.length ∧ a.2 < c.length ∧ c.getD a.1 0 < c.getD a.2 0) ∧
  (∀ n ∈ c, 0 < n) ∧ (i.1.2.1.length ∈ l ∧ NoClash i.1.2.1 c) ∧ c.sum ≤ i.1.2.2

private def check (i : TwoProcessorUnitDedicatedChainsInstance) (cert : Certificate) : Prop :=
  let rows := i.1.2.1
  let arcs := i.2
  let l := cert.1
  let c := cert.2
  (∀ n ∈ l, n = 0 ∨ ∃ m ∈ l, m + 1 = n) ∧
  (rows.length ∈ l ∧ rows.length = c.length) ∧ i.1.1 = 2 ∧ 0 < i.1.2.2 ∧
  (∀ f ∈ rows, 0 < f.length ∧ (pairs l f.length fun a b => f.getD a 0 ≠ f.getD b 0) ∧
    ∀ k ∈ f, k < 2) ∧
  (pairs l arcs.length fun a b => (arcs.getD a (0, 0)).1 ≠ (arcs.getD b (0, 0)).1 ∧
    (arcs.getD a (0, 0)).2 ≠ (arcs.getD b (0, 0)).2) ∧
  (∀ a ∈ arcs, a.1 < c.length ∧ a.2 < c.length ∧ c.getD a.1 0 < c.getD a.2 0) ∧
  (∀ n ∈ c, 0 < n) ∧
  (pairs l rows.length fun a b => c.getD a 0 ≠ c.getD b 0 ∨
    ∀ k ∈ rows.getD a [], k ∉ rows.getD b []) ∧ c.sum ≤ i.1.2.2

-- Executable form of the same predicate for the bit-string tests.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some c => @decide (check i c) (by
      dsimp only [check, pairs]
      repeat' first
        | refine @instDecidableAnd _ _ ?_ ?_
        | refine @List.decidableBAll _ _ (fun _ => ?_) _
        | infer_instance)
  | _, _ => false

private theorem check_iff (i : TwoProcessorUnitDedicatedChainsInstance) (c : Certificate) :
    check i c ↔ Passing i c.1 c.2 := by
  have nd (f : List ℕ) : (∀ a b : Fin f.length, a ≠ b → f.get a ≠ f.get b) ↔ f.Nodup := by
    rw [List.nodup_iff_injective_get]
    exact ⟨fun h _ _ e => by_contra fun ne => h _ _ ne e, fun h _ _ ne => h.ne ne⟩
  dsimp only [check, Passing]
  rw [closed_iff]
  refine and_congr_right fun hl => ?_
  simp only [pairs_iff hl, List.getD_eq_get, List.length_pos_iff, nd, Separated, NoClash,
    and_assoc]

/-! ### Equivalence with the scheduling problem -/

private theorem sound {i : TwoProcessorUnitDedicatedChainsInstance} {l c : List ℕ}
    (h : Passing i l c) :
    WellFormed i ∧ TwoProcessorUnitDedicatedChainsTotalCompletionFeasible i := by
  obtain ⟨⟨m, rows, k⟩, arcs⟩ := i
  obtain ⟨-, ⟨-, hn⟩, rfl, hk, hrow, ⟨-, sep⟩, he, hp, ⟨-, hc⟩, hsum⟩ := h
  let t := fun j : ℕ => c.getD j 0
  have inc {a b : ℕ} (hab : (a, b) ∈ arcs) : t a < t b := (he _ hab).2.2
  have acyclic {a b : ℕ} (hab : Relation.TransGen (fun i j => (i, j) ∈ arcs) a b) : t a < t b := by
    induction hab with
    | single h => exact inc h
    | tail _ h ih => exact lt_trans ih (inc h)
  have pos (j : Fin rows.length) : 0 < t j := by
    have hj : j.val < c.length := hn ▸ j.isLt
    unfold t
    rw [List.getD_eq_getElem _ _ hj]
    exact hp _ (List.getElem_mem hj)
  refine ⟨⟨⟨Nat.succ_pos 1, ?_, hk⟩, rfl, ?_, ?_, ?_, ?_, fun _ e => lt_irrefl _ (acyclic e)⟩,
    fun j => t j - 1, ⟨?_, ?_⟩, ?_⟩
  · exact fun f hf => ⟨(hrow f hf).1, (hrow f hf).2.2⟩
  · refine List.nodup_iff_injective_get.mpr fun {a b} e => ?_
    exact by_contra fun ne => (sep a b ne).1 (congrArg Prod.fst e)
  · intro a ha
    exact ⟨hn.symm ▸ (he a ha).1, hn.symm ▸ (he a ha).2.1⟩
  · intro a ha b hb e
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
    exact congrArg arcs.get (by_contra fun h => (sep i j h).1 e)
  · intro a ha b hb e
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
    exact congrArg arcs.get (by_contra fun h => (sep i j h).2 e)
  · rintro a b hab ⟨r, hr, hr'⟩
    have hne : t a ≠ t b := (hc a b hab).resolve_right (fun d => d r hr hr')
    have := pos a
    have := pos b
    dsimp only
    omega
  · intro a b hab
    have := inc hab
    have := pos a
    dsimp only
    omega
  · have eq : List.ofFn (fun j : Fin rows.length => t j - 1 + 1) = c := by
      apply List.ext_get (by simpa using hn)
      intro n h₁ h₂
      have h₃ : n < rows.length := by simpa using h₁
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rw [Nat.sub_add_cancel (pos ⟨n, h₃⟩)]
      exact List.getD_eq_getElem _ _ h₂
    rw [← List.sum_ofFn, eq]
    exact hsum

private theorem complete {i : TwoProcessorUnitDedicatedChainsInstance} {N : ℕ}
    (hr : i.1.2.1.length ≤ N) (ha : i.2.length ≤ N)
    (hf : ∀ f ∈ i.1.2.1, f.length ≤ N) (hw : WellFormed i)
    {s : Fin i.1.2.1.length → ℕ} (hs : IsSchedule i s) (hk : (∑ j, (s j + 1)) ≤ i.1.2.2) :
    Passing i (List.range (N + 1)) (List.ofFn fun j => s j + 1) := by
  obtain ⟨⟨-, hrow, hk'⟩, hm, hnd, hbounds, hsucc, hpred, -⟩ := hw
  let c := List.ofFn fun j => s j + 1
  have get (j : Fin i.1.2.1.length) : c.getD j.val 0 = s j + 1 := by
    rw [List.getD_eq_getElem _ _ (by simp [c])]
    simp [c]
  refine ⟨?_, ⟨List.mem_range.mpr (by omega), List.length_ofFn.symm⟩, hm, hk', ?_,
    ⟨List.mem_range.mpr (by omega), ?_⟩, ?_, ?_, ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · intro n hn
    rw [List.mem_range] at hn ⊢
    omega
  · intro f h
    obtain ⟨hne, hnodup, hlt⟩ := hrow f h
    exact ⟨hne, List.mem_range.mpr (Nat.lt_succ_of_le (hf _ h)), hnodup, hm ▸ hlt⟩
  · intro a b h
    have ne := (List.nodup_iff_injective_get.mp hnd).ne h
    exact ⟨fun e => ne (hsucc _ (List.get_mem _ a) _ (List.get_mem _ b) e),
      fun e => ne (hpred _ (List.get_mem _ a) _ (List.get_mem _ b) e)⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨h₁, h₂⟩ := hbounds _ h
    let j : Fin i.1.2.1.length := ⟨a, h₁⟩
    let j' : Fin i.1.2.1.length := ⟨b, h₂⟩
    refine ⟨by simpa using h₁, by simpa using h₂, ?_⟩
    change c.getD j.val 0 < c.getD j'.val 0
    rw [get, get]
    exact Nat.succ_lt_succ (hs.2 j j' h)
  · intro n hn
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hn
    exact Nat.succ_pos _
  · intro a b hab
    change c.getD a.val 0 ≠ c.getD b.val 0 ∨ _
    rw [get, get]
    by_cases h : s a + 1 = s b + 1
    · right
      intro r hr hr'
      have := hs.1 a b hab ⟨r, hr, hr'⟩
      omega
    · exact Or.inl h
  · simpa only [List.sum_ofFn] using hk

/-! ### Polynomial-time checks on decoded data -/

private theorem testPairs {α : Type} [enc : BitstringEncoding α] {l : α → List ℕ} {n : α → ℕ}
    {P : α → ℕ → ℕ → Prop} (hl : Readable l) (hn : Readable n)
    (hp : Test (fun z : (α × ℕ) × ℕ => P z.1.1 z.1.2 z.2)) :
    Test (fun x => pairs (l x) (n x) (P x)) := by
  unfold pairs
  apply Test.and (Test.mem hn hl)
  apply Test.all hl
  apply Test.all hl.lift
  exact (Test.lt Readable.input.fst.snd hn.lift.lift).imp
    ((Test.lt Readable.input.snd hn.lift.lift).imp
      ((Test.eq Readable.input.fst.snd Readable.input.snd).not.imp hp))

private theorem checkPoly : Test (fun z : TwoProcessorUnitDedicatedChainsInstance × Certificate =>
    check z.1 z.2) := by
  have h : Readable (fun z : TwoProcessorUnitDedicatedChainsInstance × Certificate => z) :=
    Readable.input
  have hr := h.fst.fst.snd.fst
  have hk := h.fst.fst.snd.snd
  have he := h.fst.snd
  have hl := h.snd.fst
  have hc := h.snd.snd
  dsimp only [check]
  apply Test.and
  · apply Test.all hl
    apply Test.or (Test.eq Readable.input.snd (.const 0))
    apply Test.ex hl.lift
    exact Test.eq (Readable.input.snd.add (.const 1)) Readable.input.fst.snd
  apply Test.and ((Test.mem hr.len hl).and (Test.eq hr.len hc.len))
  apply Test.and (Test.eq h.fst.fst.fst (.const 2))
  apply Test.and (Test.lt (.const 0) hk)
  apply Test.and
  · apply Test.all hr
    apply Test.and (Test.lt (.const 0) Readable.input.snd.len)
    apply Test.and
    · apply testPairs hl.lift Readable.input.snd.len
      exact (Test.eq (Readable.input.fst.fst.snd.get Readable.input.fst.snd 0)
        (Readable.input.fst.fst.snd.get Readable.input.snd 0)).not
    · apply Test.all Readable.input.snd
      exact Test.lt Readable.input.snd (.const 2)
  apply Test.and
  · apply testPairs hl he.len
    let Γ := TwoProcessorUnitDedicatedChainsInstance × Certificate
    have t : Readable (fun z : (Γ × ℕ) × ℕ => z) := Readable.input
    have a := he.lift.lift.get t.fst.snd (0, 0)
    have b := he.lift.lift.get t.snd (0, 0)
    exact (Test.eq a.fst b.fst).not.and (Test.eq a.snd b.snd).not
  apply Test.and
  · apply Test.all he
    apply Test.and (Test.lt Readable.input.snd.fst hc.len.lift)
    apply Test.and (Test.lt Readable.input.snd.snd hc.len.lift)
    exact Test.lt (hc.lift.get Readable.input.snd.fst 0) (hc.lift.get Readable.input.snd.snd 0)
  apply Test.and (Test.all hc (Test.lt (.const 0) Readable.input.snd))
  apply Test.and _ (Test.le hc.sum hk)
  apply testPairs hl hr.len
  apply Test.or (Test.eq (hc.lift.lift.get Readable.input.fst.snd 0)
    (hc.lift.lift.get Readable.input.snd 0)).not
  apply Test.all (hr.lift.lift.get Readable.input.fst.snd [])
  exact (Test.mem Readable.input.snd (hr.lift.lift.get Readable.input.snd []).lift).not

/-! ### Certificate size and NP membership -/

private theorem input_bounds {x : List Bool} {i : TwoProcessorUnitDedicatedChainsInstance}
    (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ i.2.length ≤ x.length ∧
      (∀ f ∈ i.1.2.1, f.length ≤ x.length) ∧ i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨⟨m, rows, k⟩, arcs⟩ := i
  obtain ⟨a, e, rfl, ha, he⟩ := decoded_pair_parts hx
  obtain ⟨d, b, rfl, -, hb⟩ := decoded_pair_parts ha
  obtain ⟨r, p, rfl, hr, hp⟩ := decoded_pair_parts hb
  have hrows := decoded_list_length_le hr
  have harcs := decoded_list_length_le he
  have hsum := sum_le_of_decode (fun f : List ℕ => f.length)
    (fun _ _ h => decoded_list_length_le h) hr
  have hk : k.size ≤ p.length + 1 := by
    have h : decodeNat p = k := Option.some.inj hp
    rw [← h, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, ?_, by omega⟩
  intro f hf
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hf)).trans
    (hsum.trans (by omega))

private theorem short {n : ℕ} {c : List ℕ} (hn : c.length ≤ n) (hs : c.sum.size ≤ n + 1) :
    (bitEncode (List.range (n + 1), c)).length ≤ 10 * (n + 1) ^ 2 := by
  have hi := bounded_nat_list_encode_length_le (List.range (n + 1)) (n + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have hc := list_nat_encode_length_le c (n + 1) (fun _ h =>
    (Nat.size_le_size (List.le_sum_of_mem h)).trans hs)
  rw [length_bitEncode_prod]
  nlinarith [Nat.mul_le_mul_right (2 * (n + 1) + 1) hn]

/-- **DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|ΣC_i` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitDedicatedChainsTotalCompletion_mem_NP :
    twoProcessorUnitDedicatedChainsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable TwoProcessorUnitDedicatedChainsInstance :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hl) hn))
      (polyDecodable_list (polyDecodable_prod hn hn))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧
    TwoProcessorUnitDedicatedChainsTotalCompletionFeasible i) (check := check)
    hi (polyDecodable_prod hl hl) (Polynomial.C 10 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun i c h => sound ((check_iff i c).mp h)) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) x <;>
      simp [twoProcessorUnitDedicatedChainsTotalCompletionDec, hx]
  · obtain ⟨hw, s, hs, hk⟩ := hg
    obtain ⟨hr, ha, hf, hsize⟩ := input_bounds hx
    let c := List.ofFn fun j => s j + 1
    refine ⟨(List.range (x.length + 1), c), (check_iff ..).mpr (complete hr ha hf hw hs hk), ?_⟩
    have hsum : c.sum ≤ i.1.2.2 := by simpa only [c, List.sum_ofFn] using hk
    simpa using short (c := c) (n := x.length) (by simpa [c] using hr)
      ((Nat.size_le_size hsum).trans hsize)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion
