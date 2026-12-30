/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Algebra.BigOperators.Fin

/-!
# No-wait unit open shop with precedence and total completion time belongs to NP

A certificate gives an index list, the starts and ends of the job windows, running totals of
completion times, and the matrix of operation times. Successor checks force the list to cover all
jobs and, when there is a job, all machines. Thus the verifier loops only over explicit lists,
not up to a binary input number. Strict increase along arcs rules out cycles.

`Reads` and `Checks` track polynomial-time computations on payloads that decode successfully.
They allow noncanonical inputs: the verifier separately checks that both arguments decode.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Input := UnitFlowShopPrecedenceMakespanInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ × List (List ℕ)

/-- Lookup is total. A short table implicitly supplies zeros for missing entries. -/
private def time (t : List (List ℕ)) (j k : ℕ) := (t.getD j []).getD k 0

/-- Index coverage, unit jobs, precedence, running totals, windows and non-overlap. -/
private def Valid (i : Input) (w : Cert) : Prop :=
  let I := w.1
  let s := fun j => w.2.1.getD j 0
  let c := fun j => w.2.2.1.getD j 0
  let b := fun j => w.2.2.2.1.getD j 0
  let t := time w.2.2.2.2
  0 < i.1 ∧ (∀ r ∈ i.2.1, r.length = i.1 ∧ ∀ p ∈ r, p = 1) ∧
    (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length ∧ c a.1 ≤ s a.2) ∧
    (∃ z ∈ I, z = 0) ∧
    ∀ j ∈ I, j < i.2.1.length →
      s j + i.1 = c j ∧
      (∃ l ∈ I, j + 1 = l ∧ b j + c j = b l ∧ b l ≤ i.2.2.2) ∧
      ∀ k ∈ I, k < i.1 →
        (∃ l ∈ I, k + 1 = l) ∧ s j ≤ t j k ∧ t j k < c j ∧
        (∀ l ∈ I, l < i.1 → t j k = t j l → k = l) ∧
        ∀ u ∈ I, u < i.2.1.length → t j k = t u k → j = u

/-! ### Reading and testing decoded data with frame loops -/

/-- Decompose the check by its logical connectives and table lookups. Each bounded quantifier
pairs the current context with the new entry; the projections recover the variables in scope. -/
private theorem testsValid : Checks (fun q : Input × Cert => Valid q.1 q.2) := by
  unfold Valid time
  dsimp only
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.any
    | apply Checks.imp
    | apply Decoded.Reads.ltLen
    | apply Checks.lengthEq
    | apply Checks.lt
    | apply Decoded.Reads.le
    | apply Checks.eq
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.getD
    | apply Decoded.Reads.add
    | exact Reads.const _

/-! ### Extracting a schedule -/

private theorem sound {i : Input} {w : Cert} (hw : Valid i w) :
    WellFormed i ∧ UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible i := by
  obtain ⟨m, P, A, K⟩ := i
  obtain ⟨I, S, C, B, T⟩ := w
  simp only [Valid] at hw
  obtain ⟨hm, hP, hA, ⟨_, hz, rfl⟩, H⟩ := hw
  let cost := fun j => C.getD j 0
  -- The initial running total need not be zero: a larger one only tightens the budget.
  have prefixBound (j : ℕ) (hj : j ≤ P.length) : j ∈ I ∧
      (∑ u ∈ Finset.range j, cost u) ≤ B.getD j 0 ∧ (∑ u ∈ Finset.range j, cost u) ≤ K := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      obtain ⟨hI, hB, -⟩ := ih (by omega)
      obtain ⟨_, hl, rfl, he, hk⟩ := (H j hI hj).2.1
      rw [Finset.sum_range_succ]
      have h := (Nat.add_le_add_right hB (cost j)).trans_eq he
      exact ⟨hl, h, h.trans hk⟩
  have hjI (j : Fin P.length) := (prefixBound j j.isLt.le).1
  have job (j : Fin P.length) := H j (hjI j) j.isLt
  have hkI (j : Fin P.length) (k : ℕ) (hk : k ≤ m) : k ∈ I := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      obtain ⟨_, he, rfl⟩ := ((job j).2.2 k (ih (by omega)) hk).1
      exact he
  have op (j : Fin P.length) (k : Fin m) := (job j).2.2 k (hkI j k k.isLt.le) k.isLt
  have arc (u v : Fin P.length) (h : Prec A u v) : S.getD u 0 < S.getD v 0 := by
    have e := (job u).1
    have f := (hA (u.val, v.val) h).2.2
    dsimp only at f
    omega
  have path (u v : Fin P.length) (h : Relation.TransGen (Prec A) u v) :
      S.getD u 0 < S.getD v 0 := by
    induction h with
    | single h => exact arc _ _ h
    | tail _ h ih => exact ih.trans (arc _ _ h)
  refine ⟨⟨hm, hP, fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩,
    fun j h => (lt_irrefl _ (path j j h))⟩, fun k j => time T j k, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k j u he
    exact Fin.ext ((op j k).2.2.2.2 u (hjI u) u.isLt he)
  · intro j k l he
    exact Fin.ext ((op j k).2.2.2.1 l (hkI j l l.isLt.le) l.isLt he)
  · intro u v h k l
    exact (Nat.succ_le_of_lt (op u k).2.2.1).trans
      (((hA (u.val, v.val) h).2.2).trans (op v l).2.1)
  · intro j
    refine ⟨S.getD j 0, fun k => ⟨(op j k).2.1, ?_⟩⟩
    rw [(job j).1]
    exact (op j k).2.2.1
  · have h := (prefixBound P.length le_rfl).2.2
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact (Finset.sum_le_sum fun j _ => Finset.sup_le fun k _ =>
      Nat.succ_le_of_lt (op j k).2.2.1).trans h

/-! ### Constructing a short certificate -/

/-- With no repeated time, every slot of a unit job's window is occupied. -/
private theorem fills {m s : ℕ} {t : Fin m → ℕ} (hi : Function.Injective t)
    (ht : ∀ k, s ≤ t k ∧ t k < s + m) (u : ℕ) (h₀ : s ≤ u) (h₁ : u < s + m) :
    ∃ k, t k = u := by
  let f : Fin m → Fin m := fun k => ⟨t k - s, by have := ht k; omega⟩
  have hinj : Function.Injective f := by
    intro k l h
    have e : t k - s = t l - s := congrArg Fin.val h
    exact hi (by have := ht k; have := ht l; omega)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj ⟨u - s, by omega⟩
  have e : t k - s = u - s := congrArg Fin.val hk
  exact ⟨k, by have := ht k; omega⟩

private theorem tab {α : Type} {n : ℕ} (f : Fin n → α) (d : α) {j : ℕ} (hj : j < n) :
    (List.ofFn f).getD j d = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

/-- The two list dimensions (the second only when used) and the bit size of the budget
are bounded by the input length, allowing one extra bit for a noncanonical final field. -/
private theorem dimensions {x : List Bool} {m K : ℕ} {P : List (List ℕ)} {A : List (ℕ × ℕ)}
    (hx : bitDecode x = some (m, P, A, K)) (hp : UnitJobs m P) :
    P.length ≤ x.length ∧ (Fin P.length → m ≤ x.length) ∧ K.size ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, u, rfl, hq, hu⟩ := decoded_pair_parts hr
  obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hu
  have hn := decoded_list_length_le hq
  have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hq
  have hk := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, Option.some.inj hb] at hk
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, fun j => ?_, by omega⟩
  have hj := List.getElem_mem (l := P) j.isLt
  have e : P[j.val].length ≤ (P.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hj)
  rw [(hp _ hj).1] at e
  omega

private theorem certSize {L m n K : ℕ} (hn : n ≤ L) (hm : Fin n → m ≤ L)
    (hk : K.size ≤ L + 1) (s c : Fin n → ℕ) (b : Fin (n + 1) → ℕ) (t : Fin n → Fin m → ℕ)
    (hs : ∀ j, s j ≤ K) (hc : ∀ j, c j ≤ K) (hb : ∀ j, b j ≤ K) (ht : ∀ j k, t j k ≤ K) :
    (bitEncode (List.range (L + 1), List.ofFn s, List.ofFn c, List.ofFn b,
      List.ofFn fun j => List.ofFn (t j))).length ≤ 40 * (L + 1) ^ 3 := by
  let d := (L + 1) * (2 * (L + 1) + 1)
  have row {p : ℕ} (f : Fin p → ℕ) (hp : p ≤ L + 1) (hf : ∀ j, f j ≤ K) :
      (bitEncode (List.ofFn f)).length ≤ d := by
    refine (list_nat_encode_length_le _ (L + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact (Nat.size_le_size (hf j)).trans hk
    · simpa using hp
  have hT := length_bitEncode_list_le (l := List.ofFn fun j => List.ofFn (t j)) (m := d)
    fun r hr => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact row (t j) (Nat.le_succ_of_le (hm j)) (ht j)
  rw [List.length_ofFn] at hT
  have hI := bounded_nat_list_encode_length_le (List.range (L + 1)) (L + 1)
    (by simp) fun _ h => List.mem_range.mp h
  have hS := row s (by omega) hs
  have hC := row c (by omega) hc
  have hB := row b (by omega) hb
  have hM := hT.trans (Nat.mul_le_mul_right _ (show n ≤ L + 1 by omega))
  simp only [length_bitEncode_prod]
  calc
    _ ≤ 4 * (2 * d + 1) + (L + 1) * (2 * d + 1) := by change _ ≤ d at hI; omega
    _ ≤ 40 * (L + 1) ^ 3 := by unfold d; ring_nf; omega

private theorem complete {x : List Bool} {i : Input} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 40 * (x.length + 1) ^ 3 ∧ Valid i w := by
  obtain ⟨m, P, A, K⟩ := i
  obtain ⟨hm, hP, hA, -⟩ := hw
  obtain ⟨hn, hmL, hk⟩ := dimensions hx hP
  obtain ⟨σ, ⟨hmach, hjob, hprec⟩, hwin, hsum⟩ := hf
  choose s hs using hwin
  let c (j : Fin P.length) := s j + m
  have first (j : Fin P.length) : ∃ k, σ k j = s j :=
    fills (hjob j) (hs j) (s j) le_rfl (by omega)
  have last (j : Fin P.length) : ∃ k, σ k j + 1 = c j := by
    obtain ⟨k, h⟩ := fills (hjob j) (hs j) (s j + m - 1) (by omega) (by omega)
    exact ⟨k, by unfold c; omega⟩
  have total : ∑ j, c j ≤ K := by
    refine le_trans (Finset.sum_le_sum ?_) hsum
    intro j _
    obtain ⟨k, he⟩ := last j
    rw [← he]
    exact Finset.le_sup (f := fun k => σ k j + 1) (Finset.mem_univ k)
  have hc (j : Fin P.length) : c j ≤ K :=
    (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans total
  let cost := fun j => (List.ofFn c).getD j 0
  let b (l : Fin (P.length + 1)) := ∑ j ∈ Finset.range l.val, cost j
  have hb (l : Fin (P.length + 1)) : b l ≤ K := by
    refine (Finset.sum_le_sum_of_subset (f := cost) (Finset.range_mono
      (show l.val ≤ P.length by omega))).trans ?_
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_le_sum fun j _ => (tab c 0 j.isLt).le).trans total
  refine ⟨(List.range (x.length + 1), List.ofFn s, List.ofFn c, List.ofFn b,
    List.ofFn fun j => List.ofFn fun k => σ k j),
    certSize hn hmL hk s c b (fun j k => σ k j) (fun j => (Nat.le_add_right _ _).trans (hc j))
      hc hb (fun j k => (hs j k).2.le.trans (hc j)), ?_⟩
  simp only [Valid, time, List.mem_range]
  refine ⟨hm, hP, ?_, ⟨0, by omega, rfl⟩, ?_⟩
  · intro a ha
    obtain ⟨hu, hv⟩ := hA _ ha
    refine ⟨hu, hv, ?_⟩
    rw [tab c 0 hu, tab s 0 hv]
    obtain ⟨k, he⟩ := last ⟨a.1, hu⟩
    obtain ⟨l, hf⟩ := first ⟨a.2, hv⟩
    rw [← he, ← hf]
    exact hprec ⟨a.1, hu⟩ ⟨a.2, hv⟩ ha k l
  intro j _ hj
  rw [tab s 0 hj, tab c 0 hj, tab _ [] hj]
  refine ⟨rfl, ⟨j + 1, by omega, rfl, ?_, ?_⟩, ?_⟩
  · rw [tab b 0 (by omega : j < P.length + 1), tab b 0 (by omega : j + 1 < P.length + 1)]
    simp only [b, Finset.sum_range_succ, cost, tab c 0 hj]
  · rw [tab b 0 (by omega : j + 1 < P.length + 1)]
    exact hb _
  intro k _ hkm
  have hml := hmL ⟨j, hj⟩
  rw [tab _ 0 hkm]
  refine ⟨⟨k + 1, by omega, rfl⟩, (hs _ _).1, (hs _ _).2, ?_, ?_⟩
  · intro l _ hl
    rw [tab _ 0 hl]
    exact fun he => congrArg Fin.val (hjob _ he)
  · intro u _ hu
    rw [tab _ [] hu, tab _ 0 hkm]
    exact fun he => congrArg Fin.val (hmach _ he)

/-- **NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopNoWaitPrecedenceTotalCompletion_mem_NP :
    unitOpenShopNoWaitPrecedenceTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hm := polyDecodable_list hl
  have hi : PolyDecodable Input := polyDecodable_prod hn (polyDecodable_prod hm
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn))
  have hc : PolyDecodable Cert := polyDecodable_prod hl (polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_prod hl hm)))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible i)
    (check := Valid) hi hc (Polynomial.C 40 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) testsValid (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Input) x <;>
      simp [unitOpenShopNoWaitPrecedenceTotalCompletionDec, hx]
  · obtain ⟨c, hlen, hc⟩ := complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion
