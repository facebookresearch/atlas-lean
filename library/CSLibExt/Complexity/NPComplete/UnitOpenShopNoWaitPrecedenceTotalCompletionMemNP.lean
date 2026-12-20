/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# No-wait unit open shop with precedence and total completion time belongs to NP

A certificate gives an index list, the starts and ends of the job windows, running totals of
completion times, and the matrix of operation times. Successor checks force the list to cover all
jobs and, when there is a job, all machines. Thus the verifier loops only over explicit lists,
not up to a binary input number. Strict increase along arcs rules out cycles.

`Reads` and `Tests` track polynomial-time computations on payloads that decode successfully.
They allow noncanonical inputs: the verifier separately checks that both arguments decode.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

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

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Tests (P : α → Prop) : Prop :=
  ∃ v : Bits → Bool, IsPolyTime v ∧ ∀ x a, bitDecode x = some a → (v x = true ↔ P a)

private theorem readsSelf : Reads (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem readsConst (k : ℕ) : Reads (fun _ : α => k) :=
  ⟨_, polyConst (bitEncode k), fun _ _ _ => bitDecode_bitEncode k⟩

private theorem Reads.left {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (e x a hx)).1⟩

private theorem Reads.right {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (e x a hx)).2⟩

private theorem Reads.lookup {f : α → List β} {g : α → ℕ} {d : β} (hf : Reads f)
    (hg : Reads g) (hd : bitDecode [] = some d) : Reads (fun a => (f a).getD (g a) d) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨u, hu, eu⟩ := hg
  refine ⟨_, polyFrameAt hu hr, fun x a hx => ?_⟩
  have he := er x a hx
  dsimp only
  rw [← show decodeNat (u x) = g a from Option.some.inj (eu x a hx)]
  by_cases h : decodeNat (u x) < (f a).length
  · rw [List.getD_eq_getElem _ _ h]
    exact frameAt_decode he h
  rw [List.getD_eq_default _ _ (not_lt.mp h)]
  change (undelimitBlocks (r x)).bind (List.mapM bitDecode) = some (f a) at he
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  rw [length_eq_of_mapM_eq_some bitDecode hm] at h
  simpa only [frameAt, hb, List.getD_eq_default _ _ (not_lt.mp h)] using hd

private theorem Tests.conj {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a ∧ Q a) := by
  obtain ⟨v, hv, ev⟩ := hp
  obtain ⟨w, hw, ew⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hv hw, fun x a hx => by
    rw [Bool.and_eq_true, ev x a hx, ew x a hx]⟩

private theorem Tests.neg {P : α → Prop} (hp : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨v, hv, ev⟩ := hp
  exact ⟨_, polyNotB hv, fun x a hx => by simp [← ev x a hx]⟩

private theorem Tests.imp {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (hp.conj hq.neg).neg

private theorem Reads.all {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Tests (fun q : α × β => P q.1 q.2)) : Tests (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨v, hv, ev⟩ := hp
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun c y => v (delimit c ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hr, fun x a hx => ?_⟩
  rw [allF_decode (er x a hx) (Q := fun b => decide (P a b)) ?_]
  · simp [List.all_eq_true]
  intro y b hy
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact ev _ (a, b) (by simp [bitDecode_prod_eq, undelimit_delimit, hx, hy])

private theorem Reads.some {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Tests (fun q : α × β => P q.1 q.2)) : Tests (fun a => ∃ b ∈ f a, P a b) := by
  simpa only [not_forall, not_not, exists_prop] using (hf.all (P := fun a b => ¬ P a b) hp.neg).neg

private theorem Reads.below {f : α → ℕ} {g : α → List β} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < (g a).length) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨u, hu, eu⟩ := hg
  exact ⟨_, polyFrameLt hr hu, fun x a hx => by
    rw [frameLt_decode (eu x a hx), Option.some.inj (er x a hx), decide_eq_true_eq]⟩

private theorem Reads.count {f : α → List β} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).length = g a) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨u, hu, eu⟩ := hg
  exact ⟨_, polyFrameCountEq hu hr, fun x a hx => by
    rw [frameCountEq_decode (er x a hx), Option.some.inj (eu x a hx), decide_eq_true_eq]⟩

variable {f g h : α → ℕ}

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Tests (fun a => f a < g a) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨u, hu, eu⟩ := hg
  exact ⟨_, polyNatLt hr hu, fun x a hx => by
    rw [decide_eq_true_eq, Option.some.inj (er x a hx), Option.some.inj (eu x a hx)]⟩

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Tests (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (hg.lt hf).neg

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Tests (fun a => f a = g a) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨u, hu, eu⟩ := hg
  exact ⟨_, polyNatEq hr hu, fun x a hx => by
    rw [decide_eq_true_eq, Option.some.inj (er x a hx), Option.some.inj (eu x a hx)]⟩

/-- Both summands are selected in a two-item SUBSET SUM instance. -/
private theorem Reads.add (hf : Reads f) (hg : Reads g) (hh : Reads h) :
    Tests (fun a => f a + g a = h a) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨u, hu, eu⟩ := hg
  obtain ⟨w, hw, ew⟩ := hh
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have ht := polyPack (hw.comp hn)
    (polyPack (hr.comp hn) ((hu.comp hn).comp StreamScan.polyDelimit))
  refine ⟨_, (StreamScan.polyPair ht (polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck, fun x a hx => ?_⟩
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Option.some.inj (er x a hx), Option.some.inj (eu x a hx), Option.some.inj (ew x a hx)]
  have he := Cslib.Complexity.Karp.SSVerify.ssCheck_encode [f a, g a] (h a) [true, true]
  simpa [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.Karp.SSVerify.pick] using he

end

/-- Decompose the check by its logical connectives and table lookups. Each bounded quantifier
pairs the current context with the new entry; the projections recover the variables in scope. -/
private theorem testsValid : Tests (fun q : Input × Cert => Valid q.1 q.2) := by
  unfold Valid time
  dsimp only
  repeat' first
    | apply Tests.conj
    | apply Reads.all
    | apply Reads.some
    | apply Tests.imp
    | apply Reads.below
    | apply Reads.count
    | apply Reads.add
    | apply Reads.lt
    | apply Reads.le
    | apply Reads.eq
    | exact readsSelf
    | apply Reads.left
    | apply Reads.right
    | apply Reads.lookup
    | exact readsConst _
    | rfl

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
private theorem dimensions {x : Bits} {m K : ℕ} {P : List (List ℕ)} {A : List (ℕ × ℕ)}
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

private theorem matrixSize (T : List (List ℕ)) (d : ℕ)
    (h : ∀ r ∈ T, (bitEncode r).length ≤ d) : (bitEncode T).length ≤ T.length * (2 * d + 1) := by
  induction T with
  | nil => simp only [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons r T ih =>
    have hr := h r List.mem_cons_self
    have ht := ih fun t hmem => h t (List.mem_cons_of_mem _ hmem)
    change (delimit (bitEncode r) ++ bitEncode T).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul T.length 1, one_mul]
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
  have hT := matrixSize (List.ofFn fun j => List.ofFn (t j)) d fun r hr => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact row (t j) (Nat.le_succ_of_le (hm j)) (ht j)
  rw [List.length_ofFn] at hT
  have hI := bounded_nat_list_encode_length_le (List.range (L + 1)) (L + 1)
    (by simp) fun _ h => List.mem_range.mp h
  have hS := row s (by omega) hs
  have hC := row c (by omega) hc
  have hB := row b (by omega) hb
  have hM := hT.trans (Nat.mul_le_mul_right _ (show n ≤ L + 1 by omega))
  change (delimit (bitEncode (List.range (L + 1))) ++ (delimit (bitEncode (List.ofFn s)) ++
    (delimit (bitEncode (List.ofFn c)) ++ (delimit (bitEncode (List.ofFn b)) ++
      bitEncode (List.ofFn fun j => List.ofFn (t j)))))).length ≤ _
  simp only [List.length_append, length_delimit]
  calc
    _ ≤ 4 * (2 * d + 1) + (L + 1) * (2 * d + 1) := by change _ ≤ d at hI; omega
    _ ≤ 40 * (L + 1) ^ 3 := by unfold d; ring_nf; omega

private theorem complete {x : Bits} {i : Input} (hx : bitDecode x = some i) (hw : WellFormed i)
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

/-! ### The bitstring verifier -/

private def verify (v : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    v (delimit q.1 ++ q.2)

private theorem polyVerify {v : Bits → Bool} (hv : IsPolyTime v) : IsPolyTime (verify v) := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hm := polyDecodable_list hl
  have hi : PolyDecodable Input := polyDecodable_prod hn (polyDecodable_prod hm
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn))
  have hc : PolyDecodable Cert := polyDecodable_prod hl (polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_prod hl hm)))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hv)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-- **NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopNoWaitPrecedenceTotalCompletion_mem_NP :
    unitOpenShopNoWaitPrecedenceTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, ev⟩ := testsValid
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 3, verify v, polyVerify hv, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [unitOpenShopNoWaitPrecedenceTotalCompletionDec, hx, verify]
  | some i =>
    have correct {w : Bits} {c : Cert} (hw : bitDecode w = some c) :
        verify v (x, w) = true ↔ Valid i c := by
      simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
      apply ev _ (i, c)
      rw [bitDecode_prod_eq, undelimit_delimit]
      simp only [Option.bind_some, hx, hw, Option.map_some]
    simp only [unitOpenShopNoWaitPrecedenceTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨c, hlen, hc⟩ := complete hx hi hf
      exact ⟨bitEncode c, by simpa using hlen, (correct (bitDecode_bitEncode c)).2 hc⟩
    · rintro ⟨w, -, hw⟩
      cases he : bitDecode (α := Cert) w with
      | none => simp [verify, he] at hw
      | some c => exact sound ((correct he).1 hw)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion
