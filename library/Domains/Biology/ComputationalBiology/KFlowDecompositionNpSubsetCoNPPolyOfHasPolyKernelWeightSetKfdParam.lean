/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.FlowDecomposition
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Computability.Partrec
public import Domains.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow
public import CSLibExt.Computability.Complexity.PolyAdviceKernels
import CSLibExt.Bioinformatics.Motifs.AccessibleScore
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# A polynomial-kernel lower bound for U-k-Flow Decomposition

A single arc with restricted weights encodes a disjunction of SUBSET-SUM instances.
If a polynomial kernel exists, a counting argument gives a short list of rejecting kernel
outputs at each input length. A certificate encodes the list of allowed weights plus padding (not a feasible flow decomposition), which the verifier checks against the row and rejecting kernel advice.
 This gives polynomial advice for the complement
of every language in NP.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Corollary 15.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MetaMathlibExt.BitstringEncoding

private abbrev singleArcs (v : ℕ) : List ((ℕ × ℕ) × ℕ) := [((0, 1), v)]

private lemma singleArc_eq_zero {v : ℕ} (e : Fin (singleArcs v).length) : e = 0 := by
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e.isLt)

private lemma singleArc_tail {v : ℕ} (e : Fin (singleArcs v).length) :
    arcTail (singleArcs v) e = 0 := by
  rw [singleArc_eq_zero e]
  rfl

private lemma singleArc_head {v : ℕ} (e : Fin (singleArcs v).length) :
    arcHead (singleArcs v) e = 1 := by
  rw [singleArc_eq_zero e]
  rfl

private lemma singleArcWalk {v : ℕ} {p : List (Fin (singleArcs v).length)}
    (hp : IsArcWalk (arcTail (singleArcs v)) (arcHead (singleArcs v)) 0 1 p) :
    p = [0] := by
  cases p with
  | nil => exact (Nat.zero_ne_one (hp.1 rfl)).elim
  | cons a p =>
    cases p with
    | nil => rw [singleArc_eq_zero a]
    | cons b p =>
      have h := (List.isChain_cons.mp hp.2.2.1).1 b (by simp)
      rw [singleArc_head, singleArc_tail] at h
      exact (Nat.succ_ne_zero 0 h).elim

/-- A single-arc `weightSetKfdParam` instance is feasible if and only if its flow value
can be expressed as a sum of exactly `k` positive entries chosen from `U`, with repetition allowed. -/
theorem weightSetKfdParam_single_arc_iff (v : ℕ) (U : List ℕ) (k : ℕ) :
    weightSetKfdParam (bitEncode (((0, 1, [((0, 1), v)]) : NetworkCode), U)) k = true ↔
      ∃ w : Fin k → ℕ, (∀ i, 0 < w i ∧ w i ∈ U) ∧ v = ∑ i, w i := by
  simp only [weightSetKfdParam, bitDecode_bitEncode, decide_eq_true_eq]
  change (IsSTDag (arcTail (singleArcs v)) (arcHead (singleArcs v)) 0 1 ∧
    HasDecompositionWithWeightsIn (arcTail (singleArcs v)) (arcHead (singleArcs v)) 0 1
      (arcFlow (singleArcs v)) {u | u ∈ U} k) ↔ _
  constructor
  · rintro ⟨_, p, w, h, hU⟩
    obtain ⟨hp, hw, hv⟩ := isFlowDecomposition_iff.mp h
    have he (i : Fin k) : p i = [0] := singleArcWalk (hp i)
    refine ⟨w, fun i => ⟨hw i, hU i⟩, ?_⟩
    simpa [he, arcFlow, singleArcs] using hv 0
  · rintro ⟨w, hw, hv⟩
    have hD : IsSTDag (arcTail (singleArcs v)) (arcHead (singleArcs v)) 0 1 := by
      refine ⟨⟨id, fun e => ?_⟩, fun e => ?_, fun e => ?_, fun e h => ?_, fun e h => ?_⟩
      · simpa only [id, singleArc_tail, singleArc_head] using Nat.zero_lt_one
      · simpa only [singleArc_head] using Nat.succ_ne_zero 0
      · simpa only [singleArc_tail] using Nat.zero_ne_one
      · exact (h (singleArc_tail e)).elim
      · exact (h (singleArc_head e)).elim
    refine ⟨hD, fun _ => [0], w, isFlowDecomposition_iff.mpr
      ⟨fun _ => walk_singleton (singleArc_tail 0) (singleArc_head 0), fun i => (hw i).1, ?_⟩,
      fun i => (hw i).2⟩
    intro e
    rw [singleArc_eq_zero e]
    simpa [arcFlow, singleArcs] using hv

private def digitValue {d : ℕ} (B : ℕ) (f : Fin d → ℕ) : ℕ :=
  ∑ i, f i * B ^ (i : ℕ)

private lemma digitValue_eq_ofDigits (B : ℕ) {d : ℕ} (f : Fin d → ℕ) :
    digitValue B f = Nat.ofDigits B (List.ofFn f) := by
  induction d with
  | zero => simp [digitValue]
  | succ d ih =>
    rw [digitValue, Fin.sum_univ_succ, List.ofFn_succ, Nat.ofDigits_cons, ← ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
      digitValue]
    simp only [mul_left_comm, Finset.mul_sum]

private lemma digitValue_inj {B d : ℕ} (hB : 1 < B) {f g : Fin d → ℕ}
    (hf : ∀ i, f i < B) (hg : ∀ i, g i < B) (h : digitValue B f = digitValue B g) :
    f = g := by
  rw [digitValue_eq_ofDigits, digitValue_eq_ofDigits] at h
  have he : List.ofFn f = List.ofFn g := Nat.ofDigits_inj_of_len_eq hB (by simp)
    (fun _ hd => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact hf i)
    (fun _ hd => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact hg i) h
  exact List.ofFn_injective he

private lemma sum_digitValue {d k : ℕ} (B : ℕ) (f : Fin k → Fin d → ℕ) :
    (∑ j, digitValue B (f j)) = digitValue B (fun i => ∑ j, f j i) := by
  simp only [digitValue, Finset.sum_mul]
  exact Finset.sum_comm

/-- Simultaneous bounded sum equations reduce to a one-arc flow by using carry-free digits. -/
private theorem weightSetKfdParam_digit_sum_iff {d : ℕ} (k B : ℕ)
    (hB : 1 < B) (U : List (Fin d → ℕ)) (t : Fin d → ℕ) (ht : ∀ i, t i < B)
    (hU : ∀ u ∈ U, 0 < digitValue B u)
    (hbound : ∀ u ∈ U, ∀ i, k * u i < B) :
    weightSetKfdParam
        (bitEncode (((0, 1, [((0, 1), digitValue B t)]) : NetworkCode), U.map (digitValue B)))
        k = true ↔
      ∃ f : Fin k → Fin d → ℕ, (∀ j, f j ∈ U) ∧ ∀ i, t i = ∑ j, f j i := by
  rw [weightSetKfdParam_single_arc_iff]
  constructor
  · rintro ⟨w, hw, he⟩
    have h (j : Fin k) : ∃ u ∈ U, digitValue B u = w j := List.mem_map.mp (hw j).2
    choose f hf hwf using h
    have hsum (i : Fin d) : (∑ j, f j i) < B := by
      by_cases hk : k = 0
      · subst k
        simpa using (show 0 < B by omega)
      · have hn (j : Fin k) : f j i ≤ (B - 1) / k := by
          apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mpr
          rw [Nat.mul_comm]
          exact Nat.le_sub_one_of_lt (hbound _ (hf j) i)
        calc
          (∑ j, f j i) ≤ ∑ _j : Fin k, (B - 1) / k := Finset.sum_le_sum fun j _ => hn j
          _ = (B - 1) / k * k := by simp [Nat.mul_comm]
          _ ≤ B - 1 := Nat.div_mul_le_self _ _
          _ < B := by omega
    simp only [← hwf, sum_digitValue] at he
    exact ⟨f, hf, congrFun (digitValue_inj hB ht hsum he)⟩
  · rintro ⟨f, hf, he⟩
    refine ⟨fun j => digitValue B (f j), fun j => ⟨hU _ (hf j), List.mem_map.mpr
      ⟨f j, hf j, rfl⟩⟩, ?_⟩
    rw [sum_digitValue, funext he]

-- Slot zero chooses the row. Each remaining slot chooses whether to keep one item.
-- The label digits use each slot once, and the row digits force all choices into the same row.
private abbrev Selection (n r : ℕ) := Fin (n + 1) × Fin r × Bool

private abbrev Coordinate (n : ℕ) := Fin (n + 1) ⊕ Option (Fin n)

private def selectionDigits {n r : ℕ} (a : Fin r → Fin n → ℕ) (t : Fin r → ℕ)
    (M : ℕ) (s : Selection n r) : Coordinate n → ℕ
  | .inl slot => if s.1 = slot then 1 else 0
  | .inr (some j) => if s.1 = 0 then r - s.2.1 else if s.1 = j.succ then s.2.1 else 0
  | .inr none => Fin.cases (M - t s.2.1) (fun j => if s.2.2 then a s.2.1 j else 0) s.1

private def selectionTarget (n r M : ℕ) : Coordinate n → ℕ
  | .inl _ => 1
  | .inr (some _) => r
  | .inr none => M

private lemma alignedSelection {n r M : ℕ} {a : Fin r → Fin n → ℕ} {t : Fin r → ℕ}
    (ht : ∀ row, t row ≤ M) (f : Fin (n + 1) → Selection n r) (hf : ∀ j, (f j).1 = j) :
    (∀ c, selectionTarget n r M c = ∑ j, selectionDigits a t M (f j) c) ↔
      (∀ j : Fin n, (f j.succ).2.1 = (f 0).2.1) ∧
        (∑ j : Fin n, if (f j.succ).2.2 then a (f j.succ).2.1 j else 0) = t (f 0).2.1 := by
  classical
  have hlabel (slot : Fin (n + 1)) :
      (∑ j, selectionDigits a t M (f j) (.inl slot)) = 1 := by
    simp [selectionDigits, hf]
  have hrow (i : Fin n) :
      (∑ j, selectionDigits a t M (f j) (.inr (some i))) =
        r - (f 0).2.1 + (f i.succ).2.1 := by
    rw [Fin.sum_univ_succ]
    simp [selectionDigits, hf]
  have htotal :
      (∑ j, selectionDigits a t M (f j) (.inr none)) =
        M - t (f 0).2.1 + ∑ j : Fin n, if (f j.succ).2.2 then a (f j.succ).2.1 j else 0 := by
    rw [Fin.sum_univ_succ]
    simp [selectionDigits, hf]
  constructor
  · intro he
    refine ⟨fun j => Fin.ext ?_, ?_⟩
    · have h := he (.inr (some j))
      rw [hrow] at h
      change r = _ at h
      have := (f 0).2.1.isLt
      omega
    · have h := he (.inr none)
      rw [htotal] at h
      change M = _ at h
      have := ht (f 0).2.1
      omega
  · rintro ⟨he, hsum⟩ c
    cases c with
    | inl slot => simpa only [selectionTarget] using (hlabel slot).symm
    | inr c =>
      cases c with
      | none =>
        change M = _
        rw [htotal, hsum, Nat.sub_add_cancel (ht _)]
      | some slot =>
        change r = _
        rw [hrow, he slot, Nat.sub_add_cancel (f 0).2.1.isLt.le]

private lemma selectionDigits_sum_iff {n r M : ℕ} {a : Fin r → Fin n → ℕ}
    {t : Fin r → ℕ} (ht : ∀ row, t row ≤ M) (active : List (Fin r)) :
    (∃ f : Fin (n + 1) → Selection n r, (∀ j, (f j).2.1 ∈ active) ∧
      ∀ c, selectionTarget n r M c = ∑ j, selectionDigits a t M (f j) c) ↔
      ∃ row ∈ active, ∃ keep : Fin n → Bool,
        (∑ j, if keep j then a row j else 0) = t row := by
  classical
  constructor
  · rintro ⟨f, hactive, h⟩
    let slot (j : Fin (n + 1)) := (f j).1
    have hs : Function.Surjective slot := by
      intro i
      have hi : 1 = ∑ j, if slot j = i then 1 else 0 := h (.inl i)
      by_contra! hn
      simp [hn] at hi
    let e := Equiv.ofBijective slot ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    let g (j : Fin (n + 1)) := f (e.symm j)
    have hg (j : Fin (n + 1)) : (g j).1 = j := e.apply_symm_apply j
    have h' (c : Coordinate n) : selectionTarget n r M c = ∑ j, selectionDigits a t M (g j) c :=
      (h c).trans (e.symm.sum_comp (fun j => selectionDigits a t M (f j) c)).symm
    obtain ⟨hr, hsum⟩ := (alignedSelection ht g hg).mp h'
    refine ⟨(g 0).2.1, hactive _, fun j => (g j.succ).2.2, ?_⟩
    simpa only [hr] using hsum
  · rintro ⟨row, hactive, keep, he⟩
    let f : Fin (n + 1) → Selection n r :=
      Fin.cases (0, row, false) fun j => (j.succ, row, keep j)
    have hf (j : Fin (n + 1)) : (f j).1 = j := by
      cases j using Fin.cases <;> simp [f]
    refine ⟨f, fun j => ?_, (alignedSelection ht f hf).mpr ⟨fun j => ?_, ?_⟩⟩
    · cases j using Fin.cases <;> simpa [f] using hactive
    · simp [f]
    · rw [show (f 0).2.1 = row by simp [f], ← he]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hj : keep j <;> simp [f, hj]

private def selectionCoordEquiv (n : ℕ) : Coordinate n ≃ Fin ((n + 1) + (n + 1)) :=
  (Equiv.sumCongr (Equiv.refl _) (finSuccEquiv n).symm).trans finSumFinEquiv

private def encodeSelection {n : ℕ} (v : Coordinate n → ℕ) :
    Fin ((n + 1) + (n + 1)) → ℕ :=
  v ∘ (selectionCoordEquiv n).symm

private def selectionBase (n r M : ℕ) : ℕ := (n + 1) * (r + M + 1) + 1

private def enumerateSelections (n : ℕ) {r : ℕ} (active : List (Fin r)) :
    List (Selection n r) :=
  active.flatMap fun row => (List.finRange (n + 1)).flatMap fun slot =>
    [(slot, row, false), (slot, row, true)]

private lemma mem_enumerateSelections {n r : ℕ} {active : List (Fin r)} {s : Selection n r} :
    s ∈ enumerateSelections n active ↔ s.2.1 ∈ active := by
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := List.mem_flatMap.mp h
    obtain ⟨slot, _, h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact hrow
  · intro h
    refine List.mem_flatMap.mpr ⟨s.2.1, h, List.mem_flatMap.mpr ⟨s.1, by simp, ?_⟩⟩
    obtain ⟨slot, row, b⟩ := s
    cases b <;> simp

private def selectionVectors {n r : ℕ} (a : Fin r → Fin n → ℕ)
    (t : Fin r → ℕ) (M : ℕ) (active : List (Fin r)) : List (Fin ((n + 1) + (n + 1)) → ℕ) :=
  (enumerateSelections n active).map fun s => encodeSelection (selectionDigits a t M s)

private def encodeSubsetSumFamily {n r : ℕ} (a : Fin r → Fin n → ℕ)
    (t : Fin r → ℕ) (M : ℕ) (active : List (Fin r)) : List Bool :=
  let B := selectionBase n r M
  let v := digitValue B (encodeSelection (selectionTarget n r M))
  bitEncode
    (((0, 1, [((0, 1), v)]) : NetworkCode), (selectionVectors a t M active).map (digitValue B))

/-- A single arc can test whether any of a family of SUBSET-SUM instances has a solution.
Each instance supplies `n` items, and the resulting flow uses `n + 1` paths. -/
private theorem weightSetKfdParam_subsetSumFamily_iff {n r : ℕ}
    (a : Fin r → Fin n → ℕ) (t : Fin r → ℕ) (M : ℕ) (active : List (Fin r))
    (ha : ∀ row j, a row j ≤ M) (ht : ∀ row, t row ≤ M) :
    weightSetKfdParam (encodeSubsetSumFamily a t M active) (n + 1) = true ↔
      ∃ row ∈ active, ∃ keep : Fin n → Bool,
        (∑ j, if keep j then a row j else 0) = t row := by
  classical
  let B := selectionBase n r M
  let e := selectionCoordEquiv n
  have hB : 1 < B := by
    have h := Nat.mul_pos (show 0 < n + 1 by omega) (show 0 < r + M + 1 by omega)
    exact Nat.succ_lt_succ h
  have htarget (i : Fin ((n + 1) + (n + 1))) :
      encodeSelection (selectionTarget n r M) i < B := by
    change selectionTarget n r M (e.symm i) < B
    have h : r + M + 1 ≤ (n + 1) * (r + M + 1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (r + M + 1) (show 1 ≤ n + 1 by omega)
    cases e.symm i with
    | inl j => simp only [selectionTarget, B, selectionBase]; omega
    | inr j => cases j <;> simp only [selectionTarget, B, selectionBase] <;> omega
  have hmem {u} : u ∈ selectionVectors a t M active ↔
      ∃ s, s.2.1 ∈ active ∧ encodeSelection (selectionDigits a t M s) = u := by
    simp only [selectionVectors, List.mem_map, mem_enumerateSelections]
  have hpos (u) (hu : u ∈ selectionVectors a t M active) : 0 < digitValue B u := by
    obtain ⟨s, _, rfl⟩ := hmem.mp hu
    let i := e (.inl s.1)
    have hi : encodeSelection (selectionDigits a t M s) i = 1 := by
      simp [encodeSelection, e, i, selectionDigits]
    have h := Finset.single_le_sum (f := fun j =>
      encodeSelection (selectionDigits a t M s) j * B ^ (j : ℕ))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hi, one_mul] at h
    exact (pow_pos (by omega : 0 < B) _).trans_le h
  have hbound (u) (hu : u ∈ selectionVectors a t M active) (i) : (n + 1) * u i < B := by
    obtain ⟨s, _, rfl⟩ := hmem.mp hu
    change (n + 1) * selectionDigits a t M s (e.symm i) < B
    apply Nat.lt_succ_of_le
    apply Nat.mul_le_mul_left
    cases h : e.symm i with
    | inl j => simp only [selectionDigits]; split <;> omega
    | inr j =>
      cases j with
      | none =>
        cases hs : s.1 using Fin.cases with
        | zero => simp only [selectionDigits, hs, Fin.cases_zero]; omega
        | succ j =>
          have := ha s.2.1 j
          simp only [selectionDigits, hs, Fin.cases_succ]
          split <;> omega
      | some j =>
        have := s.2.1.isLt
        simp only [selectionDigits]
        split
        · omega
        · split <;> omega
  unfold encodeSubsetSumFamily
  rw [weightSetKfdParam_digit_sum_iff (n + 1) B hB _ _ htarget hpos hbound,
    ← selectionDigits_sum_iff ht active]
  constructor
  · rintro ⟨f, hf, h⟩
    have hex (j : Fin (n + 1)) := hmem.mp (hf j)
    choose g hactive hg using hex
    refine ⟨g, hactive, fun c => ?_⟩
    have hc := h (e c)
    simp only [← hg, encodeSelection, Function.comp_apply, e, Equiv.symm_apply_apply] at hc
    exact hc
  · rintro ⟨f, hactive, h⟩
    exact ⟨fun j => encodeSelection (selectionDigits a t M (f j)),
      fun j => hmem.mpr ⟨f j, hactive j, rfl⟩, fun i => h (e.symm i)⟩

private lemma kernelRange_lt (B : ℕ) : 3 ^ B * (B + 1) < 2 ^ (3 * B + 1) := by
  have hpow : B + 1 ≤ 2 ^ B := by
    induction B with
    | zero => decide
    | succ B ih =>
      rw [pow_succ]
      omega
  calc
    _ ≤ 4 ^ B * 2 ^ B := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hpow
    _ = 2 ^ (3 * B) := by
      rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, ← pow_add]
      congr 1
      omega
    _ < 2 ^ (3 * B + 1) := by
      rw [pow_succ]
      have h := pow_pos (by decide : 0 < (2 : ℕ)) (3 * B)
      omega

-- An output covers the inputs that occur in at least one tuple with that output.
private def covered {α β : Type} {r : ℕ} (f : (Fin r → α) → β) (s : Finset α)
    (y : β) (x : α) : Prop :=
  ∃ z : Fin r → α, (∀ i, z i ∈ s) ∧ f z = y ∧ ∃ i, z i = x

private theorem exists_large_cover {α β : Type} [Fintype β] {r : ℕ}
    (f : (Fin r → α) → β) (s : Finset α) (hs : s.Nonempty)
    (hr : Fintype.card β < 2 ^ r) :
    ∃ y, ∃ a : Finset α, a ⊆ s ∧ s.card < 2 * a.card ∧ ∀ x ∈ a, covered f s y x := by
  classical
  let a (y : β) := s.filter (covered f s y)
  by_contra! h
  have hsmall (y : β) : (a y).card ≤ s.card / 2 := by
    have hn : ¬ s.card < 2 * (a y).card := by
      intro hlarge
      obtain ⟨x, hx, hn⟩ := h y (a y) (Finset.filter_subset _ _) hlarge
      exact hn (Finset.mem_filter.mp hx).2
    omega
  let word (z : Fin r → ↥s) (i : Fin r) : α := z i
  have occurs (z : Fin r → ↥s) (i : Fin r) : (z i).val ∈ a (f (word z)) :=
    Finset.mem_filter.mpr ⟨(z i).property, word z, fun j => (z j).property, rfl, i, rfl⟩
  let pos (y : β) := Fintype.equivFin (↥(a y))
  let index (y : β) (x : ↥(a y)) : Fin (s.card / 2) :=
    (pos y x).castLE (by simpa only [Fintype.card_coe] using hsmall y)
  let code (z : Fin r → ↥s) : β × (Fin r → Fin (s.card / 2)) :=
    (f (word z), fun i => index _ ⟨(z i).val, occurs z i⟩)
  have unique {y v : β} (x : ↥(a y)) (w : ↥(a v)) (h : y = v)
      (he : index y x = index v w) : x.val = w.val := by
    subst v
    apply congrArg Subtype.val
    apply (pos y).injective
    apply Fin.ext
    exact congrArg (fun i : Fin (s.card / 2) => i.val) he
  have hi : Function.Injective code := by
    intro z w he
    funext i
    apply Subtype.ext
    exact unique ⟨_, occurs z i⟩ ⟨_, occurs w i⟩ (congrArg Prod.fst he)
      (congrFun (congrArg Prod.snd he) i)
  have hc := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hc
  have hmul : 2 ^ r * s.card ^ r ≤ Fintype.card β * s.card ^ r := calc
    _ ≤ 2 ^ r * (Fintype.card β * (s.card / 2) ^ r) := Nat.mul_le_mul_left _ hc
    _ = Fintype.card β * (2 * (s.card / 2)) ^ r := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact hr.not_ge (Nat.le_of_mul_le_mul_right hmul (pow_pos (Finset.card_pos.mpr hs) _))

-- Removing each covered set more than halves the number of remaining inputs.
private theorem short_cover {α β : Type} [Fintype β] {r : ℕ} (f : (Fin r → α) → β)
    (hr : Fintype.card β < 2 ^ r) (s : Finset α) (d : ℕ) (hd : s.card < 2 ^ d) :
    ∃ ys : List β, ys.length ≤ d ∧
      (∀ y ∈ ys, ∃ z : Fin r → α, (∀ i, z i ∈ s) ∧ f z = y) ∧
      ∀ x ∈ s, ∃ y ∈ ys, covered f s y x := by
  classical
  induction d generalizing s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by simpa using hd)
    subst s
    exact ⟨[], by simp⟩
  | succ d ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[], by simp⟩
    obtain ⟨y, a, ha, hsize, hc⟩ := exists_large_cover f s hs hr
    have hrem : (s \ a).card < 2 ^ d := by
      rw [Finset.card_sdiff_of_subset ha]
      rw [pow_succ] at hd
      omega
    obtain ⟨ys, hlen, hys, hcov⟩ := ih (s \ a) hrem
    have liftMem {x : α} (h : x ∈ s \ a) := (Finset.mem_sdiff.mp h).1
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < a.card by omega)
    obtain ⟨z, hz, he, _⟩ := hc x₀ hx₀
    refine ⟨y :: ys, by simpa using hlen, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨z, hz, he⟩
      · obtain ⟨w, hw, he⟩ := hys v hv
        exact ⟨w, fun i => liftMem (hw i), he⟩
    · intro x hx
      by_cases hxa : x ∈ a
      · exact ⟨y, by simp, hc x hxa⟩
      · obtain ⟨v, hv, w, hw, he, hocc⟩ := hcov x (Finset.mem_sdiff.mpr ⟨hx, hxa⟩)
        exact ⟨v, List.mem_cons_of_mem _ hv, w, fun i => liftMem (hw i), he, hocc⟩

private abbrev KernelOutput (B : ℕ) :=
  {p : List Bool × ℕ // p.1.length ≤ B ∧ p.2 ≤ B}

private def outputCode {B : ℕ} (p : KernelOutput B) : (Fin B → Option Bool) × Fin (B + 1) :=
  (fun i => p.val.1[i.val]?, ⟨p.val.2, Nat.lt_succ_of_le p.property.2⟩)

private theorem outputCode_injective (B : ℕ) : Function.Injective (@outputCode B) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < B
    · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    · rw [List.getElem?_eq_none (a.property.1.trans (by omega)),
        List.getElem?_eq_none (b.property.1.trans (by omega))]
  · exact congrArg Fin.val (congrArg Prod.snd h)

private noncomputable instance instFintypeKernelOutput (B : ℕ) : Fintype (KernelOutput B) :=
  Fintype.ofInjective _ (outputCode_injective B)

private theorem card_kernelOutput (B : ℕ) : Fintype.card (KernelOutput B) < 2 ^ (3 * B + 1) := by
  apply lt_of_le_of_lt (Fintype.card_le_of_injective _ (outputCode_injective B))
  simpa using kernelRange_lt B

private def familyInput {α : Type} {n r : ℕ} (a : α → Fin n → ℕ) (t : α → ℕ) (M : ℕ)
    (z : Fin r → α) : List Bool :=
  encodeSubsetSumFamily (a ∘ z) (t ∘ z) M (List.finRange r)

private def feasible {n : ℕ} (a : Fin n → ℕ) (t : ℕ) : Prop :=
  ∃ keep : Fin n → Bool, (∑ j, if keep j then a j else 0) = t

private theorem familyInput_iff {α : Type} {n r : ℕ} (a : α → Fin n → ℕ)
    (t : α → ℕ) (M : ℕ) (ha : ∀ x j, a x j ≤ M) (ht : ∀ x, t x ≤ M) (z : Fin r → α) :
    weightSetKfdParam (familyInput a t M z) (n + 1) = true ↔ ∃ i, feasible (a (z i)) (t (z i)) := by
  simpa only [familyInput, List.mem_finRange, true_and, Function.comp_apply, feasible] using
    weightSetKfdParam_subsetSumFamily_iff (a ∘ z) (t ∘ z) M (List.finRange r)
      (fun i => ha (z i)) (fun i => ht (z i))

private theorem rejectingOutputs {α : Type} [Fintype α] {d n : ℕ} (hd : Fintype.card α < 2 ^ d)
    (a : α → Fin n → ℕ) (t : α → ℕ) (M : ℕ) (ha : ∀ x j, a x j ≤ M) (ht : ∀ x, t x ≤ M)
    (B : ℕ) (K : List Bool → List Bool × ℕ)
    (hk : ∀ u, (K u).1.length ≤ B ∧ (K u).2 ≤ B ∧
      weightSetKfdParam u (n + 1) = weightSetKfdParam (K u).1 (K u).2) :
    ∃ advice : List (KernelOutput B), advice.length ≤ d ∧
      (∀ y ∈ advice, weightSetKfdParam y.val.1 y.val.2 = false) ∧
      ∀ x, ¬ feasible (a x) (t x) → ∃ z : Fin (3 * B + 1) → α,
        (∃ i, z i = x) ∧ ∃ y ∈ advice, K (familyInput a t M z) = y.val := by
  classical
  let s := Finset.univ.filter fun x => ¬ feasible (a x) (t x)
  let f (z : Fin (3 * B + 1) → α) : KernelOutput B :=
    let u := familyInput a t M z
    ⟨K u, (hk u).1, (hk u).2.1⟩
  obtain ⟨ys, hlen, hout, hcov⟩ := short_cover f (card_kernelOutput B) s d
    ((Finset.card_le_univ _).trans_lt hd)
  refine ⟨ys, hlen, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hout y hy
    apply Bool.eq_false_iff.mpr
    intro he
    have hyes := (hk (familyInput a t M z)).2.2.trans he
    obtain ⟨i, hi⟩ := (familyInput_iff a t M ha ht z).mp hyes
    exact (Finset.mem_filter.mp (hz i)).2 hi
  · intro x hx
    obtain ⟨y, hy, z, _, he, hocc⟩ := hcov x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    exact ⟨z, hocc, y, hy, congrArg Subtype.val he⟩

-- Only the total-sum digit depends on the numbers in the input. Its place value and each
-- slot's contribution in the other digits can therefore be supplied as advice.
private def place (n r M : ℕ) : ℕ :=
  selectionBase n r M ^ ((selectionCoordEquiv n (.inr none)).val)

private def tag {n r : ℕ} (M : ℕ) (slot : Fin (n + 1)) (row : Fin r) : ℕ :=
  digitValue (selectionBase n r M)
    (encodeSelection (selectionDigits (fun _ _ => 0) (fun _ => M) M (slot, row, false)))

private def weight {n r : ℕ} (a : Fin r → Fin n → ℕ) (t : Fin r → ℕ)
    (M : ℕ) (s : Selection n r) : ℕ :=
  digitValue (selectionBase n r M) (encodeSelection (selectionDigits a t M s))

private theorem weight_eq_tag {n r : ℕ} (a : Fin r → Fin n → ℕ) (t : Fin r → ℕ)
    (M : ℕ) (s : Selection n r) :
    weight a t M s = tag M s.1 s.2.1 + selectionDigits a t M s (.inr none) * place n r M := by
  classical
  let j := selectionCoordEquiv n (.inr none)
  have hd (i : Fin ((n + 1) + (n + 1))) :
      encodeSelection (selectionDigits a t M s) i =
        encodeSelection (selectionDigits (fun _ _ => 0) (fun _ => M) M (s.1, s.2.1, false)) i +
        (if i = j then selectionDigits a t M s (.inr none) else 0) := by
    by_cases h : i = j
    · subst i
      simp only [j, encodeSelection, Function.comp_apply, Equiv.symm_apply_apply, ↓reduceIte]
      have hz : selectionDigits (fun (_ : Fin r) (_ : Fin n) => 0) (fun _ => M) M
          (s.1, s.2.1, false) (.inr none) = 0 := by
        simp only [selectionDigits, Nat.sub_self, Bool.false_eq_true, ↓reduceIte]
        cases s.1 using Fin.cases <;> simp
      simp [hz]
    · simp only [h, ↓reduceIte, Nat.add_zero]
      have hc : (selectionCoordEquiv n).symm i ≠ .inr none := by
        intro hc
        exact h (by simpa [j] using congrArg (selectionCoordEquiv n) hc)
      unfold encodeSelection
      simp only [Function.comp_apply]
      cases he : (selectionCoordEquiv n).symm i with
      | inl slot => rfl
      | inr c =>
        cases c with
        | none => exact (hc he).elim
        | some slot => rfl
  simp only [weight, digitValue, hd, Nat.add_mul, Finset.sum_add_distrib, ite_mul,
    Nat.zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tag, j, place]

private def allowedWeights {n r : ℕ} (a : Fin r → Fin n → ℕ) (t : Fin r → ℕ) (M : ℕ) :=
  (enumerateSelections n (List.finRange r)).map (weight a t M)

private def familyFlow (n r M : ℕ) :=
  digitValue (selectionBase n r M) (encodeSelection (selectionTarget n r M))

private def oneArcInput (v : ℕ) (U : List ℕ) :=
  bitEncode (((0, 1, [((0, 1), v)]) : NetworkCode), U)

private lemma familyInput_eq {α : Type} {n r : ℕ} (a : α → Fin n → ℕ) (t : α → ℕ) (M : ℕ)
    (z : Fin r → α) : familyInput a t M z =
      oneArcInput (familyFlow n r M) (allowedWeights (a ∘ z) (t ∘ z) M) := by
  simp [familyInput, encodeSubsetSumFamily, oneArcInput, familyFlow, allowedWeights,
    selectionVectors, Function.comp_def]
  rfl

private def hasRow {n r : ℕ} (M : ℕ) (row : Fin r) (a : Fin n → ℕ) (t : ℕ)
    (U : List ℕ) : Prop :=
  (∃ u ∈ U, u + t * place n r M = tag (n := n) M 0 row + M * place n r M) ∧
    ∀ j : Fin n, tag M j.succ row ∈ U ∧ tag M j.succ row + a j * place n r M ∈ U

private theorem hasRow_iff {n r : ℕ} (M : ℕ) (row : Fin r) (a : Fin n → ℕ)
    (t : ℕ) (ht : t ≤ M) (U : List ℕ) :
    hasRow M row a t U ↔ ∀ (i : Fin (n + 1)) (b : Bool),
      weight (fun _ => a) (fun _ => t) M (i, row, b) ∈ U := by
  simp only [weight_eq_tag, selectionDigits, hasRow]
  have h (u : ℕ) : u + t * place n r M = tag (n := n) M 0 row + M * place n r M ↔
      u = tag (n := n) M 0 row + (M - t) * place n r M := by
    have he : (M - t) * place n r M + t * place n r M = M * place n r M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ht]
    rw [← he, ← Nat.add_assoc, Nat.add_right_cancel_iff]
  simp only [h]
  constructor
  · rintro ⟨h₀, hs⟩ i b
    cases i using Fin.cases with
    | zero => simpa using h₀
    | succ j => cases b <;> simp [hs]
  · intro hw
    refine ⟨by simpa using hw 0 false, fun j => ⟨?_, ?_⟩⟩
    · simpa using hw j.succ false
    · simpa using hw j.succ true

private lemma allowedWeights_hasRow {n r : ℕ} (a : Fin r → Fin n → ℕ) (t : Fin r → ℕ)
    (M : ℕ) (ht : ∀ row, t row ≤ M) (row : Fin r) :
    hasRow M row (a row) (t row) (allowedWeights a t M) := by
  apply (hasRow_iff _ _ _ _ (ht row) _).mpr
  intro i b
  apply List.mem_map.mpr
  refine ⟨(i, row, b), mem_enumerateSelections.mpr (by simp), ?_⟩
  simp only [weight_eq_tag, selectionDigits]

private lemma feasible_of_row_accepts {n r : ℕ} (a : Fin n → ℕ) (t M : ℕ) (ha : ∀ j, a j ≤ M)
    (ht : t ≤ M) (row : Fin r) (U : List ℕ) (hr : hasRow M row a t U) (hf : feasible a t) :
    weightSetKfdParam (oneArcInput (familyFlow n r M) U) (n + 1) = true := by
  let A := fun (_ : Fin r) => a
  let T := fun (_ : Fin r) => t
  have he := (weightSetKfdParam_subsetSumFamily_iff A T M [row]
    (fun _ => ha) (fun _ => ht)).mpr ⟨row, by simp, hf⟩
  rw [encodeSubsetSumFamily, weightSetKfdParam_single_arc_iff] at he
  obtain ⟨w, hw, hsum⟩ := he
  apply (weightSetKfdParam_single_arc_iff _ _ _).mpr
  refine ⟨w, fun j => ⟨(hw j).1, ?_⟩, hsum⟩
  obtain ⟨v, hv, hval⟩ := List.mem_map.mp (hw j).2
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  have hr' : s.2.1 = row := by simpa using mem_enumerateSelections.mp hs
  obtain ⟨i, z, b⟩ := s
  change z = row at hr'
  subst z
  rw [← hval]
  exact (hasRow_iff _ _ _ _ ht _).mp hr i b

open MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw (natMemRaw polyNatMemRaw
  natMemRaw_eq)

private abbrev Word := List Bool

private def pack (s t : Word) := delimit s ++ t

private def plusWord (s t : Word) := encodeNat (decodeNat s + decodeNat t)
private def timesWord (s t : Word) := encodeNat (decodeNat s * decodeNat t)

private def itemCheck (ctx item off : Word) : Bool :=
  let U := firstFrame ctx
  natMemRaw U off && natMemRaw U (plusWord off (timesWord item (afterFrame ctx)))

private theorem polyItemCheck : IsPolyTime (fun s => itemCheck (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s))) := by
  let u := polyFirstFrame.comp polyFirstFrame
  let off := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.and (polyNatMemRaw u off) (polyNatMemRaw u (polyEncodeAdd off
    (polyEncodeMul (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame))))

private def selectorCheck (ctx u : Word) : Bool :=
  decide (decodeNat u + decodeNat (firstFrame ctx) = decodeNat (afterFrame ctx))

private theorem polySelectorCheck : IsPolyTime (fun s => selectorCheck (firstFrame s)
    (afterFrame s)) := by
  have h := polyNatEq (polyEncodeAdd polyAfterFrame (polyFirstFrame.comp polyFirstFrame))
    (polyFirstFrame.comp polyAfterFrame)
  simpa only [selectorCheck, decode_encodeNat, Function.comp_apply] using h

private def rowCheck (ctx row : Word) : Bool :=
  let U := firstFrame ctx
  let c := firstFrame (afterFrame ctx)
  let ss := afterFrame (afterFrame ctx)
  anyF selectorCheck (pack (timesWord (firstFrame ss) c) (firstFrame row)) U &&
    all2 itemCheck (pack U c) (afterFrame ss) (afterFrame row)

private theorem polyRowCheck : IsPolyTime (fun s => rowCheck (firstFrame s) (afterFrame s)) := by
  let u := polyFirstFrame.comp polyFirstFrame
  let c := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  let ss := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  exact IsPolyTime.combine Bool.and
    (polyAnyF polySelectorCheck (polyPack (polyEncodeMul (ss.comp polyFirstFrame) c)
      (polyAfterFrame.comp polyFirstFrame)) u)
    (polyAll2 polyItemCheck (polyPack u c) (ss.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))

private def rowRecord {n r : ℕ} (M : ℕ) (row : Fin r) : Word :=
  pack (encodeNat (tag (n := n) M 0 row + M * place n r M))
    (bitEncode (List.ofFn fun j : Fin n => tag M j.succ row))

private def frames (xs : List Word) : Word := (xs.map delimit).flatten

-- The table fixes the network, unary parameter and place value. The final two lists hold
-- one record per row and the kernel outputs that certify rejection.
private def table (n r M : ℕ) (ys : List (Word × ℕ)) : Word :=
  let v := familyFlow n r M
  let net : NetworkCode := (0, 1, [((0, 1), v)])
  pack (delimit (bitEncode net)) (pack (List.replicate (n + 1) true)
    (pack (encodeNat (place n r M)) (pack (frames (List.ofFn (rowRecord (n := n) (r := r) M)))
      (frames (ys.map bitEncode)))))

private def query (K : Word × Word → Word × ℕ) (a U : Word) : Word :=
  bitEncode (K (firstFrame a ++ U, firstFrame (afterFrame a)))

private def checkTable (K : Word × Word → Word × ℕ) (a ss U : Word) : Bool :=
  let p := afterFrame (afterFrame a)
  (bitDecode (α := List ℕ) U).isSome &&
    anyF (fun s t => decide (s = t)) (query K a U) (afterFrame (afterFrame p)) &&
    anyF rowCheck (pack U (pack (firstFrame p) ss)) (firstFrame (afterFrame p))

private theorem polyEqWord {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide (a s = b s)) := by
  have inj (u v : Word) : decodeNat (u ++ [true]) = decodeNat (v ++ [true]) ↔ u = v := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have he := congrArg encodeNat h
    simpa [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat] using he
  simpa only [inj] using polyNatEq (polyAppend ha (polyConst [true]))
    (polyAppend hb (polyConst [true]))

private theorem polyCheckTable {K : Word × Word → Word × ℕ} (hK : IsPolyTime K)
    {a ss u : Word → Word} (ha : IsPolyTime a) (hs : IsPolyTime ss) (hu : IsPolyTime u) :
    IsPolyTime (fun x => checkTable K (a x) (ss x) (u x)) := by
  have hq := ((polyPair (polyAppend (ha.comp polyFirstFrame) hu)
    ((ha.comp polyAfterFrame).comp polyFirstFrame)).comp hK).comp polyEncode
  let p := (ha.comp polyAfterFrame).comp polyAfterFrame
  exact IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (polyDecodable_list polyDecodable_nat _ hu)
    (polyAnyF (P := fun l r => decide (l = r)) (polyEqWord polyFirstFrame polyAfterFrame) hq
      ((p.comp polyAfterFrame).comp polyAfterFrame)))
    (polyAnyF polyRowCheck (polyPack hu (polyPack (p.comp polyFirstFrame) hs))
      ((p.comp polyAfterFrame).comp polyFirstFrame))

private def padSS (padding : Word) := padding.map fun _ => false

private theorem polyPadSS : IsPolyTime padSS := by
  let step (_ : Unit) (_ : Bool) : Unit × Word := ((), [false])
  have h (x : Word) : scan step (fun _ => []) () x = padSS x := by
    induction x with
    | nil => rfl
    | cons b bs ih => exact congrArg (false :: ·) ih
  exact funext h ▸ polyScan step (fun _ => []) ()

private def checkInput (K : Word × Word → Word × ℕ) (f : Word → Word)
    (z : (Word × Word) × Word) : Bool :=
  checkTable K z.1.2 (f z.1.1 ++ padSS (afterFrame z.2)) (firstFrame z.2)

private theorem polyCheckInput {K : Word × Word → Word × ℕ} (hk : IsPolyTime K)
    {f : Word → Word} (hf : IsPolyTime f) : IsPolyTime (checkInput K f) := by
  let x (s : Word) := unframeBits (firstFrame (firstFrame s))
  let a (s : Word) := unframeBits (afterFrame (firstFrame s))
  let w (s : Word) := unframeBits (afterFrame s)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime x := (polyFirstFrame.comp polyFirstFrame).comp hu
  have ha : IsPolyTime a := (polyFirstFrame.comp polyAfterFrame).comp hu
  have hw : IsPolyTime w := polyAfterFrame.comp hu
  apply polyFromRaw (polyCheckTable hk ha (polyAppend (hx.comp hf)
    ((hw.comp polyAfterFrame).comp polyPadSS)) (hw.comp polyFirstFrame))
  rintro ⟨⟨u, a₀⟩, w₀⟩
  let raw := pack (pack (bitEncode u) (bitEncode a₀)) (bitEncode w₀)
  change checkTable K (a raw) (f (x raw) ++ padSS (afterFrame (w raw))) (firstFrame (w raw)) = _
  simp [x, a, w, raw, pack, unframeBits_encode, checkInput]


open Cslib.Complexity.Karp

private lemma numberFrames (ns : List ℕ) :
    ns.flatMap (fun x => delimit (encodeNat x)) = bitEncode ns := by
  induction ns with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, ih]; rfl

private lemma encodeSS_pack (as : List ℕ) (t : ℕ) :
    encodeSS as t = pack (encodeNat t) (bitEncode as) := by rw [encodeSS, numberFrames]; rfl

private lemma first_pack (s t : Word) : firstFrame (pack s t) = s := firstFrame_delimit _ _
private lemma after_pack (s t : Word) : afterFrame (pack s t) = t := afterFrame_delimit _ _

attribute [local simp] first_pack after_pack

private lemma any_frames (xs : List Word) (p : Word → Word → Bool) (c : Word) :
    anyF p c (frames xs) = true ↔ ∃ x ∈ xs, p c x = true := by
  simp [anyF, frames, undelimitBlocks_flatten_delimit]

private lemma checkSelector_iff {U : Word} {ws : List ℕ} (hu : bitDecode U = some ws) (v t : ℕ) :
    anyF selectorCheck (pack (encodeNat t) (encodeNat v)) U = true ↔
      ∃ u ∈ ws, u + t = v := by
  rw [anyF_decode hu (Q := fun u => decide (u + t = v))]
  · simp
  · intro b u hb
    simp [selectorCheck, (Option.some.inj hb : decodeNat b = u)]

private lemma checkItems_iff {U : Word} {ws : List ℕ} (hu : bitDecode U = some ws)
    (c : ℕ) (as tags : List ℕ) :
    all2 itemCheck (pack U (encodeNat c)) (bitEncode as) (bitEncode tags) = true ↔
      as.length = tags.length ∧
      ∀ p ∈ as.zip tags, p.2 ∈ ws ∧ p.2 + p.1 * c ∈ ws := by
  rw [all2_decode (bitDecode_bitEncode as) (bitDecode_bitEncode tags)
    (Q := fun a d => decide (d ∈ ws ∧ d + a * c ∈ ws))]
  · simp
  · intro b d a z hb hd
    simp [itemCheck, timesWord, plusWord, natMemRaw_eq hu,
      (Option.some.inj hb : decodeNat b = a), (Option.some.inj hd : decodeNat d = z)]

private lemma zip_vectors {α β : Type} {n : ℕ} (a : Fin n → α) (b : Fin n → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn fun j => (a j, b j) := by
  apply List.ext_getElem <;> simp

private theorem rowCheck_iff {n r : ℕ} (row : Fin r) (M : ℕ) (as : List ℕ) (t : ℕ)
    {U : Word} {ws : List ℕ} (hu : bitDecode U = some ws) :
    rowCheck (pack U (pack (encodeNat (place n r M)) (encodeSS as t)))
        (rowRecord (n := n) M row) = true ↔
      ∃ a : Fin n → ℕ, as = List.ofFn a ∧ hasRow M row a t ws := by
  simp only [rowCheck, rowRecord, encodeSS_pack, first_pack, after_pack, timesWord,
    decode_encodeNat, Bool.and_eq_true, checkSelector_iff hu, checkItems_iff hu,
    List.length_ofFn]
  constructor
  · rintro ⟨hz, hlen, hall⟩
    let a (i : Fin n) := as.get (i.cast hlen.symm)
    have he : as = List.ofFn a := by
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hj
        simp [a]
    rw [he, zip_vectors] at hall
    exact ⟨a, he, hz, fun j => hall _ (List.mem_ofFn.mpr ⟨j, rfl⟩)⟩
  · rintro ⟨a, rfl, h₀, hs⟩
    refine ⟨h₀, List.length_ofFn, ?_⟩
    rw [zip_vectors]
    exact List.forall_mem_ofFn_iff.mpr hs

private theorem table_accepts_iff {n r M : ℕ} (ys : List (Word × ℕ))
    (K : Word × Word → Word × ℕ) (as : List ℕ) (t : ℕ) (U : Word) :
    checkTable K (table n r M ys) (encodeSS as t) U = true ↔
      ∃ ws : List ℕ, bitDecode U = some ws ∧
        K (pack (bitEncode (((0, 1, [((0, 1), familyFlow n r M)]) : NetworkCode))) U,
          List.replicate (n + 1) true) ∈ ys ∧
        ∃ row : Fin r, ∃ a : Fin n → ℕ, as = List.ofFn a ∧ hasRow M row a t ws := by
  simp only [checkTable, table, query, first_pack, after_pack, Bool.and_eq_true, any_frames,
    List.mem_map, List.mem_ofFn, decide_eq_true_eq]
  have hi {p q : Word × ℕ} (h : bitEncode p = bitEncode q) : p = q :=
    Option.some.inj (by simpa using congrArg (bitDecode (α := Word × ℕ)) h)
  constructor
  · rintro ⟨⟨hok, _, ⟨y, hy, rfl⟩, he⟩, _, ⟨row, rfl⟩, hr⟩
    obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp hok
    exact ⟨ws, hw, hi he ▸ hy, row, (rowCheck_iff row M as t hw).mp hr⟩
  · rintro ⟨ws, hw, hy, row, a, ha, hr⟩
    exact ⟨⟨by simp [hw], _, ⟨_, hy, rfl⟩, rfl⟩, _, ⟨row, rfl⟩,
      (rowCheck_iff row M as t hw).mpr ⟨a, ha, hr⟩⟩

private lemma decoded_oneArc (v : ℕ) {U : Word} {ws : List ℕ} (h : bitDecode U = some ws)
    (k : ℕ) :
    weightSetKfdParam (pack (bitEncode (((0, 1, [((0, 1), v)]) : NetworkCode))) U) k =
      weightSetKfdParam (oneArcInput v ws) k := by
  let net : NetworkCode := (0, 1, [((0, 1), v)])
  have decode {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]
      (a : α) (b : β) (u : Word) (hb : bitDecode u = some b) :
      bitDecode (pack (bitEncode a) u) = some (a, b) := by
    change (match undelimit (delimit (bitEncode a) ++ u) with
      | none => none
      | some (l, r) => match bitDecode (α := α) l, bitDecode (α := β) r with
        | some x, some y => some (x, y)
        | _, _ => none) = some (a, b)
    simp [hb]
  change weightSetKfdParam (pack (bitEncode net) U) k =
    weightSetKfdParam (bitEncode (net, ws)) k
  simp only [weightSetKfdParam, decode net ws U h, bitDecode_bitEncode]


private lemma encodeSS_pad (as : List ℕ) (t : ℕ) (pad : Word) :
    encodeSS as t ++ padSS pad = encodeSS (as ++ List.replicate pad.length 0) t := by
  have he : (List.replicate pad.length 0).flatMap (fun x => delimit (encodeNat x)) =
      padSS pad := by
    induction pad with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons, List.replicate_succ, List.flatMap_cons, ih]
      rfl
  simp [encodeSS, List.flatMap_append, he, List.append_assoc]

private lemma feasible_iff_sublist {n : ℕ} (a : Fin n → ℕ) (t : ℕ) :
    feasible a t ↔ ∃ l : List ℕ, l.Sublist (List.ofFn a) ∧ l.sum = t := by
  rw [← Cslib.Bioinformatics.Motifs.PWM.accessible_itemMatrix_iff]
  let e : Fin (List.ofFn a).length ≃ Fin n := finCongr List.length_ofFn
  have he (i : Fin (List.ofFn a).length) : (List.ofFn a).get i = a (e i) := by
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    apply congrArg a
    exact Fin.ext (by simp [e])
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ e, ?_⟩
    simp only [Cslib.Bioinformatics.Motifs.PWM.score, Cslib.Bioinformatics.Motifs.PWM.itemMatrix,
      he, Function.comp_apply]
    exact (e.sum_comp (fun j => if w j then a j else 0)).trans hw
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ e.symm, ?_⟩
    rw [← e.sum_comp]
    simpa only [Cslib.Bioinformatics.Motifs.PWM.score, Cslib.Bioinformatics.Motifs.PWM.itemMatrix,
      he, Function.comp_apply, Equiv.symm_apply_apply] using hw


private lemma feasible_padded {n : ℕ} {a : Fin n → ℕ} {as : List ℕ} (p t : ℕ)
    (he : as ++ List.replicate p 0 = List.ofFn a) :
    feasible a t ↔ subsetSumDec (encodeSS as t) = true := by
  rw [feasible_iff_sublist, ← he, subsetSumDec_encodeSS_eq_true]
  constructor
  · rintro ⟨l, hl, hsum⟩
    obtain ⟨left, right, rfl, hleft, hright⟩ := List.sublist_append_iff.mp hl
    obtain ⟨_, _, rfl⟩ := List.sublist_replicate_iff.mp hright
    exact ⟨left, hleft, by simpa using hsum⟩
  · rintro ⟨l, hl, hsum⟩
    exact ⟨l, hl.trans (List.sublist_append_left _ _), hsum⟩

private def width {R : Type} [Semiring R] (n r : R) := (2 * n + r + 5) * (n + 1 + (n + 1))

private lemma base_bounds (n r : ℕ) :
    1 < selectionBase n r (2 ^ n) ∧ selectionBase n r (2 ^ n) ≤ 2 ^ (2 * n + r + 5) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h' : r + 1 ≤ 2 ^ (n + r) :=
    (show r + 1 ≤ 2 ^ r from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have ht : 2 ^ n ≤ (2 : ℕ) ^ (n + r) := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : r + 2 ^ n + 1 ≤ 2 ^ (n + r + 1) := by rw [pow_succ]; omega
  have hp := Nat.mul_le_mul h hl
  rw [← pow_add] at hp
  have he : n + (n + r + 1) + 1 ≤ 2 * n + r + 5 := by omega
  have hlo := Nat.mul_pos (show 0 < n + 1 by omega) (show 0 < r + 2 ^ n + 1 by omega)
  refine ⟨by unfold selectionBase; omega, le_trans ?_ (Nat.pow_le_pow_right (by decide) he)⟩
  rw [pow_succ]
  unfold selectionBase
  omega

private lemma digit_size {n r : ℕ} (v : Coordinate n → ℕ)
    (hv : ∀ c, v c < selectionBase n r (2 ^ n)) :
    (digitValue (selectionBase n r (2 ^ n)) (encodeSelection v)).size ≤ width n r := by
  rw [Nat.size_le, digitValue_eq_ofDigits]
  have hl := Nat.ofDigits_lt_base_pow_length (base_bounds n r).1
    (l := List.ofFn (encodeSelection v)) (fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hv _)
  rw [List.length_ofFn] at hl
  exact hl.trans_le ((Nat.pow_le_pow_left (base_bounds n r).2 _).trans (le_of_eq (pow_mul ..).symm))

private lemma digit_limit (n r : ℕ) : r + 2 ^ n + 1 < selectionBase n r (2 ^ n) := by
  unfold selectionBase
  rw [Nat.add_mul, Nat.one_mul]
  omega

private lemma familyFlow_size (n r : ℕ) : (familyFlow n r (2 ^ n)).size ≤ width n r := by
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  apply digit_size
  intro c
  apply lt_of_le_of_lt _ (digit_limit n r)
  cases c with
  | inl i => simp [selectionTarget]
  | inr c => cases c <;> simp only [selectionTarget] <;> omega

private lemma weight_size {n r : ℕ} {a : Fin r → Fin n → ℕ} {t : Fin r → ℕ}
    (ha : ∀ row i, a row i ≤ 2 ^ n) (s : Selection n r) :
    (weight a t (2 ^ n) s).size ≤ width n r := by
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  apply digit_size
  intro c
  apply lt_of_le_of_lt _ (digit_limit n r)
  cases c with
  | inl i => simp only [selectionDigits]; split <;> omega
  | inr c =>
    cases c with
    | none =>
      cases h : s.1 using Fin.cases with
      | zero => simp [selectionDigits, h]; omega
      | succ i =>
        have := ha s.2.1 i
        simp only [selectionDigits, h, Fin.cases_succ]
        split <;> omega
    | some i =>
      have := s.2.1.isLt
      simp only [selectionDigits]
      split
      · omega
      · split <;> omega

private lemma place_size (n r : ℕ) : (place n r (2 ^ n)).size ≤ width n r := by
  apply Nat.size_le.mpr
  have hi := (selectionCoordEquiv n (.inr none)).isLt
  have h := Nat.pow_lt_pow_right (base_bounds n r).1 hi
  exact h.trans_le ((Nat.pow_le_pow_left (base_bounds n r).2 _).trans (le_of_eq (pow_mul ..).symm))

private lemma tag_size {n r : ℕ} (i : Fin (n + 1)) (row : Fin r) :
    (tag (2 ^ n) i row).size ≤ width n r :=
  weight_size (a := fun _ _ => 0) (t := fun _ => 2 ^ n) (by simp) (i, row, false)

private lemma ceiling_size {n r : ℕ} (row : Fin r) :
    (tag (2 ^ n) (0 : Fin (n + 1)) row + 2 ^ n * place n r (2 ^ n)).size ≤ width n r := by
  have h := weight_size (a := fun _ _ => 0) (t := fun _ => 0) (n := n) (by simp)
    (0, row, false)
  simpa only [weight_eq_tag, selectionDigits, Fin.cases_zero, Nat.sub_zero] using h

private lemma allowed_length {n r : ℕ} (a : Fin r → Fin n → ℕ) (t : Fin r → ℕ) (M : ℕ) :
    (allowedWeights a t M).length = r * ((n + 1) * 2) := by
  simp [allowedWeights, enumerateSelections, List.length_flatMap]

private lemma allowed_size {n r : ℕ} (a : Fin r → Fin n → ℕ) (t : Fin r → ℕ)
    (ha : ∀ row j, a row j ≤ 2 ^ n) :
    (bitEncode (allowedWeights a t (2 ^ n))).length ≤
      r * ((n + 1) * 2) * (2 * width n r + 1) := by
  rw [← allowed_length a t (2 ^ n)]
  apply Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
  intro v hv
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv
  exact weight_size ha s

private lemma frames_bound (xs : List Word) (b : ℕ) (hb : ∀ x ∈ xs, x.length ≤ b) :
    (frames xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => simp [frames]
  | cons x xs ih =>
    change (delimit x ++ frames xs).length ≤ _
    have hh := hb x List.mem_cons_self
    have ht := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private lemma pair_size {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp

private lemma singleton_size {α : Type} [MetaMathlibExt.BitstringEncoding α] (a : α) :
    (bitEncode [a]).length = 2 * (bitEncode a).length + 1 := by
  change (delimit (bitEncode a) ++ []).length = _
  simp

private lemma net_size (v : ℕ) :
    (bitEncode (((0, 1, [((0, 1), v)]) : NetworkCode))).length ≤ 2 * v.size + 20 := by
  simp only [pair_size, singleton_size, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  have h₀ : Nat.size 0 = 0 := rfl
  have h₁ : Nat.size 1 = 1 := rfl
  omega

private def rowLimit {R : Type} [Semiring R] (n r : R) :=
  2 * width n r + 1 + n * (2 * width n r + 1)

private lemma row_size {n r : ℕ} (i : Fin r) :
    (rowRecord (n := n) (2 ^ n) i).length ≤ rowLimit n r := by
  have ht := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    (List.ofFn fun j : Fin n => tag (2 ^ n) j.succ i) (width n r) (fun v hv => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact tag_size _ _)
  have h := ceiling_size (n := n) i
  simp only [rowRecord, pack, List.length_append, length_delimit, rowLimit,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  rw [List.length_ofFn] at ht
  omega

private def tableLimit {R : Type} [Semiring R] (n r d b : R) :=
  2 * (2 * (2 * width n r + 20) + 1) + 1 + (2 * (n + 1) + 1) + (2 * width n r + 1) +
    (2 * (r * (2 * rowLimit n r + 1)) + 1) + d * (2 * (7 * b + 1) + 1)

private lemma table_size (n r d b : ℕ) (ys : List (KernelOutput b)) (hy : ys.length ≤ d) :
    (table n r (2 ^ n) (ys.map Subtype.val)).length ≤ tableLimit n r d b := by
  have hn := net_size (familyFlow n r (2 ^ n))
  have hf := familyFlow_size n r
  have hp := place_size n r
  have hr := frames_bound (List.ofFn (rowRecord (n := n) (r := r) (2 ^ n))) (rowLimit n r)
    (fun v hv => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv; exact row_size i)
  have ho := frames_bound ((ys.map Subtype.val).map bitEncode) (7 * b + 1) (fun x hx => by
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨⟨s, k⟩, hs, hk⟩ := v
    simp only [pair_size, length_bitEncode_bits, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le.mpr (Nat.lt_two_pow_self : k < 2 ^ k)
    change s.length ≤ b at hs
    change k ≤ b at hk
    omega)
  rw [List.length_ofFn] at hr
  simp only [List.length_map] at ho
  have hz := Nat.mul_le_mul_right (2 * (7 * b + 1) + 1) hy
  simp only [table, pack, List.length_append, length_delimit, List.length_replicate,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat, tableLimit]
  omega

private def witnessLimit {R : Type} [Semiring R] (n r : R) :=
  2 * (r * ((n + 1) * 2) * (2 * width n r + 1)) + 1 + n

private lemma ss_bounds {m : ℕ} {as : List ℕ} {t : ℕ} (h : (encodeSS as t).length ≤ m) :
    as.length ≤ m ∧ t ≤ 2 ^ m ∧ ∀ a ∈ as, a ≤ 2 ^ m := by
  have hl := SSVerify.length_le_flatMap as
  simp only [encodeSS, List.length_append, length_delimit,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at h
  refine ⟨by omega, (Nat.size_le.mp (show t.size ≤ m by omega)).le, ?_⟩
  intro v hv
  have hs : (delimit (encodeNat v)).length ≤
      (as.flatMap fun a => delimit (encodeNat a)).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map_of_mem hv)
  rw [length_delimit, MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at hs
  exact (Nat.size_le.mp (show v.size ≤ m by omega)).le

private theorem fixedAdvice {d m B : ℕ} (as : (Fin d → Bool) → List ℕ)
    (t : (Fin d → Bool) → ℕ) (hlen : ∀ x, (encodeSS (as x) (t x)).length ≤ m)
    (K : Word × Word → Word × ℕ)
    (hk : ∀ u, let y := K (u, List.replicate (m + 1) true)
      y.1.length ≤ B ∧ y.2 ≤ B ∧ weightSetKfdParam u (m + 1) = weightSetKfdParam y.1 y.2) :
    ∃ adv : Word, adv.length ≤ tableLimit m (3 * B + 1) (d + 1) B ∧
      ∀ x, subsetSumDec (encodeSS (as x) (t x)) = false ↔
        ∃ w : Word, w.length ≤ witnessLimit m (3 * B + 1) ∧
          checkTable K adv (encodeSS (as x) (t x) ++ padSS (afterFrame w)) (firstFrame w) := by
  let r := 3 * B + 1
  let M := 2 ^ m
  have hl (x) := ss_bounds (hlen x)
  let padding x := m - (as x).length
  let items x := as x ++ List.replicate (padding x) 0
  have hi (x) : (items x).length = m := by
    have := (hl x).1
    simp [items, padding]; omega
  let a (x) (i : Fin m) := (items x)[i.val]'(by rw [hi]; exact i.isLt)
  have he (x) : items x = List.ofFn (a x) := by
    apply List.ext_getElem
    · simp [hi]
    · intro j hj hj'
      simp [a]
  have hbound (x) (p v : ℕ) (hv : v ∈ as x ++ List.replicate p 0) : v ≤ M := by
    rcases List.mem_append.mp hv with h | h
    · exact (hl x).2.2 _ h
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      exact Nat.zero_le _
  have ha (x) (j) : a x j ≤ M := hbound x _ _ (List.getElem_mem ..)
  have ht (x) : t x ≤ M := (hl x).2.1
  have hd : Fintype.card (Fin d → Bool) < 2 ^ (d + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
  obtain ⟨ys, hys, hno, hcover⟩ := rejectingOutputs hd a t M ha ht B _ hk
  refine ⟨table m r M (ys.map Subtype.val), table_size _ _ _ _ ys hys, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hf : ¬ feasible (a x) (t x) := by
      rw [feasible_padded (padding x) _ (he x), hx]
      decide
    obtain ⟨z, ⟨i, hix⟩, y, hy, hker⟩ := hcover x hf
    let ws := allowedWeights (a ∘ z) (t ∘ z) M
    let pad := List.replicate (padding x) false
    let w := pack (bitEncode ws) pad
    refine ⟨w, ?_, ?_⟩
    · have h := allowed_size (a ∘ z) (t ∘ z) (fun i => ha (z i))
      change (delimit (bitEncode ws) ++ pad).length ≤ _
      simp only [List.length_append, length_delimit, pad, List.length_replicate, witnessLimit,
        padding]
      change (bitEncode ws).length ≤ _ at h
      omega
    · simp only [w, first_pack, after_pack, encodeSS_pad, pad, List.length_replicate]
      apply (table_accepts_iff ..).mpr
      refine ⟨ws, bitDecode_bitEncode ws, ?_, i, a x, he x, ?_⟩
      · apply List.mem_map.mpr
        refine ⟨y, hy, ?_⟩
        rw [familyInput_eq] at hker
        exact hker.symm
      · have h := allowedWeights_hasRow (a ∘ z) (t ∘ z) M (fun i => ht (z i)) i
        simpa only [Function.comp_apply, hix] using h
  · rintro ⟨w, _, hw⟩
    rw [encodeSS_pad] at hw
    obtain ⟨ws, hu, hkernel, row, v, hv, hrow⟩ := (table_accepts_iff ..).mp hw
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hkernel
    apply Bool.eq_false_iff.mpr
    intro hyes
    have hfeas := (feasible_padded _ _ hv).mpr hyes
    have hb (j : Fin m) : v j ≤ M := by
      apply hbound x (afterFrame w).length
      rw [hv]
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    have hflow := feasible_of_row_accepts v (t x) M hb (ht x) row ws hrow hfeas
    let u := pack (bitEncode (((0, 1, [((0, 1), familyFlow m r M)]) : NetworkCode))) (firstFrame w)
    have hcorrect := (hk u).2.2
    change y.val = K (u, _) at heq
    rw [← heq] at hcorrect
    have h := (decoded_oneArc (familyFlow m r M) hu (m + 1)).trans hflow
    exact Bool.noConfusion ((h.symm.trans hcorrect).trans (hno y hy))

private lemma encodedReduction {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hL : L ∈ Cslib.Complexity.NP) :
    ∃ f : Word → Word, IsPolyTime f ∧ (∀ x, L x = subsetSumDec (f x)) ∧
      ∀ x, ∃ as t, f x = encodeSS as t := by
  obtain ⟨g, hg, hc⟩ := vertexCoverDec_npHard L hL
  refine ⟨reduceSS ∘ g, hg.comp isPolyTime_reduceSS,
    fun x => (hc x).trans (vertexCoverDec_eq_subsetSumDec_reduceSS _), fun x => ?_⟩
  simp only [Function.comp_apply, reduceSS]
  split
  · split <;> exact ⟨_, _, rfl⟩
  · exact ⟨[], 1, rfl⟩

/-- **No polynomial kernel for U-k-Flow Decomposition unless NP ⊆ coNP/poly.** If the U-k-Flow
Decomposition problem `weightSetKfdParam`, parameterized by the number `k` of paths, has a
polynomial kernel, then NP ⊆ coNP/poly.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Corollary 15. -/
public theorem np_subset_coNPPoly_of_hasPolyKernel_weightSetKfdParam :
    HasPolyKernel weightSetKfdParam → Cslib.Complexity.NP ⊆ coNPPoly
    := by
  rintro ⟨q, K, hk, hcorrect⟩ L hL
  obtain ⟨f, hf, hLf, henc⟩ := encodedReduction hL
  choose as t he using henc
  obtain ⟨p, hp⟩ := hf.length_bound
  let b := q.comp (p + 1)
  let r := 3 * b + 1
  have heval (n : ℕ) : b.eval n = q.eval (p.eval n + 1) := by simp [b, Polynomial.eval_comp]
  have hreval (n : ℕ) : r.eval n = 3 * b.eval n + 1 := by simp [r]
  have hfixed (n : ℕ) := fixedAdvice
    (fun x : Fin n → Bool => as (List.ofFn x)) (fun x => t (List.ofFn x))
    (m := p.eval n) (B := b.eval n)
    (fun x => by simpa only [← he, List.length_ofFn] using hp (List.ofFn x)) K
    (fun u => by rw [heval]; exact hcorrect u (p.eval n + 1))
  choose advice hsize hver using hfixed
  refine ⟨tableLimit p r (Polynomial.X + 1) b, advice, ?_,
    witnessLimit p r, checkInput K f, polyCheckInput hk hf, fun x => ?_⟩
  · intro n
    simpa [tableLimit, width, rowLimit, hreval, r, b, Polynomial.eval_comp] using hsize n
  · have hc := hver x.length x.get
    simp only [List.ofFn_get, ← he, ← hLf] at hc
    change Lᶜ x = true ↔ _
    simpa [checkInput, witnessLimit, width, r, b, Polynomial.eval_comp, Pi.compl_apply] using hc

end WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
