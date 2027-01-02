/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysDefs

import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max` belongs to NP

This module proves `unitOpenShopTransportationDelays_mem_NP`.

The problem is `O2|p_ij=1, l_j|C_max` of W. Yu, *The two-machine flow shop problem with delays
and the one-machine total tardiness problem*, PhD thesis, Technische Universiteit Eindhoven
(1996), Section 3.8. Membership in NP is the standard argument that takes a schedule as the
certificate.

A certificate is a list of rows `(j, σ₁, σ₂, d)`, one per job: the index of the job, the start
times of its operations on `M₁` and `M₂`, and `d`, the start of the operation processed first
plus the delay `t_j` of the job; the operation processed second must start after `d`. The
check asks that

* the rows and the jobs are equally many, and for each job with delay `t` and its row,
  `σ₁ < K`, `σ₂ < K`, and either `σ₁ + t = d < σ₂` or `σ₂ + t = d < σ₁`;
* the indices of the rows strictly increase, so distinct rows have distinct indices;
* any two rows with distinct indices have distinct start times on each machine.

The decoded-input tests pair each delay with its row and compare the start times of all pairs
of rows. Every number in the certificate of a feasible schedule is below `K` or is a job index,
so the certificate has at most `21 (|x| + 1)²` bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays

open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopTransportationDelays
  (UnitFlowShopTransportationDelaysInstance Job delay WellFormed)

open MetaMathlibExt.BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)

section Helpers

/-- The instance type. -/
private abbrev Inst := UnitFlowShopTransportationDelaysInstance

/-- A certificate row `(j, σ₁, σ₂, d)`. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ

/-- The certificate: one row per job. -/
private abbrev Certificate := List Row

/-! ### Schedules indexed by natural numbers -/

/-- Start times `σ₁`, `σ₂` on the job indices `j < n` that form a schedule of makespan at most
`K` for the delays `ts`. -/
private def NatSched (ts : List ℕ) (K : ℕ) (σ₁ σ₂ : ℕ → ℕ) : Prop :=
  (∀ j < ts.length, σ₁ j < K ∧ σ₂ j < K) ∧
    (∀ j < ts.length, ∀ k < ts.length, j ≠ k → σ₁ j ≠ σ₁ k) ∧
    (∀ j < ts.length, ∀ k < ts.length, j ≠ k → σ₂ j ≠ σ₂ k) ∧
    ∀ j < ts.length, σ₁ j + 1 + ts.getD j 0 ≤ σ₂ j ∨ σ₂ j + 1 + ts.getD j 0 ≤ σ₁ j

private theorem delay_eq (ts : List ℕ) (K : ℕ) (j : Job (ts, K)) :
    delay (ts, K) j = ts.getD j 0 := by
  rw [List.getD_eq_getElem ts 0 j.2]
  exact List.get_eq_getElem

private theorem feasible_of {ts : List ℕ} {K : ℕ} {σ₁ σ₂ : ℕ → ℕ}
    (h : NatSched ts K σ₁ σ₂) : UnitOpenShopTransportationDelaysFeasible (ts, K) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun m j => if (m : ℕ) = 0 then σ₁ j else σ₂ j, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro k a b hab
    apply Fin.ext
    by_contra hne
    dsimp only at hab
    by_cases hk : (k : ℕ) = 0
    · simp only [hk, ↓reduceIte] at hab
      exact h₂ _ a.2 _ b.2 hne hab
    · simp only [hk, ↓reduceIte] at hab
      exact h₃ _ a.2 _ b.2 hne hab
  · intro j a b hab
    apply Fin.ext
    have ha := a.2
    have hb := b.2
    have h4 := h₄ j j.2
    dsimp only at hab
    by_cases ha0 : (a : ℕ) = 0 <;> by_cases hb0 : (b : ℕ) = 0
    · omega
    · simp only [ha0, hb0, ↓reduceIte] at hab
      omega
    · simp only [ha0, hb0, ↓reduceIte] at hab
      omega
    · omega
  · intro i j hij
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hij
  · intro j
    rw [delay_eq]
    exact h₄ j j.2
  · intro m j
    have h1 := h₁ j j.2
    dsimp only
    split_ifs <;> omega

private theorem natSched_of {ts : List ℕ} {K : ℕ}
    (h : UnitOpenShopTransportationDelaysFeasible (ts, K)) :
    ∃ σ₁ σ₂ : ℕ → ℕ, NatSched ts K σ₁ σ₂ := by
  obtain ⟨σ, ⟨⟨hm, -, -⟩, hd⟩, hK⟩ := h
  have e : ∀ (m : Fin 2) (j : ℕ) (hj : j < ts.length),
      (if hn : j < ts.length then σ m ⟨j, hn⟩ else 0) = σ m ⟨j, hj⟩ := fun m j hj => by
    simp [hj]
  refine ⟨fun n => if hn : n < ts.length then σ 0 ⟨n, hn⟩ else 0,
    fun n => if hn : n < ts.length then σ 1 ⟨n, hn⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro j hj
    dsimp only
    rw [e 0 j hj, e 1 j hj]
    exact ⟨Nat.lt_of_succ_le (hK 0 ⟨j, hj⟩), Nat.lt_of_succ_le (hK 1 ⟨j, hj⟩)⟩
  · intro j hj k hk hjk
    dsimp only
    rw [e 0 j hj, e 0 k hk]
    intro he
    exact hjk (congrArg Fin.val (hm 0 he))
  · intro j hj k hk hjk
    dsimp only
    rw [e 1 j hj, e 1 k hk]
    intro he
    exact hjk (congrArg Fin.val (hm 1 he))
  · intro j hj
    dsimp only
    rw [e 0 j hj, e 1 j hj]
    have h4 := hd ⟨j, hj⟩
    rw [delay_eq] at h4
    exact h4

/-! ### The check on decoded instances -/

/-- The local conditions on a job with delay `t` and its row, for the bound `K`. -/
private def localOk (K t : ℕ) (R : Row) : Bool :=
  decide (R.2.1 < K) && decide (R.2.2.1 < K) &&
    ((decide (R.2.1 + t = R.2.2.2) && decide (R.2.2.2 < R.2.2.1)) ||
      (decide (R.2.2.1 + t = R.2.2.2) && decide (R.2.2.2 < R.2.1)))

/-- Two rows with distinct indices have distinct start times on each machine. -/
private def pairOk (R R' : Row) : Bool :=
  decide (R.1 = R'.1) || (!decide (R.2.1 = R'.2.1) && !decide (R.2.2.1 = R'.2.2.1))

/-- The check on a decoded instance and certificate. -/
private def check (i : Inst) (W : Certificate) : Bool :=
  (decide (i.1.length = W.length) && (i.1.zip W).all fun p => localOk i.2 p.1 p.2) &&
    decide (List.IsChain (· < ·) (W.map Prod.fst)) &&
    W.all fun R => W.all fun R' => pairOk R R'

/-! ### Soundness and completeness of the check -/

private theorem check_sound {ts : List ℕ} {K : ℕ} {W : Certificate}
    (h : check (ts, K) W = true) :
    NatSched ts K (fun j => (W.getD j default).2.1) (fun j => (W.getD j default).2.2.1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hloc⟩, hch⟩, hpair⟩ := h
  have hpw := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hch)
  have hJ : ∀ j (hj : j < ts.length), localOk K ts[j] (W[j]'(hlen ▸ hj)) = true := by
    intro j hj
    have hm := hloc _ (List.getElem_mem (show j < (ts.zip W).length by
      simp only [List.length_zip]; omega))
    rwa [List.getElem_zip] at hm
  have hidx : ∀ j k (hj : j < ts.length) (hk : k < ts.length), j ≠ k →
      (W[j]'(hlen ▸ hj)).1 ≠ (W[k]'(hlen ▸ hk)).1 := by
    intro j k hj hk hjk
    rcases Nat.lt_or_gt_of_ne hjk with hl | hl
    · have := hpw j k (by simp [← hlen, hj]) (by simp [← hlen, hk]) hl
      simp only [List.getElem_map] at this
      omega
    · have := hpw k j (by simp [← hlen, hk]) (by simp [← hlen, hj]) hl
      simp only [List.getElem_map] at this
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hl := hJ j hj
    dsimp only
    rw [List.getD_eq_getElem _ _ (hlen ▸ hj)]
    simp only [localOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    omega
  · intro j hj k hk hjk
    have hp := hpair _ (List.getElem_mem (hlen ▸ hj)) _ (List.getElem_mem (hlen ▸ hk))
    have hd := hidx j k hj hk hjk
    dsimp only
    rw [List.getD_eq_getElem _ _ (hlen ▸ hj), List.getD_eq_getElem _ _ (hlen ▸ hk)]
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hp
    omega
  · intro j hj k hk hjk
    have hp := hpair _ (List.getElem_mem (hlen ▸ hj)) _ (List.getElem_mem (hlen ▸ hk))
    have hd := hidx j k hj hk hjk
    dsimp only
    rw [List.getD_eq_getElem _ _ (hlen ▸ hj), List.getD_eq_getElem _ _ (hlen ▸ hk)]
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hp
    omega
  · intro j hj
    have hl := hJ j hj
    dsimp only
    rw [List.getD_eq_getElem _ _ (hlen ▸ hj), List.getD_eq_getElem _ _ hj]
    simp only [localOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    omega

/-- The row of job `j` under the start times `σ₁`, `σ₂`. -/
private def rowOf (ts : List ℕ) (σ₁ σ₂ : ℕ → ℕ) (j : ℕ) : Row :=
  (j, σ₁ j, σ₂ j,
    if σ₁ j + ts.getD j 0 < σ₂ j then σ₁ j + ts.getD j 0 else σ₂ j + ts.getD j 0)

/-- The certificate of the start times `σ₁`, `σ₂`. -/
private def certOf (ts : List ℕ) (σ₁ σ₂ : ℕ → ℕ) : Certificate :=
  (List.range ts.length).map (rowOf ts σ₁ σ₂)

private theorem localOk_rowOf {K : ℕ} {ts : List ℕ} {σ₁ σ₂ : ℕ → ℕ} {m : ℕ}
    (h₁ : σ₁ m < K ∧ σ₂ m < K)
    (h₄ : σ₁ m + 1 + ts.getD m 0 ≤ σ₂ m ∨ σ₂ m + 1 + ts.getD m 0 ≤ σ₁ m) :
    localOk K (ts.getD m 0) (rowOf ts σ₁ σ₂ m) = true := by
  unfold rowOf
  split_ifs <;>
  · simp only [localOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_and]
    omega

private theorem pairOk_rowOf {ts : List ℕ} {σ₁ σ₂ : ℕ → ℕ} {a b : ℕ}
    (h₂ : σ₁ a ≠ σ₁ b) (h₃ : σ₂ a ≠ σ₂ b) :
    pairOk (rowOf ts σ₁ σ₂ a) (rowOf ts σ₁ σ₂ b) = true := by
  simp [rowOf, pairOk, h₂, h₃]

private theorem check_complete {ts : List ℕ} {K : ℕ} {σ₁ σ₂ : ℕ → ℕ}
    (h : NatSched ts K σ₁ σ₂) : check (ts, K) (certOf ts σ₁ σ₂) = true := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨by simp [certOf], ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
    have hmj : m < ts.length := by simp [certOf] at hm; omega
    rw [List.getElem_zip]
    have hr : (certOf ts σ₁ σ₂)[m]'(by simp [certOf]; omega) = rowOf ts σ₁ σ₂ m := by
      simp [certOf]
    rw [hr, ← List.getD_eq_getElem ts 0 hmj]
    exact localOk_rowOf (h₁ m hmj) (h₄ m hmj)
  · have hm : (certOf ts σ₁ σ₂).map Prod.fst = List.range ts.length := by
      simp [certOf, rowOf, Function.comp_def]
    rw [hm]
    exact List.isChain_iff_pairwise.mpr List.pairwise_lt_range
  · intro R hR R' hR'
    simp only [certOf, List.mem_map, List.mem_range] at hR hR'
    obtain ⟨a, ha, rfl⟩ := hR
    obtain ⟨b, hb, rfl⟩ := hR'
    by_cases hab : a = b
    · subst hab
      simp [pairOk]
    · exact pairOk_rowOf (h₂ a ha b hb hab) (h₃ a ha b hb hab)

/-! ### Polynomial-time checks on the decoded schedule -/

private theorem checkPoly : Checks (fun z : Inst × Certificate => check z.1 z.2 = true) := by
  have h := Reads.self (α := Inst × Certificate)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine Checks.and (Checks.and ?_ ?_) ?_
  · have jobs : Checks (fun z : Inst × Certificate =>
        List.Forall₂ (fun t r => localOk z.1.2 t r = true) z.1.1 z.2) := by
      refine BusRouting.Reads.zip h.fst.fst h.snd (p := fun z t r => localOk z.1.2 t r = true) ?_
      have row := (Reads.self (α := (Inst × Certificate) × ℕ × Row)).snd
      have start := row.snd.snd.fst
      have other := row.snd.snd.snd.fst
      have d := row.snd.snd.snd.snd
      simp only [localOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ((Checks.lt start h.fst.snd.lift).and (Checks.lt other h.fst.snd.lift)).and
        (((Checks.eq (Decoded.Reads.add start row.fst) d).and (Checks.lt d other)).or
          ((Checks.eq (Decoded.Reads.add other row.fst) d).and (Checks.lt d start)))
    simpa only [List.forall₂_iff_zip, Prod.forall] using jobs
  · simp only [List.isChain_iff_pairwise, List.pairwise_map]
    exact MinimumSpanningTreeDeletingKEdges.Reads.pairwise (s := fun a b => a.1 < b.1) h.snd
      (Checks.lt Reads.self.fst.fst Reads.self.snd.fst)
  · apply Checks.all h.snd
    apply Checks.all h.snd.lift
    have rows := Reads.self (α := ((Inst × Certificate) × Row) × Row)
    have a := rows.fst.snd
    have b := rows.snd
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact (Checks.eq a.fst b.fst).or ((Checks.eq a.snd.fst b.snd.fst).not.and
      (Checks.eq a.snd.snd.fst b.snd.snd.fst).not)

/-! ### The certificate is short -/

private theorem length_certOf_le {x : List Bool} {ts : List ℕ} {K : ℕ}
    (hx : bitDecode x = some (ts, K)) {σ₁ σ₂ : ℕ → ℕ} (h : NatSched ts K σ₁ σ₂) :
    (bitEncode (certOf ts σ₁ σ₂)).length ≤ 21 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hx
  have hraw := MinimumEquivalentDigraph.size_decodeNat_le (afterFrame x)
  rw [Option.some.inj (decode_pair_fields hx).2] at hraw
  have hK := hraw.trans (Nat.add_le_add_right (length_afterFrame_le x) 1)
  have hrow : ∀ R ∈ certOf ts σ₁ σ₂, (bitEncode R).length ≤ 7 * (x.length + 1) + 3 := by
    intro R hR
    simp only [certOf, List.mem_map, List.mem_range] at hR
    obtain ⟨j, hj, rfl⟩ := hR
    have hs := h.1 j hj
    have hd := h.2.2.2 j hj
    have hsum : (rowOf ts σ₁ σ₂ j).2.2.2 < K := by
      simp only [rowOf]
      split <;> omega
    have := size_le_self j
    have := Nat.size_le_size hs.1.le
    have := Nat.size_le_size hs.2.le
    have hsize := Nat.size_le_size hsum.le
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, rowOf] at hsize ⊢
    omega
  have hlen := length_bitEncode_list_le hrow
  simp only [certOf, List.length_map, List.length_range] at hlen ⊢
  exact hlen.trans ((Nat.mul_le_mul_right _ hn).trans (by nlinarith))

end Helpers

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopTransportationDelays_mem_NP :
    unitOpenShopTransportationDelaysDec ∈ Cslib.Complexity.NP
    := by
  have hn := polyDecodable_nat
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list hn) hn
  have hc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn)))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ UnitOpenShopTransportationDelaysFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 21 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun i _ h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [unitOpenShopTransportationDelaysDec, hx]
  · exact ⟨trivial, feasible_of (check_sound h)⟩
  · obtain ⟨σ₁, σ₂, hs⟩ := natSched_of h.2
    exact ⟨certOf i.1 σ₁ σ₂, check_complete hs, by simpa using length_certOf_le hx hs⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays
