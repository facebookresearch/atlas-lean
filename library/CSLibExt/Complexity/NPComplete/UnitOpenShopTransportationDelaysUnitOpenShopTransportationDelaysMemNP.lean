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

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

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

The verifier reads the raw bit strings with the polynomial-time loops over frames and binary
comparisons of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; the sums are checked with the
SUBSET-SUM verifier (`Cslib.Complexity.Karp.isPolyTime_ssCheck`) on normalized payloads. Every
number in the certificate of a feasible schedule is below `K` or is a job index, so the
certificate has at most `21 (|x| + 1)²` bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays

open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopTransportationDelays
  (UnitFlowShopTransportationDelaysInstance Job delay WellFormed)

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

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

/-! ### The check on raw bit strings -/

/-- `a + b = t` for the values of binary payloads, with the SUBSET-SUM verifier. -/
private def addEq (a b t : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat t) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat b))) [true, true]

/-- `a < b` for the values of binary payloads. -/
private def ltRaw (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- `a = b` for the values of binary payloads. -/
private def eqRaw (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

/-- The fields of a raw row. -/
private def rI (r : List Bool) : List Bool := firstFrame r
private def rS1 (r : List Bool) : List Bool := firstFrame (afterFrame r)
private def rS2 (r : List Bool) : List Bool := firstFrame (afterFrame (afterFrame r))
private def rD (r : List Bool) : List Bool := afterFrame (afterFrame (afterFrame r))

/-- The local conditions on a raw delay `b` and its raw row `r`, with the raw bound `k`. -/
private def localRaw (k b r : List Bool) : Bool :=
  ltRaw (rS1 r) k && ltRaw (rS2 r) k &&
    ((addEq (rS1 r) b (rD r) && ltRaw (rD r) (rS2 r)) ||
      (addEq (rS2 r) b (rD r) && ltRaw (rD r) (rS1 r)))

/-- A raw row is followed by the end marker or by a row with a larger index. -/
private def incRaw (_c r y : List Bool) : Bool :=
  y.isEmpty || decide (decodeNat (rI r) < decodeNat (rI y))

/-- Two raw rows with distinct indices have distinct start times on each machine. -/
private def pairRaw (r r' : List Bool) : Bool :=
  eqRaw (rI r) (rI r') || (!eqRaw (rS1 r) (rS1 r') && !eqRaw (rS2 r) (rS2 r'))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 localRaw (afterFrame x) (firstFrame x) w &&
    (w.isEmpty || all2 incRaw [] w (afterFrame w ++ [false])) &&
    allF (fun W r => allF pairRaw r W) w w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem natOf {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem addEq_eq (a b t : List Bool) :
    addEq a b t = decide (decodeNat a + decodeNat b = decodeNat t) := by
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat t) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat b)) =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat t) := by
    simp [Cslib.Complexity.Karp.encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [addEq, he]
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem row_fields {r : List Bool} {R : Row} (h : bitDecode r = some R) :
    decodeNat (rI r) = R.1 ∧ decodeNat (rS1 r) = R.2.1 ∧ decodeNat (rS2 r) = R.2.2.1 ∧
      decodeNat (rD r) = R.2.2.2 := by
  obtain ⟨a, b, c, d⟩ := R
  obtain ⟨h1, h1'⟩ := decode_pair_fields h
  obtain ⟨h2, h2'⟩ := decode_pair_fields h1'
  obtain ⟨h3, h3'⟩ := decode_pair_fields h2'
  exact ⟨natOf h1, natOf h2, natOf h3, natOf h3'⟩

private theorem ne_nil_of_decode {r : List Bool} {R : Row} (h : bitDecode r = some R) :
    r ≠ [] := by
  obtain ⟨p, q, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  cases p <;> simp [delimit]

private theorem localRaw_eq {k b r : List Bool} {t : ℕ} {R : Row}
    (hb : bitDecode b = some t) (hr : bitDecode r = some R) :
    localRaw k b r = localOk (decodeNat k) t R := by
  obtain ⟨-, f1, f2, f3⟩ := row_fields hr
  simp only [localRaw, localOk, addEq_eq, ltRaw, natOf hb, f1, f2, f3]

private theorem pairRaw_eq {r r' : List Bool} {R R' : Row}
    (hr : bitDecode r = some R) (hr' : bitDecode r' = some R') :
    pairRaw r r' = pairOk R R' := by
  obtain ⟨f0, f1, f2, -⟩ := row_fields hr
  obtain ⟨g0, g1, g2, -⟩ := row_fields hr'
  simp only [pairRaw, pairOk, eqRaw, f0, f1, f2, g0, g1, g2]

private theorem inc_aux (bs : List (List Bool)) (W : Certificate)
    (hf : List.Forall₂ (fun b R => bitDecode (α := Row) b = some R) bs W) :
    ∀ (b : List Bool) (R : Row), bitDecode b = some R →
      ((b :: bs).zip (bs ++ [[]])).all (fun p => incRaw [] p.1 p.2) =
        decide (List.IsChain (· < ·) ((R :: W).map Prod.fst)) := by
  induction hf with
  | nil =>
    intro b R _
    simp [incRaw]
  | @cons b' R' bs' W' hb' _ ih =>
    intro b R hb
    have hne := ne_nil_of_decode hb'
    obtain ⟨f0, -⟩ := row_fields hb
    obtain ⟨g0, -⟩ := row_fields hb'
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, ih b' R' hb']
    simp only [List.map_cons, List.isChain_cons_cons]
    cases b' with
    | nil => exact absurd rfl hne
    | cons c cs => simp [incRaw, f0, g0, Bool.decide_and]

private theorem inc_eq {w : List Bool} {W : Certificate} (hw : bitDecode w = some W) :
    (w.isEmpty || all2 incRaw [] w (afterFrame w ++ [false])) =
      decide (List.IsChain (· < ·) (W.map Prod.fst)) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some W at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have ex : w = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  subst ex
  cases hf with
  | nil => simp
  | @cons b R bs' W' hbR hrest =>
    have hcat : (List.map delimit bs').flatten ++ [false] =
        ((bs' ++ [[]]).map delimit).flatten := by
      simp [delimit]
    have hne : ((List.map delimit (b :: bs')).flatten).isEmpty = false := by
      cases b <;> simp [delimit]
    simp only [List.map_cons, List.flatten_cons] at hne ⊢
    rw [hne, afterFrame_delimit, hcat, ← List.flatten_cons, ← List.map_cons, all2_frames,
      inc_aux bs' W' hrest b R hbR]
    simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : Inst} {W : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) : checkRaw x w = check i W := by
  obtain ⟨ts, K⟩ := i
  obtain ⟨hJ, hK⟩ := decode_pair_fields hx
  simp only [checkRaw, check]
  rw [all2_decode hJ hw (fun b r t R hb hr => localRaw_eq hb hr), inc_eq hw,
    allF_decode hw (fun r R hr => by
      rw [allF_decode hw (fun r' R' hr' => pairRaw_eq hr hr')]),
    natOf hK]

private theorem verify_of_decode {x w : List Bool} {i : Inst} {W : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    verify (x, w) = check i W := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := Inst) x = none) (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyAddEq {a b t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (ht : IsPolyTime t) : IsPolyTime fun s => addEq (a s) (b s) (t s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hX : IsPolyTime fun s => delimit (Cslib.Complexity.FramedCNF.normalizeNat (t s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) :=
    polyPack (ht.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  exact (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hX
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyRI : IsPolyTime rI := polyFirstFrame
private theorem polyRS1 : IsPolyTime rS1 := polyAfterFrame.comp polyFirstFrame
private theorem polyRS2 : IsPolyTime rS2 :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
private theorem polyRD : IsPolyTime rD :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyLocal {k b r : List Bool → List Bool} (hk : IsPolyTime k)
    (hb : IsPolyTime b) (hr : IsPolyTime r) :
    IsPolyTime fun s => localRaw (k s) (b s) (r s) := by
  have hs1 := hr.comp polyRS1
  have hs2 := hr.comp polyRS2
  have hd := hr.comp polyRD
  exact combine Bool.and (combine Bool.and (polyNatLt hs1 hk) (polyNatLt hs2 hk))
    (combine Bool.or (combine Bool.and (polyAddEq hs1 hb hd) (polyNatLt hd hs2))
      (combine Bool.and (polyAddEq hs2 hb hd) (polyNatLt hd hs1)))

private theorem polyPairRaw {r r' : List Bool → List Bool} (hr : IsPolyTime r)
    (hr' : IsPolyTime r') : IsPolyTime fun s => pairRaw (r s) (r' s) :=
  combine Bool.or (polyNatEq (hr.comp polyRI) (hr'.comp polyRI))
    (combine Bool.and (polyNotB (polyNatEq (hr.comp polyRS1) (hr'.comp polyRS1)))
      (polyNotB (polyNatEq (hr.comp polyRS2) (hr'.comp polyRS2))))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLocal : IsPolyTime fun s => localRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyLocal hF (hA.comp hF) (hA.comp hA)
  have hInc : IsPolyTime fun s => incRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or ((hA.comp hA).comp polyIsEmpty)
      (polyNatLt ((hA.comp hF).comp polyRI) ((hA.comp hA).comp polyRI))
  have hPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := polyPairRaw hF hA
  have hRow : IsPolyTime fun s => allF pairRaw (afterFrame s) (firstFrame s) :=
    polyAllF hPair hA hF
  have hJ := hX.comp hF
  have hK := hX.comp hA
  have c1 := polyAll2 hLocal hK hJ hW
  have c2 := combine Bool.or (hW.comp polyIsEmpty)
    (polyAll2 hInc (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hW
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hW.comp hA)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false])))
  have c3 := polyAllF (P := fun W r => allF pairRaw r W) hRow hW hW
  exact combine Bool.and (combine Bool.and c1 c2) c3

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_le_of_decode {x : List Bool} {ts : List ℕ}
    (h : bitDecode (α := List ℕ) x = some ts) : ts.length ≤ x.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some ts at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, ← hf.length_eq]
  clear hb hm hf h
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons]
    omega

private theorem length_encode_row (R : Row) (S : ℕ)
    (h : ∀ v ∈ [R.1, R.2.1, R.2.2.1, R.2.2.2], v.size ≤ S) :
    (bitEncode R).length ≤ 7 * S + 3 := by
  obtain ⟨a, b, c, d⟩ := R
  have ha := h a (by simp)
  have hb := h b (by simp)
  have hc := h c (by simp)
  have hd := h d (by simp)
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode c) ++
    bitEncode d))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_encode_rows (W : Certificate) (B : ℕ)
    (h : ∀ R ∈ W, (bitEncode R).length ≤ B) :
    (bitEncode W).length ≤ W.length * (2 * B + 1) := by
  induction W with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons R W ih =>
    have hR := h R (by simp)
    have hW := ih fun R' hR' => h R' (by simp [hR'])
    change (delimit (bitEncode R) ++ bitEncode W).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_certOf_le {x : List Bool} {ts : List ℕ} {K : ℕ}
    (hx : bitDecode x = some (ts, K)) {σ₁ σ₂ : ℕ → ℕ} (h : NatSched ts K σ₁ σ₂) :
    (bitEncode (certOf ts σ₁ σ₂)).length ≤ 21 * (x.length + 1) ^ 2 := by
  obtain ⟨PJ, PK, rfl, hPJ, hPK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨h₁, -, -, h₄⟩ := h
  have eK := natOf hPK
  set X := (delimit PJ ++ PK).length with hXdef
  have hX : X = 2 * PJ.length + 1 + PK.length := by simp [hXdef]
  have hn : ts.length ≤ X := by
    have := length_le_of_decode hPJ
    omega
  have hKs := size_decodeNat_le PK
  rw [eK] at hKs
  have hKlt : K < 2 ^ (X + 1) :=
    lt_of_lt_of_le (Nat.size_le.mp le_rfl) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hXpow : X < 2 ^ (X + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hrow : ∀ R ∈ certOf ts σ₁ σ₂, (bitEncode R).length ≤ 7 * (X + 1) + 3 := by
    intro R hR
    simp only [certOf, List.mem_map, List.mem_range] at hR
    obtain ⟨a, ha, rfl⟩ := hR
    apply length_encode_row
    have h1 := h₁ a ha
    have h4 := h₄ a ha
    intro v hv
    apply Nat.size_le.mpr
    simp only [rowOf, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · split_ifs <;> omega
  have hlen := length_encode_rows _ _ hrow
  have hc : (certOf ts σ₁ σ₂).length = ts.length := by simp [certOf]
  rw [hc] at hlen
  have hm : ts.length * (2 * (7 * (X + 1) + 3) + 1) ≤ X * (2 * (7 * (X + 1) + 3) + 1) :=
    Nat.mul_le_mul hn le_rfl
  nlinarith

end Helpers

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopTransportationDelays_mem_NP :
    unitOpenShopTransportationDelaysDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := Inst) x with
  | none =>
    simp [unitOpenShopTransportationDelaysDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨ts, K⟩ := i
    simp only [unitOpenShopTransportationDelaysDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, hf⟩
      obtain ⟨σ₁, σ₂, hs⟩ := natSched_of hf
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode (certOf ts σ₁ σ₂), ?_, ?_⟩
      · simpa using length_certOf_le hx hs
      · rw [verify_of_decode hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)]
        exact check_complete hs
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some W =>
        rw [verify_of_decode hx hw] at hv
        exact ⟨trivial, feasible_of (check_sound hv)⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays
