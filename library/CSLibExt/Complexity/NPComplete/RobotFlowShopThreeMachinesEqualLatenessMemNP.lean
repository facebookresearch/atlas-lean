/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS `F3;R1|p_ij=p;t_ik|L_max` belongs to NP

A certificate for an instance `(jobs, p, (y⁺, y⁻))` with `n` jobs is a list of `n` entries, one
per job in input order. Each entry records a strictly increasing job tag `idx`, the five
start/completion pairs `(a, a')`, `(b, b')`, `(c, c')`, `(e, e')`, `(f, f')` of the job's three
machine operations and two robot transports, and the pair `(lhs, rhs)` of the two sides of the
lateness inequality `f + p + y⁻ ≤ d + y⁺`.

The check `check i C` asks that the instance is well formed (`0 < p` and `jobs ≠ []`), that `C` has
one entry per job, that each entry's seven sums hold (`a + p = a'`, `b + t₁ = b'`, `c + p = c'`,
`e + t₂ = e'`, `f + p = f'`, `f' + y⁻ = lhs`, `d + y⁺ = rhs`) and its five ordering inequalities
hold (`a' ≤ b`, `b' ≤ c`, `c' ≤ e`, `e' ≤ f`, `lhs ≤ rhs`), that the job tags strictly increase
along `C`, and that for every pair of entries `(u, v)` the first transport of `u` and the second
transport of `v` occupy disjoint intervals and, whenever `u` and `v` have distinct tags, all three
machines and both transport kinds occupy pairwise disjoint intervals.

Every start and completion time in any feasible schedule is bounded above by `d_j + y⁺`, so the
certificate built from a feasible schedule has bit length at most `175 (|x| + 1)²` on any raw
bitstring `x` decoding to the instance (including non-canonical binary natural payloads).

The construction and proofs are derived here from the definitions of
`CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessDefs`, adapting the binary
addition check via `Cslib.Complexity.Karp.SSVerify.ssCheck` from
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  every well-formed feasible instance passes the certificate built from its schedule
  (`certificateOf`).
* `length_certificateOf_le`: the certificate built from a feasible schedule has at most
  `175 (|x| + 1)²` bits on any encoding `x` of the instance.
* `verify`: the verifier on bit strings, composed from
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` and `Cslib.Complexity.Karp.isPolyTime_ssCheck`
  (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `robotFlowShopThreeMachinesEqualLateness_mem_NP`: membership in `Cslib.Complexity.NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open RobotFlowShopThreeMachinesEqualReleaseMakespan (IsEqualRobotSchedule)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- A half-open time interval `[s, e)` stored as `(s, e)`. -/
private abbrev Interval := ℕ × ℕ

/-- One certificate entry per job: a tag `idx`, the five operation and transport intervals
`(a, a')`, `(b, b')`, `(c, c')`, `(e, e')`, `(f, f')`, and the two lateness sums
`(f' + y⁻, d + y⁺)`. -/
private abbrev Entry :=
  ℕ × Interval × Interval × Interval × Interval × Interval × Interval

/-- The certificate: one entry per job. -/
private abbrev Certificate := List Entry

/-- Two intervals `(s₁, e₁)` and `(s₂, e₂)` with `s₁ ≤ e₁` and `s₂ ≤ e₂` are disjoint: either one
is empty, or one ends before or at the other's start. -/
private def disjointInterval (u v : Interval) : Bool :=
  decide (u.1 = u.2) || decide (v.1 = v.2) || decide (u.2 ≤ v.1) || decide (v.2 ≤ u.1)

private theorem disjointInterval_iff {s₁ e₁ s₂ e₂ : ℕ} (h₁ : s₁ ≤ e₁) (h₂ : s₂ ≤ e₂) :
    disjointInterval (s₁, e₁) (s₂, e₂) = true ↔
      Disjoint (Finset.Ico s₁ e₁) (Finset.Ico s₂ e₂) := by
  simp only [disjointInterval, Bool.or_eq_true, decide_eq_true_eq, Finset.disjoint_left,
    Finset.mem_Ico]
  constructor
  · rintro (((rfl | rfl) | h) | h) k hk₁ hk₂ <;> omega
  · intro h
    by_cases h1 : s₁ = e₁
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : s₂ = e₂
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : e₁ ≤ s₂
        · exact Or.inl (Or.inr h3)
        · by_cases h4 : e₂ ≤ s₁
          · exact Or.inr h4
          · exact (h (a := max s₁ s₂) (by omega) (by omega)).elim

/-- Single-job arithmetic, precedence and lateness checks for one job `(t₁, t₂, d)` and its
certificate entry. -/
private def jobEntryOk (p yp ym : ℕ) (job : ℕ × ℕ × ℕ) (ent : Entry) : Bool :=
  let (t₁, t₂, d) := job
  let (_, (a, a'), (b, b'), (c, c'), (e, e'), (f, f'), (lhs, rhs)) := ent
  decide (a + p = a') && decide (b + t₁ = b') && decide (c + p = c') &&
    decide (e + t₂ = e') && decide (f + p = f') && decide (f' + ym = lhs) &&
    decide (d + yp = rhs) &&
    decide (a' ≤ b) && decide (b' ≤ c) && decide (c' ≤ e) && decide (e' ≤ f) &&
    decide (lhs ≤ rhs)

/-- Pairwise interval disjointness between two certificate entries `u` and `v`. -/
private def pairOk (u v : Entry) : Bool :=
  disjointInterval u.2.2.1 v.2.2.2.2.1 &&
    (decide (u.1 = v.1) ||
      (disjointInterval u.2.1 v.2.1 &&
        disjointInterval u.2.2.2.1 v.2.2.2.1 &&
        disjointInterval u.2.2.2.2.2.1 v.2.2.2.2.2.1 &&
        disjointInterval u.2.2.1 v.2.2.1 &&
        disjointInterval u.2.2.2.2.1 v.2.2.2.2.1))

/-- The check of a certificate against a decoded instance. -/
private def check (i : RobotFlowShopThreeMachinesEqualLatenessInstance) (C : Certificate) : Bool :=
  decide (0 < i.2.1) && decide (i.1 ≠ []) &&
    (decide (i.1.length = C.length) &&
      (i.1.zip C).all fun q => jobEntryOk i.2.1 i.2.2.1 i.2.2.2 q.1 q.2) &&
    decide (C.IsChain fun u v => u.1 < v.1) &&
    C.all fun u => C.all fun v => pairOk u v

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : RobotFlowShopThreeMachinesEqualLatenessInstance} {C : Certificate}
    (h : check i C = true) :
    WellFormed i ∧ RobotFlowShopThreeMachinesEqualLatenessFeasible i := by
  obtain ⟨jobs, p, yp, ym⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hp, hne⟩, hlen, hzip⟩, hchain⟩, hpair⟩ := h
  have hjC : ∀ j : Job (jobs, p, yp, ym), j.val < C.length := fun j => by
    have : j.val < jobs.length := j.isLt
    omega
  let ent (j : Job (jobs, p, yp, ym)) : Entry := C[j.val]'(hjC j)
  let a (j : Job (jobs, p, yp, ym)) : ℕ := (ent j).2.1.1
  let b (j : Job (jobs, p, yp, ym)) : ℕ := (ent j).2.2.1.1
  let c (j : Job (jobs, p, yp, ym)) : ℕ := (ent j).2.2.2.1.1
  let e (j : Job (jobs, p, yp, ym)) : ℕ := (ent j).2.2.2.2.1.1
  let f (j : Job (jobs, p, yp, ym)) : ℕ := (ent j).2.2.2.2.2.1.1
  have hjok : ∀ j : Job (jobs, p, yp, ym),
      a j + p = (ent j).2.1.2 ∧
      b j + firstTransport (jobs, p, yp, ym) j = (ent j).2.2.1.2 ∧
      c j + p = (ent j).2.2.2.1.2 ∧
      e j + secondTransport (jobs, p, yp, ym) j = (ent j).2.2.2.2.1.2 ∧
      f j + p = (ent j).2.2.2.2.2.1.2 ∧
      (ent j).2.2.2.2.2.1.2 + ym = (ent j).2.2.2.2.2.2.1 ∧
      dueDate (jobs, p, yp, ym) j + yp = (ent j).2.2.2.2.2.2.2 ∧
      (ent j).2.1.2 ≤ b j ∧ (ent j).2.2.1.2 ≤ c j ∧
      (ent j).2.2.2.1.2 ≤ e j ∧ (ent j).2.2.2.2.1.2 ≤ f j ∧
      (ent j).2.2.2.2.2.2.1 ≤ (ent j).2.2.2.2.2.2.2 := by
    intro j
    have hz : j.val < (jobs.zip C).length := by simp [hlen, hjC j]
    have hmem : (jobs[j.val]'j.isLt, C[j.val]'(hjC j)) ∈ jobs.zip C := by
      have := List.getElem_mem hz
      rwa [List.getElem_zip] at this
    have hok := hzip _ hmem
    simp only [jobEntryOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hok
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hne_tag : ∀ j j' : Job (jobs, p, yp, ym), j ≠ j' → (ent j).1 ≠ (ent j').1 := by
    have : Trans (fun u v : Entry => u.1 < v.1) (fun u v : Entry => u.1 < v.1)
        (fun u v : Entry => u.1 < v.1) := ⟨fun h1 h2 => Nat.lt_trans h1 h2⟩
    have hpw := List.pairwise_iff_getElem.mp hchain.pairwise
    intro j j' hjj'
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjj') with hlt | hlt
    · exact Nat.ne_of_lt (hpw j.val j'.val (hjC j) (hjC j') hlt)
    · exact Nat.ne_of_gt (hpw j'.val j.val (hjC j') (hjC j) hlt)
  have hpairAt : ∀ j j' : Job (jobs, p, yp, ym), pairOk (ent j) (ent j') = true := fun j j' =>
    hpair _ (List.getElem_mem (hjC j)) _ (List.getElem_mem (hjC j'))
  refine ⟨⟨hp, hne⟩, a, b, c, e, f, ?_, fun j => ?_⟩
  · refine ⟨fun j => ?_, fun j j' hjj' => ?_, fun j j' hjj' => ?_, fun j j' hjj' => ?_,
      fun j j' hjj' => ?_, fun j j' hjj' => ?_, fun j j' => ?_⟩
    · obtain ⟨h1, h2, h3, h4, -, -, -, h8, h9, h10, h11, -⟩ := hjok j
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have hpj := hpairAt j j'
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        hne_tag j j' hjj', false_or] at hpj
      have h1 := (hjok j).1
      have h1' := (hjok j').1
      have hd := (disjointInterval_iff (s₁ := a j) (e₁ := (ent j).2.1.2)
        (s₂ := a j') (e₂ := (ent j').2.1.2) (by omega) (by omega)).mp hpj.2.1.1.1.1
      rwa [← h1, ← h1'] at hd
    · have hpj := hpairAt j j'
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        hne_tag j j' hjj', false_or] at hpj
      have h3 := (hjok j).2.2.1
      have h3' := (hjok j').2.2.1
      have hd := (disjointInterval_iff (s₁ := c j) (e₁ := (ent j).2.2.2.1.2)
        (s₂ := c j') (e₂ := (ent j').2.2.2.1.2) (by omega) (by omega)).mp hpj.2.1.1.1.2
      rwa [← h3, ← h3'] at hd
    · have hpj := hpairAt j j'
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        hne_tag j j' hjj', false_or] at hpj
      have h5 := (hjok j).2.2.2.2.1
      have h5' := (hjok j').2.2.2.2.1
      have hd := (disjointInterval_iff (s₁ := f j) (e₁ := (ent j).2.2.2.2.2.1.2)
        (s₂ := f j') (e₂ := (ent j').2.2.2.2.2.1.2) (by omega) (by omega)).mp hpj.2.1.1.2
      rwa [← h5, ← h5'] at hd
    · have hpj := hpairAt j j'
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        hne_tag j j' hjj', false_or] at hpj
      have h2 := (hjok j).2.1
      have h2' := (hjok j').2.1
      have hd := (disjointInterval_iff (s₁ := b j) (e₁ := (ent j).2.2.1.2)
        (s₂ := b j') (e₂ := (ent j').2.2.1.2) (by omega) (by omega)).mp hpj.2.1.2
      rwa [← h2, ← h2'] at hd
    · have hpj := hpairAt j j'
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        hne_tag j j' hjj', false_or] at hpj
      have h4 := (hjok j).2.2.2.1
      have h4' := (hjok j').2.2.2.1
      have hd := (disjointInterval_iff (s₁ := e j) (e₁ := (ent j).2.2.2.2.1.2)
        (s₂ := e j') (e₂ := (ent j').2.2.2.2.1.2) (by omega) (by omega)).mp hpj.2.2
      rwa [← h4, ← h4'] at hd
    · have hpj := hpairAt j j'
      simp only [pairOk, Bool.and_eq_true] at hpj
      have h2 := (hjok j).2.1
      have h4' := (hjok j').2.2.2.1
      have hd := (disjointInterval_iff (s₁ := b j) (e₁ := (ent j).2.2.1.2)
        (s₂ := e j') (e₂ := (ent j').2.2.2.2.1.2) (by omega) (by omega)).mp hpj.1
      rwa [← h2, ← h4'] at hd
  · obtain ⟨-, -, -, -, h5, h6, h7, -, -, -, -, h12⟩ := hjok j
    dsimp only
    omega

/-- The certificate built from a feasible schedule. -/
private def certificateOf (i : RobotFlowShopThreeMachinesEqualLatenessInstance)
    (a b c e f : Job i → ℕ) : Certificate :=
  List.ofFn fun j : Job i =>
    (j.val,
      (a j, a j + i.2.1),
      (b j, b j + firstTransport i j),
      (c j, c j + i.2.1),
      (e j, e j + secondTransport i j),
      (f j, f j + i.2.1),
      (f j + i.2.1 + i.2.2.2, dueDate i j + i.2.2.1))

/-- **Completeness.** A well-formed feasible instance passes the certificate built from its
schedule. -/
private theorem check_complete {i : RobotFlowShopThreeMachinesEqualLatenessInstance}
    {a b c e f : Job i → ℕ} (hw : WellFormed i)
    (hsched : IsEqualRobotSchedule i.2.1 (firstTransport i) (secondTransport i) a b c e f)
    (hlat : ∀ j, f j + i.2.1 + i.2.2.2 ≤ dueDate i j + i.2.2.1) :
    check i (certificateOf i a b c e f) = true := by
  obtain ⟨hord, hM1, hM2, hM3, hR1, hR2, hR12⟩ := hsched
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hw, by simp [certificateOf], fun q hq => ?_⟩, ?_⟩, fun u hu v hv => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_zip, certificateOf, List.length_ofFn, min_self] at hk
    let j : Job i := ⟨k, hk⟩
    have hq' : (i.1.zip (certificateOf i a b c e f))[k]'(by simp [certificateOf, hk]) =
        (i.1.get j,
          (j.val,
            (a j, a j + i.2.1),
            (b j, b j + firstTransport i j),
            (c j, c j + i.2.1),
            (e j, e j + secondTransport i j),
            (f j, f j + i.2.1),
            (f j + i.2.1 + i.2.2.2, dueDate i j + i.2.2.1))) := by
      simp [certificateOf, j]
    rw [hq']
    obtain ⟨h1, h2, h3, h4⟩ := hord j
    have hl := hlat j
    simp only [firstTransport, secondTransport, dueDate, List.get_eq_getElem] at h2 h4 hl
    simp [jobEntryOk, firstTransport, secondTransport, dueDate, h1, h2, h3, h4, hl]
  · rw [List.isChain_iff_getElem]
    intro k hk
    simp only [certificateOf, List.length_ofFn] at hk
    simp [certificateOf]
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hv
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨(disjointInterval_iff (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mpr (hR12 j j'),
      ?_⟩
    by_cases hjj' : j = j'
    · exact Or.inl (congrArg Fin.val hjj')
    · exact Or.inr ⟨⟨⟨⟨
        (disjointInterval_iff (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mpr (hM1 j j' hjj'),
        (disjointInterval_iff (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mpr (hM2 j j' hjj')⟩,
        (disjointInterval_iff (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mpr (hM3 j j' hjj')⟩,
        (disjointInterval_iff (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mpr (hR1 j j' hjj')⟩,
        (disjointInterval_iff (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mpr (hR2 j j' hjj')⟩

/-! ### Testing `a + b = c` with the SUBSET-SUM verifier -/

/-- The SUBSET-SUM instance with the numbers of the payloads `a` and `b` and the target of `c`. -/
private def sumInstance (a b c : List Bool) : List Bool :=
  delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat b))

private theorem ssCheck_sumInstance (a b c : List Bool) :
    Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance a b c) [true, true] =
      decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : sumInstance a b c =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [sumInstance, Cslib.Complexity.Karp.encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

/-- **Testing a sum of binary naturals is polynomial-time**, using the SUBSET-SUM verifier with the
full two-bit mask. -/
private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => sumInstance (a s) (b s) (c s) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hs
    (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hfun : (fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s))) =
      fun s => Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance (a s) (b s) (c s))
        [true, true] := funext fun s => (ssCheck_sumInstance _ _ _).symm
  rw [hfun]
  exact h

/-! ### The check on raw bit strings -/

private def fA (u : List Bool) : List Bool := firstFrame (afterFrame u)
private def fB (u : List Bool) : List Bool := firstFrame (afterFrame (afterFrame u))
private def fC (u : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame u)))
private def fE (u : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame u))))
private def fF (u : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame u)))))
private def fLR (u : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame u)))))

private def leRaw (a b : List Bool) : Bool := !decide (decodeNat b < decodeNat a)

private def addEqRaw (a b c : List Bool) : Bool :=
  decide (decodeNat a + decodeNat b = decodeNat c)

private def disjointRaw (u v : List Bool) : Bool :=
  decide (decodeNat (firstFrame u) = decodeNat (afterFrame u)) ||
    decide (decodeNat (firstFrame v) = decodeNat (afterFrame v)) ||
    leRaw (afterFrame u) (firstFrame v) ||
    leRaw (afterFrame v) (firstFrame u)

private def jobEntryRaw (ctx jb ent : List Bool) : Bool :=
  let p := firstFrame ctx
  let yp := firstFrame (afterFrame ctx)
  let ym := afterFrame (afterFrame ctx)
  let t₁ := firstFrame jb
  let t₂ := firstFrame (afterFrame jb)
  let d := afterFrame (afterFrame jb)
  let a := firstFrame (fA ent); let a' := afterFrame (fA ent)
  let b := firstFrame (fB ent); let b' := afterFrame (fB ent)
  let c := firstFrame (fC ent); let c' := afterFrame (fC ent)
  let e := firstFrame (fE ent); let e' := afterFrame (fE ent)
  let f := firstFrame (fF ent); let f' := afterFrame (fF ent)
  let lhs := firstFrame (fLR ent); let rhs := afterFrame (fLR ent)
  addEqRaw a p a' && addEqRaw b t₁ b' && addEqRaw c p c' && addEqRaw e t₂ e' &&
    addEqRaw f p f' && addEqRaw f' ym lhs && addEqRaw d yp rhs &&
    leRaw a' b && leRaw b' c && leRaw c' e && leRaw e' f && leRaw lhs rhs

private def pairOkRaw (u v : List Bool) : Bool :=
  disjointRaw (fB u) (fE v) &&
    (decide (decodeNat (firstFrame u) = decodeNat (firstFrame v)) ||
      (disjointRaw (fA u) (fA v) &&
        disjointRaw (fC u) (fC v) &&
        disjointRaw (fF u) (fF v) &&
        disjointRaw (fB u) (fB v) &&
        disjointRaw (fE u) (fE v)))

private def incStepRaw (_c p q : List Bool) : Bool :=
  p.isEmpty || q.isEmpty || decide (decodeNat (firstFrame p) < decodeNat (firstFrame q))

private def checkRaw (x w : List Bool) : Bool :=
  !(firstFrame (afterFrame x)).isEmpty && !(firstFrame x).isEmpty &&
    all2 jobEntryRaw (afterFrame x) (firstFrame x) w &&
    all2 incStepRaw [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun W u => allF pairOkRaw u W) w w

/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := RobotFlowShopThreeMachinesEqualLatenessInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem notEmpty_nat (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have hpos : 0 < decodeNat (b :: p) :=
      Nat.pos_of_ne_zero fun h0 => by simp [decodeNat_eq_zero_iff] at h0
    simp [hpos]

private theorem notEmpty_list {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) : (!x.isEmpty) = decide (as ≠ []) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases bs with
  | nil =>
    cases hf
    rfl
  | cons b bs =>
    cases hf
    simp only [List.map_cons, List.flatten_cons]
    cases b <;> simp [delimit]

private theorem disjointRaw_eq {u v : List Bool} {iu iv : Interval}
    (hu : bitDecode u = some iu) (hv : bitDecode v = some iv) :
    disjointRaw u v = disjointInterval iu iv := by
  obtain ⟨hu₁, hu₂⟩ := decode_pair_fields hu
  obtain ⟨hv₁, hv₂⟩ := decode_pair_fields hv
  simp only [disjointRaw, disjointInterval, leRaw, Option.some.inj hu₁, Option.some.inj hu₂,
    Option.some.inj hv₁, Option.some.inj hv₂, ← decide_not, Nat.not_lt]

private theorem jobEntryRaw_eq {ctx jb ent : List Bool} {p yp ym : ℕ}
    {job : ℕ × ℕ × ℕ} {E : Entry}
    (hctx : bitDecode (α := ℕ × (ℕ × ℕ)) ctx = some (p, yp, ym))
    (hjb : bitDecode (α := ℕ × ℕ × ℕ) jb = some job)
    (hent : bitDecode (α := Entry) ent = some E) :
    jobEntryRaw ctx jb ent = jobEntryOk p yp ym job E := by
  obtain ⟨t₁, t₂, d⟩ := job
  obtain ⟨idx, ⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, ⟨e, e'⟩, ⟨f, f'⟩, ⟨lhs, rhs⟩⟩ := E
  obtain ⟨hp, hy⟩ := decode_pair_fields hctx
  obtain ⟨hyp, hym⟩ := decode_pair_fields hy
  obtain ⟨ht₁, hjb₁⟩ := decode_pair_fields hjb
  obtain ⟨ht₂, hd⟩ := decode_pair_fields hjb₁
  obtain ⟨-, hr₁⟩ := decode_pair_fields hent
  obtain ⟨hA, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hB, hr₃⟩ := decode_pair_fields hr₂
  obtain ⟨hC, hr₄⟩ := decode_pair_fields hr₃
  obtain ⟨hE, hr₅⟩ := decode_pair_fields hr₄
  obtain ⟨hF, hLR⟩ := decode_pair_fields hr₅
  obtain ⟨ha, ha'⟩ := decode_pair_fields hA
  obtain ⟨hb, hb'⟩ := decode_pair_fields hB
  obtain ⟨hc, hc'⟩ := decode_pair_fields hC
  obtain ⟨he, he'⟩ := decode_pair_fields hE
  obtain ⟨hf, hf'⟩ := decode_pair_fields hF
  obtain ⟨hlhs, hrhs⟩ := decode_pair_fields hLR
  simp only [jobEntryRaw, jobEntryOk, fA, fB, fC, fE, fF, fLR, addEqRaw, leRaw,
    Option.some.inj hp, Option.some.inj hyp, Option.some.inj hym,
    Option.some.inj ht₁, Option.some.inj ht₂, Option.some.inj hd,
    Option.some.inj ha, Option.some.inj ha', Option.some.inj hb, Option.some.inj hb',
    Option.some.inj hc, Option.some.inj hc', Option.some.inj he, Option.some.inj he',
    Option.some.inj hf, Option.some.inj hf', Option.some.inj hlhs, Option.some.inj hrhs,
    ← decide_not, Nat.not_lt]

private theorem pairOkRaw_eq {u v : List Bool} {eu ev : Entry}
    (hu : bitDecode u = some eu) (hv : bitDecode v = some ev) :
    pairOkRaw u v = pairOk eu ev := by
  obtain ⟨huIdx, hu₁⟩ := decode_pair_fields hu
  obtain ⟨huA, hu₂⟩ := decode_pair_fields hu₁
  obtain ⟨huB, hu₃⟩ := decode_pair_fields hu₂
  obtain ⟨huC, hu₄⟩ := decode_pair_fields hu₃
  obtain ⟨huE, hu₅⟩ := decode_pair_fields hu₄
  obtain ⟨huF, -⟩ := decode_pair_fields hu₅
  obtain ⟨hvIdx, hv₁⟩ := decode_pair_fields hv
  obtain ⟨hvA, hv₂⟩ := decode_pair_fields hv₁
  obtain ⟨hvB, hv₃⟩ := decode_pair_fields hv₂
  obtain ⟨hvC, hv₄⟩ := decode_pair_fields hv₃
  obtain ⟨hvE, hv₅⟩ := decode_pair_fields hv₄
  obtain ⟨hvF, -⟩ := decode_pair_fields hv₅
  simp only [pairOkRaw, pairOk, fA, fB, fC, fE, fF,
    Option.some.inj huIdx, Option.some.inj hvIdx,
    disjointRaw_eq huB hvE, disjointRaw_eq huA hvA, disjointRaw_eq huC hvC,
    disjointRaw_eq huF hvF, disjointRaw_eq huB hvB, disjointRaw_eq huE hvE]

private theorem ne_nil_of_decode_entry {p : List Bool} {e : Entry}
    (h : bitDecode (α := Entry) p = some e) : p ≠ [] := by
  rintro rfl
  have h0 : bitDecode (α := Entry) [] = none := rfl
  rw [h0] at h
  cases h

private theorem zip_incStep_eq_isChain : ∀ {b : List Bool} {e : Entry} {bs : List (List Bool)}
    {C : Certificate}, bitDecode b = some e →
      List.Forall₂ (fun x y => bitDecode (α := Entry) x = some y) bs C →
      ((b :: bs).zip (bs ++ [[]])).all (fun pq => incStepRaw [] pq.1 pq.2) =
        decide ((e :: C).IsChain fun u v => u.1 < v.1)
  | _, _, [], [], _, _ => by
    simp [incStepRaw]
  | b, e, b' :: bs, e' :: C, hb, List.Forall₂.cons hb' hbs => by
    have hb'' : bitDecode (α := Entry) b' = some e' := hb'
    have hne : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_entry hb)
    have hne' : b'.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_entry hb'')
    obtain ⟨heIdx, -⟩ := decode_pair_fields hb
    obtain ⟨he'Idx, -⟩ := decode_pair_fields hb''
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons]
    rw [zip_incStep_eq_isChain hb'' hbs, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons, incStepRaw, hne, hne',
      Bool.false_or, Option.some.inj heIdx, Option.some.inj he'Idx]

private theorem chainRaw_eq {w : List Bool} {C : Certificate} (hw : bitDecode w = some C) :
    all2 incStepRaw [] (delimit [] ++ w) (w ++ delimit []) =
      decide (C.IsChain fun u v => u.1 < v.1) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have h₁ : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := by simp
  have h₂ : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by simp
  rw [h₁, h₂, all2_frames]
  simp only [List.length_cons, List.length_append, List.length_nil, decide_true, Bool.true_and]
  cases hf with
  | nil => simp [incStepRaw]
  | cons hb' hbs =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, incStepRaw, List.isEmpty_nil,
      Bool.true_or, Bool.true_and]
    exact zip_incStep_eq_isChain hb' hbs

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool}
    {i : RobotFlowShopThreeMachinesEqualLatenessInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨jobs, p, yp, ym⟩ := i
  obtain ⟨hjobs, hctx⟩ := decode_pair_fields hx
  obtain ⟨hp, -⟩ := decode_pair_fields hctx
  simp only [checkRaw, check, notEmpty_nat, Option.some.inj hp, notEmpty_list hjobs, chainRaw_eq hw]
  rw [all2_decode hjobs hw (fun jb ent j E hjb hent => jobEntryRaw_eq hctx hjb hent),
    allF_decode hw (fun u eu hu => by rw [allF_decode hw (fun v ev hv => pairOkRaw_eq hu hv)])]

private theorem verify_of_decode {x w : List Bool}
    {i : RobotFlowShopThreeMachinesEqualLatenessInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := RobotFlowShopThreeMachinesEqualLatenessInstance) x = none)
    (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => leRaw (a s) (b s) :=
  polyNotB (polyNatLt hb ha)

private theorem polyDisjoint {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => disjointRaw (u s) (v s) :=
  combine Bool.or
    (combine Bool.or
      (combine Bool.or
        (polyNatEq (hu.comp polyFirstFrame) (hu.comp polyAfterFrame))
        (polyNatEq (hv.comp polyFirstFrame) (hv.comp polyAfterFrame)))
      (polyLe (hu.comp polyAfterFrame) (hv.comp polyFirstFrame)))
    (polyLe (hv.comp polyAfterFrame) (hu.comp polyFirstFrame))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyIsEmpty
  have hnil := polyConst []
  have hfA : IsPolyTime fA := hA.comp hF
  have hfB : IsPolyTime fB := (hA.comp hA).comp hF
  have hfC : IsPolyTime fC := ((hA.comp hA).comp hA).comp hF
  have hfE : IsPolyTime fE := (((hA.comp hA).comp hA).comp hA).comp hF
  have hfF : IsPolyTime fF := ((((hA.comp hA).comp hA).comp hA).comp hA).comp hF
  have hfLR : IsPolyTime fLR := ((((hA.comp hA).comp hA).comp hA).comp hA).comp hA
  -- Single-job check on `delimit ctx ++ delimit jb ++ ent`.
  have hctx := hF
  have hjb := hA.comp hF
  have hent := hA.comp hA
  have hp := hctx.comp hF
  have hyp := (hctx.comp hA).comp hF
  have hym := (hctx.comp hA).comp hA
  have ht₁ := hjb.comp hF
  have ht₂ := (hjb.comp hA).comp hF
  have hd := (hjb.comp hA).comp hA
  have ha := (hent.comp hfA).comp hF; have ha' := (hent.comp hfA).comp hA
  have hb := (hent.comp hfB).comp hF; have hb' := (hent.comp hfB).comp hA
  have hc := (hent.comp hfC).comp hF; have hc' := (hent.comp hfC).comp hA
  have he := (hent.comp hfE).comp hF; have he' := (hent.comp hfE).comp hA
  have hf := (hent.comp hfF).comp hF; have hf' := (hent.comp hfF).comp hA
  have hlhs := (hent.comp hfLR).comp hF; have hrhs := (hent.comp hfLR).comp hA
  have hJobEntry : IsPolyTime fun s => jobEntryRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and
        (polyAddEq ha hp ha') (polyAddEq hb ht₁ hb')) (polyAddEq hc hp hc'))
        (polyAddEq he ht₂ he')) (polyAddEq hf hp hf')) (polyAddEq hf' hym hlhs))
        (polyAddEq hd hyp hrhs))
      (polyLe ha' hb)) (polyLe hb' hc)) (polyLe hc' he)) (polyLe he' hf)) (polyLe hlhs hrhs)
  -- Strictly increasing tags along `W`.
  have hIncStep : IsPolyTime fun s => incStepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or ((hA.comp hF).comp hE) ((hA.comp hA).comp hE))
      (polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
  -- Pairwise disjointness on `delimit u ++ v`.
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyDisjoint (hF.comp hfB) (hA.comp hfE))
      (combine Bool.or (polyNatEq (hF.comp hF) (hA.comp hF))
        (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
          (polyDisjoint (hF.comp hfA) (hA.comp hfA))
          (polyDisjoint (hF.comp hfC) (hA.comp hfC)))
          (polyDisjoint (hF.comp hfF) (hA.comp hfF)))
          (polyDisjoint (hF.comp hfB) (hA.comp hfB)))
          (polyDisjoint (hF.comp hfE) (hA.comp hfE))))
  have hRow : IsPolyTime fun s => allF pairOkRaw (afterFrame s) (firstFrame s) :=
    polyAllF hPair hA hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (((hX.comp hA).comp hF).comp hE))
    (polyNotB ((hX.comp hF).comp hE)))
    (polyAll2 hJobEntry (hX.comp hA) (hX.comp hF) hW))
    (polyAll2 hIncStep hnil (polyPack hnil hW)
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hW (polyConst (delimit [])))))
    (polyAllF (P := fun W u => allF pairOkRaw u W) hRow hW hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable RobotFlowShopThreeMachinesEqualLatenessInstance :=
    polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hint : PolyDecodable Interval := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hint (polyDecodable_prod hint (polyDecodable_prod hint
        (polyDecodable_prod hint (polyDecodable_prod hint hint))))))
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

private theorem length_bitEncode_entry_le (ent : Entry) (M : ℕ)
    (h : ent.1.size ≤ M ∧
      ent.2.1.1.size ≤ M ∧ ent.2.1.2.size ≤ M ∧
      ent.2.2.1.1.size ≤ M ∧ ent.2.2.1.2.size ≤ M ∧
      ent.2.2.2.1.1.size ≤ M ∧ ent.2.2.2.1.2.size ≤ M ∧
      ent.2.2.2.2.1.1.size ≤ M ∧ ent.2.2.2.2.1.2.size ≤ M ∧
      ent.2.2.2.2.2.1.1.size ≤ M ∧ ent.2.2.2.2.2.1.2.size ≤ M ∧
      ent.2.2.2.2.2.2.1.size ≤ M ∧ ent.2.2.2.2.2.2.2.size ≤ M) :
    (bitEncode ent).length ≤ 35 * M + 17 := by
  obtain ⟨idx, uA, uB, uC, uE, uF, uLR⟩ := ent
  dsimp only at h
  change (delimit (bitEncode idx) ++ (delimit (bitEncode uA) ++ (delimit (bitEncode uB) ++
    (delimit (bitEncode uC) ++ (delimit (bitEncode uE) ++
      (delimit (bitEncode uF) ++ bitEncode uLR)))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem length_bitEncode_cert_le (C : Certificate) (B : ℕ)
    (h : ∀ ent ∈ C, (bitEncode ent).length ≤ B) :
    (bitEncode C).length ≤ C.length * (2 * B + 1) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons ent C ih =>
    have he := h ent (by simp)
    have hC := ih fun ent' hent' => h ent' (by simp [hent'])
    change (delimit (bitEncode ent) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** The certificate built from any feasible schedule of a decoded
instance `x` has at most `175 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : RobotFlowShopThreeMachinesEqualLatenessInstance} {a b c e f : Job i → ℕ}
    (hx : bitDecode x = some i)
    (hsched : IsEqualRobotSchedule i.2.1 (firstTransport i) (secondTransport i) a b c e f)
    (hlat : ∀ j, f j + i.2.1 + i.2.2.2 ≤ dueDate i j + i.2.2.1) :
    (bitEncode (certificateOf i a b c e f)).length ≤ 175 * (x.length + 1) ^ 2 := by
  obtain ⟨jobs, p, yp, ym⟩ := i
  obtain ⟨jobsW, ctxW, rfl, hjobs, hctx⟩ :=
    Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨pW, yW, rfl, hp, hy⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hctx
  obtain ⟨ypW, ymW, rfl, hyp, hym⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
  set L := (delimit jobsW ++ (delimit pW ++ (delimit ypW ++ ymW))).length with hL_def
  have hL : L = 2 * jobsW.length + 2 * pW.length + 2 * ypW.length + ymW.length + 3 := by
    simp only [hL_def, List.length_append, length_delimit]
    omega
  have hypS : yp.size ≤ L + 1 := by
    have := size_decodeNat_le ypW
    rw [Option.some.inj hyp] at this
    omega
  have hdS : ∀ job ∈ jobs, job.2.2.size ≤ L + 1 := by
    have hsum := sum_le_of_decode (fun job : ℕ × ℕ × ℕ => job.2.2.size - 1) (fun b job hb => by
      obtain ⟨t₁, t₂, d⟩ := job
      obtain ⟨t₁W, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
      obtain ⟨t₂W, dW, rfl, -, hd⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
      have hs := size_decodeNat_le dW
      rw [Option.some.inj hd] at hs
      simp only [List.length_append, length_delimit]
      omega) hjobs
    intro job hjob
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun j : ℕ × ℕ × ℕ => j.2.2.size - 1) hjob)
    omega
  have hn : jobs.length ≤ L := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hjobs
    omega
  have hentry : ∀ ent ∈ certificateOf (jobs, p, yp, ym) a b c e f,
      (bitEncode ent).length ≤ 35 * (L + 2) + 17 := by
    intro ent hent
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hent
    have hj_ord := hsched.1 j
    have hj_lat := hlat j
    have hd_sz : (dueDate (jobs, p, yp, ym) j).size ≤ L + 1 :=
      hdS _ (List.getElem_mem j.isLt)
    have hrhs_sz : (dueDate (jobs, p, yp, ym) j + yp).size ≤ L + 2 := by
      have h1 : dueDate (jobs, p, yp, ym) j < 2 ^ (L + 1) := Nat.size_le.mp hd_sz
      have h2 : yp < 2 ^ (L + 1) := Nat.size_le.mp hypS
      refine Nat.size_le.mpr ?_
      rw [Nat.pow_succ]
      omega
    have hj_sz : j.val.size ≤ L + 2 := by
      have h1 : j.val.size ≤ j.val := Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : j.val < jobs.length := j.isLt
      omega
    have hle : ∀ n : ℕ, n ≤ dueDate (jobs, p, yp, ym) j + yp → n.size ≤ L + 2 := fun n h =>
      (Nat.size_le_size h).trans hrhs_sz
    dsimp only at hj_ord hj_lat
    refine length_bitEncode_entry_le _ (L + 2) ?_
    dsimp only
    exact ⟨hj_sz,
      hle _ (by omega), hle _ (by omega),
      hle _ (by omega), hle _ (by omega),
      hle _ (by omega), hle _ (by omega),
      hle _ (by omega), hle _ (by omega),
      hle _ (by omega), hle _ (by omega),
      hle _ (by omega), hrhs_sz⟩
  have hc := length_bitEncode_cert_le (certificateOf (jobs, p, yp, ym) a b c e f)
    (35 * (L + 2) + 17) hentry
  simp only [certificateOf, List.length_ofFn] at hc
  calc (bitEncode (certificateOf (jobs, p, yp, ym) a b c e f)).length
      ≤ jobs.length * (2 * (35 * (L + 2) + 17) + 1) := hc
    _ ≤ (L + 1) * (175 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 175 * (L + 1) ^ 2 := by rw [sq, Nat.mul_left_comm]

/-- **ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS `F3;R1|p_ij=p;t_ik|L_max` belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesEqualLateness_mem_NP :
    robotFlowShopThreeMachinesEqualLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 175 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RobotFlowShopThreeMachinesEqualLatenessInstance) x with
  | none =>
    simp [robotFlowShopThreeMachinesEqualLatenessDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [robotFlowShopThreeMachinesEqualLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, a, b, c, e, f, hsched, hlat⟩
      refine ⟨bitEncode (certificateOf i a b c e f), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hsched hlat
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hsched hlat
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness
