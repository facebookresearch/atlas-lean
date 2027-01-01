/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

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

In a schedule meeting the lateness bound, every start and completion time of job `j` is at most
`d_j + y⁺`. Thus `certificateOf` builds a witness of at most `L * (70 * L + 35)` bits, where `L`
is the length of the canonical instance encoding. For a well-formed instance, `check_complete`
shows that this witness passes. Conversely, `check_sound` recovers a schedule meeting the bound
and proves well-formedness from any passing certificate.

`polyCheck` proves that the decoded check runs in polynomial time. The shared theorem
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles decoding and canonicalization
for arbitrary input bit strings.

The construction and proofs are derived here from the definitions of
`CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness

open MetaMathlibExt BitstringEncoding
open RobotFlowShopThreeMachinesEqualReleaseMakespan (IsEqualRobotSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-! ### Polynomial time and witness length -/

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck :
    PolyRaw (fun z : RobotFlowShopThreeMachinesEqualLatenessInstance × Certificate =>
      check z.1 z.2) := by
  unfold check
  refine PolyRaw.and_comp (PolyRaw.and_comp (PolyRaw.and_comp ?_ ?_) ?_) ?_
  · simp only [ne_eq, decide_not]
    fun_prop
  · refine PolyRaw.and_comp (by fun_prop) (PolyRaw.all_comp ?_ ?_)
    · exact (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd).comp PolyRaw.zip
    · simp only [jobEntryOk]
      fun_prop
  · -- By transitivity we can compare all pairs of tags in list order instead of just neighbors.
    have : Trans (fun u v : Entry => u.1 < v.1) (fun u v : Entry => u.1 < v.1)
        (fun u v : Entry => u.1 < v.1) := ⟨fun h₁ h₂ => Nat.lt_trans h₁ h₂⟩
    refine (PolyRaw.listPairwise (R := fun _ u v => decide (u.1 < v.1))
      (h := fun z : RobotFlowShopThreeMachinesEqualLatenessInstance × Certificate => z.2)
      PolyRaw.snd (by fun_prop)).congr fun z => ?_
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.isChain_iff_pairwise]
  · unfold pairOk disjointInterval
    fun_prop

/-- For a schedule meeting the lateness bound, `certificateOf` uses at most `L * (70 * L + 35)`
bits, where `L` is the length of the canonical encoding of the instance. -/
private theorem length_certificateOf_le {i : RobotFlowShopThreeMachinesEqualLatenessInstance}
    {a b c e f : Job i → ℕ}
    (hsched : IsEqualRobotSchedule i.2.1 (firstTransport i) (secondTransport i) a b c e f)
    (hlat : ∀ j, f j + i.2.1 + i.2.2.2 ≤ dueDate i j + i.2.2.1) :
    (bitEncode (certificateOf i a b c e f)).length ≤
      (bitEncode i).length * (70 * (bitEncode i).length + 35) := by
  let L := (bitEncode i).length
  have hn : i.1.length ≤ L :=
    (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  -- Each constructed entry has a framed tag, five framed intervals and one final pair.
  refine (PolyRaw.length_encode_list_le _ (35 * L + 17) ?_).trans ?_
  · intro ent hent
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hent
    have hr : (dueDate i j + i.2.2.1).size ≤ L := by
      rw [← BinaryNatEncoding.length_bitEncode]
      refine (PolyRaw.length_encode_add_le _ _).trans ?_
      have hd := PolyRaw.length_encode_mem_le (List.get_mem i.1 j)
      simp only [dueDate, L, PolyRaw.length_encode_prod] at hd ⊢
      omega
    have hpair (s t : ℕ) (hs : s ≤ t) (ht : t ≤ dueDate i j + i.2.2.1) :
        2 * s.size + 1 + t.size ≤ 3 * L + 1 := by
      have := Nat.size_le_size hs
      have := Nat.size_le_size ht
      omega
    have hord := hsched.1 j
    have h := hlat j
    have ha := hpair (a j) (a j + i.2.1) (by omega) (by omega)
    have hb := hpair (b j) (b j + firstTransport i j) (by omega) (by omega)
    have hc := hpair (c j) (c j + i.2.1) (by omega) (by omega)
    have he := hpair (e j) (e j + secondTransport i j) (by omega) (by omega)
    have hf := hpair (f j) (f j + i.2.1) (by omega) (by omega)
    have hy := hpair _ _ h le_rfl
    have hj := (Cslib.Complexity.PolyTimeKit.size_le_self j.val).trans (j.isLt.le.trans hn)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · simp only [certificateOf, List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

/-- **ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS `F3;R1|p_ij=p;t_ik|L_max` belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesEqualLateness_mem_NP :
    robotFlowShopThreeMachinesEqualLatenessDec ∈ Cslib.Complexity.NP := by
  have ci : PolyCanonical Interval := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have di : PolyDecodable Interval := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cj := polyCanonical_prod polyCanonical_nat ci
  have dj := polyDecodable_prod polyDecodable_nat di
  have cc : PolyCanonical Certificate :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod ci (polyCanonical_prod ci (polyCanonical_prod ci
        (polyCanonical_prod ci (polyCanonical_prod ci ci))))))
  have dc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod di (polyDecodable_prod di (polyDecodable_prod di
        (polyDecodable_prod di (polyDecodable_prod di di))))))
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list cj) cj)
    (polyDecodable_prod (polyDecodable_list dj) dj) cc dc
    (P := fun i => WellFormed i ∧ RobotFlowShopThreeMachinesEqualLatenessFeasible i)
    ?_ polyCheck (fun _ _ h => check_sound h)
    (Polynomial.X * (Polynomial.C 70 * Polynomial.X + Polynomial.C 35)) ?_
  · intro x
    cases hx : bitDecode (α := RobotFlowShopThreeMachinesEqualLatenessInstance) x <;>
      simp [robotFlowShopThreeMachinesEqualLatenessDec, hx]
  · rintro i ⟨hw, a, b, c, e, f, hsched, hlat⟩
    refine ⟨certificateOf i a b c e f, check_complete hw hsched hlat, ?_⟩
    simpa using length_certificateOf_le hsched hlat

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness
