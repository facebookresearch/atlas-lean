/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessorsDefs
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
# NO-WAIT FLOW-SHOP SCHEDULING with a fixed number of processors belongs to NP

This module proves `noWaitFlowShopFixedProcessors_mem_NP`.

A certificate is a list of rows `(j, [(σ₀, c₀), …, (σ_{m-1}, c_{m-1})])`, one per job: a tag `j`
and, for each processor `p`, the start time `σ_p` of the job's task on `p` and its completion
time `c_p = σ_p + l(t_p[j])`. The check asks that

* the instance has `m > 0` processors and a positive deadline `D`;
* the rows and the jobs are equally many, and for each job and its row, the job has `m` tasks,
  the row has one pair per task, `σ_p + l(t_p[j]) = c_p ≤ D` for every `p`, and
  `c_p = σ_{p+1}` for every `p + 1 < m` (no waiting);
* the tags of the rows strictly increase, so distinct rows have distinct tags;
* for any two rows with distinct tags and every processor `p`, one task on `p` starts strictly
  before the other and finishes no later than the other starts.

The verifier reads the raw bit strings with the polynomial-time loops over frames and binary
comparisons of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; the sums are checked with the
SUBSET-SUM verifier (`Cslib.Complexity.Karp.isPolyTime_ssCheck`) on normalized payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open NoWaitFlowShopScheduling

/-- The instance type. -/
private abbrev Inst := NoWaitFlowShopSchedulingInstance

/-- A task of a certificate row: its start and completion times. -/
private abbrev Task := ℕ × ℕ

/-- A certificate row: a tag and one task per processor. -/
private abbrev Row := ℕ × List Task

/-- The certificate: one row per job. -/
private abbrev Certificate := List Row

/-! ### The check on decoded instances -/

/-- A task of length `l` starts at `t.1`, completes at `t.2` and meets the deadline `D`. -/
private def taskOk (D l : ℕ) (t : Task) : Bool :=
  decide (t.1 + l = t.2) && !decide (D < t.2)

/-- A task completes when the next one starts. -/
private def linkOk (t t' : Task) : Bool := decide (t.2 = t'.1)

/-- The local conditions on a job and the tasks of its row. -/
private def localOk (M D : ℕ) (J : List ℕ) (T : List Task) : Bool :=
  decide (J.length = M) &&
    (decide (J.length = T.length) && (J.zip T).all fun p => taskOk D p.1 p.2) &&
    decide (List.IsChain (fun a b => linkOk a b = true) T)

/-- Two tasks on one processor are separated: one starts strictly before the other and finishes
no later than the other starts. -/
private def sepOk (a b : Task) : Bool :=
  (decide (a.1 < b.1) && !decide (b.1 < a.2)) || (decide (b.1 < a.1) && !decide (a.1 < b.2))

/-- Two rows with distinct tags are separated on every processor. -/
private def pairOk (R R' : Row) : Bool :=
  decide (R.1 = R'.1) ||
    (decide (R.2.length = R'.2.length) && (R.2.zip R'.2).all fun p => sepOk p.1 p.2)

/-- The tag of a row is below the tag of the next row. -/
private def incOk (R R' : Row) : Bool := decide (R.1 < R'.1)

/-- The check on a decoded instance and certificate. -/
private def check (m : ℕ) (i : Inst) (W : Certificate) : Bool :=
  decide (i.1 = m) && decide (0 < i.1) && decide (0 < i.2.2) &&
    (decide (i.2.1.length = W.length) &&
      (i.2.1.zip W).all fun p => localOk i.1 i.2.2 p.1 p.2.2) &&
    decide (List.IsChain (fun a b => incOk a b = true) W) &&
    W.all fun R => W.all fun R' => pairOk R R'

/-! ### Soundness and completeness of the check -/

private theorem zip_all_iff {α β : Type} (l₁ : List α) (l₂ : List β)
    (h : l₁.length = l₂.length) (f : α × β → Bool) :
    (l₁.zip l₂).all f = true ↔ ∀ k (hk : k < l₁.length), f (l₁[k], l₂[k]'(h ▸ hk)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro H k hk
    have hm := H _ (List.getElem_mem (show k < (l₁.zip l₂).length by
      simp only [List.length_zip]; omega))
    rwa [List.getElem_zip] at hm
  · intro H p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip]
    exact H k (by simp only [List.length_zip] at hk; omega)

private theorem disjoint_ico_iff (a b c d : ℕ) :
    Disjoint (Set.Ico a b) (Set.Ico c d) ↔ b ≤ a ∨ d ≤ c ∨ b ≤ c ∨ d ≤ a := by
  constructor
  · intro h
    by_contra hn
    have ht : max a c ∈ Set.Ico a b ∧ max a c ∈ Set.Ico c d := by
      simp only [Set.mem_Ico]
      omega
    exact Set.disjoint_left.mp h ht.1 ht.2
  · intro h
    apply Set.disjoint_left.mpr
    intro t ht hu
    simp only [Set.mem_Ico] at ht hu
    rcases h with h | h | h | h <;> omega

private theorem check_sound {m : ℕ} {i : Inst} {W : Certificate} (h : check m i W = true) :
    WellFormed m i ∧ NoWaitFlowShopSchedulingFeasible i := by
  obtain ⟨M, jobs, D⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hM, hM0⟩, hD⟩, hlen, hloc⟩, hch⟩, hpair⟩ := h
  have hloc' := (zip_all_iff jobs W hlen _).mp (by rw [List.all_eq_true]; exact hloc)
  -- The tags of the rows strictly increase.
  have hch' : List.IsChain (· < ·) (W.map Prod.fst) := by
    rw [List.isChain_map]
    simpa [incOk] using hch
  have hpw := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hch')
  have hidx : ∀ j k (hj : j < jobs.length) (hk : k < jobs.length), j ≠ k →
      (W[j]'(hlen ▸ hj)).1 ≠ (W[k]'(hlen ▸ hk)).1 := by
    intro j k hj hk hjk
    rcases Nat.lt_or_gt_of_ne hjk with hl | hl
    · have := hpw j k (by simp [← hlen, hj]) (by simp [← hlen, hk]) hl
      simp only [List.getElem_map] at this
      omega
    · have := hpw k j (by simp [← hlen, hk]) (by simp [← hlen, hj]) hl
      simp only [List.getElem_map] at this
      omega
  -- The local facts of each job.
  have hJ : ∀ j (hj : j < jobs.length), jobs[j].length = M ∧
      (W[j]'(hlen ▸ hj)).2.length = M ∧
      (∀ p (hp : p < M), (W[j]'(hlen ▸ hj)).2[p]!.1 + jobs[j][p]! =
        (W[j]'(hlen ▸ hj)).2[p]!.2 ∧ (W[j]'(hlen ▸ hj)).2[p]!.2 ≤ D) ∧
      (∀ p, p + 1 < M → (W[j]'(hlen ▸ hj)).2[p]!.2 = (W[j]'(hlen ▸ hj)).2[p + 1]!.1) := by
    intro j hj
    have hl := hloc' j hj
    simp only [localOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨hJM, hTl, hz⟩, hc⟩ := hl
    have hz' := (zip_all_iff _ _ hTl _).mp hz
    refine ⟨hJM, by omega, ?_, ?_⟩
    · intro p hp
      have := hz' p (by omega)
      simp only [taskOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at this
      rw [getElem!_pos _ p (by omega), getElem!_pos _ p (by omega)]
      omega
    · intro p hp
      have := List.isChain_iff_getElem.mp hc p (by omega)
      simp only [linkOk, decide_eq_true_eq] at this
      rw [getElem!_pos _ p (by omega), getElem!_pos _ (p + 1) (by omega)]
      exact this
  have hpr : ∀ j k (hj : j < jobs.length) (hk : k < jobs.length), j ≠ k → ∀ p, p < M →
      sepOk ((W[j]'(hlen ▸ hj)).2[p]!) ((W[k]'(hlen ▸ hk)).2[p]!) = true := by
    intro j k hj hk hjk p hp
    have hq := hpair _ (List.getElem_mem (hlen ▸ hj)) _ (List.getElem_mem (hlen ▸ hk))
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
    rcases hq with hq | ⟨hql, hq⟩
    · exact absurd hq (hidx j k hj hk hjk)
    · have := (zip_all_iff _ _ hql _).mp hq p (by rw [(hJ j hj).2.1]; exact hp)
      rw [getElem!_pos _ p (by rw [(hJ j hj).2.1]; exact hp),
        getElem!_pos _ p (by rw [(hJ k hk).2.1]; exact hp)]
      exact this
  refine ⟨⟨⟨hM0, fun job hjob => ?_, hD⟩, hM⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjob
    exact (hJ j hj).1
  -- The schedule read off the certificate.
  let σ : Fin M → Fin jobs.length → ℕ := fun p j => (W[j.1]'(hlen ▸ j.2)).2[p.1]!.1
  let c : Fin M → Fin jobs.length → ℕ := fun p j => (W[j.1]'(hlen ▸ j.2)).2[p.1]!.2
  have hl : ∀ p j, taskLength (M, jobs, D) p j = jobs[j.1][p.1]! := by
    intro p j
    have hpj : p.1 < jobs[j.1].length := by rw [(hJ j.1 j.2).1]; exact p.2
    change jobs[j.1].getD p 0 = _
    rw [getElem!_pos jobs[j.1] p.1 hpj]
    exact List.getD_eq_getElem _ _ hpj
  have hsc : ∀ p j, σ p j + taskLength (M, jobs, D) p j = c p j ∧ c p j ≤ D := by
    intro p j
    rw [hl]
    exact (hJ j.1 j.2).2.2.1 p.1 p.2
  have hlink : ∀ j (p q : Fin M), q.1 = p.1 + 1 → c p j = σ q j := by
    intro j p q hq
    have := (hJ j.1 j.2).2.2.2 p.1 (by omega)
    simp only [c, σ, hq]
    exact this
  have hmono : ∀ j (p q : Fin M), p.1 < q.1 → c p j ≤ σ q j := by
    intro j p
    suffices H : ∀ d (q : Fin M), q.1 = p.1 + 1 + d → c p j ≤ σ q j by
      intro q hq
      exact H (q.1 - p.1 - 1) q (by omega)
    intro d
    induction d with
    | zero => intro q hq; exact (hlink j p q hq).le
    | succ d ih =>
      intro q hq
      have h1 := ih ⟨q.1 - 1, by omega⟩ (by simp only; omega)
      have h2 := hlink j ⟨q.1 - 1, by omega⟩ q (by simp only; omega)
      have h3 := hsc ⟨q.1 - 1, by omega⟩ j
      omega
  have hsep : ∀ (p : Fin M) (j k : Fin jobs.length), j ≠ k →
      (σ p j < σ p k ∧ c p j ≤ σ p k) ∨ (σ p k < σ p j ∧ c p k ≤ σ p j) := by
    intro p j k hjk
    have := hpr j.1 k.1 j.2 k.2 (fun e => hjk (Fin.ext e)) p.1 p.2
    simp only [sepOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    simp only [σ, c]
    omega
  refine ⟨σ, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p j k hjk
    by_contra hne
    have := hsep p j k hne
    omega
  · intro p j k hlt
    rw [(hsc p k).1]
    by_cases hjk : j = k
    · subst hjk
      omega
    · have := hsep p j k hjk
      omega
  · intro j p q hpq
    rw [disjoint_ico_iff, (hsc p j).1, (hsc q j).1]
    rcases Nat.lt_or_gt_of_ne (fun e => hpq (Fin.ext e)) with h | h
    · have := hmono j p q h
      omega
    · have := hmono j q p h
      omega
  · intro p j
    rw [(hsc p j).1]
    exact (hsc p j).2
  · intro j p q hq
    rw [(hsc p j).1, hlink j p q hq]
  · intro j p q hq
    rw [(hsc p j).1, hlink j p q hq]

/-- The certificate of a schedule `σ`. -/
private def certOf (i : Inst) (σ : Fin i.1 → Fin i.2.1.length → ℕ) : Certificate :=
  List.ofFn fun j => ((j : ℕ), List.ofFn fun p => (σ p j, σ p j + taskLength i p j))

private theorem check_complete {m : ℕ} {i : Inst} (hw : WellFormed m i)
    {σ : Fin i.1 → Fin i.2.1.length → ℕ} (hf : IsFlowShopSchedule i σ)
    (hn : ∀ j p q, q.1 = p.1 + 1 → σ q j = σ p j + taskLength i p j) :
    check m i (certOf i σ) = true := by
  obtain ⟨⟨hM0, hJ, hD⟩, hM⟩ := hw
  obtain ⟨⟨hinj, hsep, -, hdl⟩, -⟩ := hf
  have hlen : i.2.1.length = (certOf i σ).length := by simp [certOf]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hM, hM0⟩, hD⟩, hlen, ?_⟩, ?_⟩, ?_⟩
  · rw [← List.all_eq_true, zip_all_iff _ _ hlen]
    intro j hj
    have hjl : i.2.1[j].length = i.1 := hJ _ (List.getElem_mem hj)
    have hl : ∀ (p : Fin i.1), taskLength i p ⟨j, hj⟩ =
        i.2.1[j][p.1]'(by rw [hjl]; exact p.2) := by
      intro p
      change i.2.1[j].getD p 0 = _
      exact List.getD_eq_getElem _ _ (by rw [hjl]; exact p.2)
    simp only [certOf, List.getElem_ofFn, localOk, Bool.and_eq_true, decide_eq_true_eq,
      List.length_ofFn]
    refine ⟨⟨hjl, hjl, ?_⟩, ?_⟩
    · rw [zip_all_iff _ _ (by simp [hjl])]
      intro p hp
      simp only [List.getElem_ofFn, taskOk, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      have := hdl ⟨p, by omega⟩ ⟨j, hj⟩
      rw [hl ⟨p, by omega⟩] at this ⊢
      exact ⟨rfl, by omega⟩
    · rw [List.isChain_iff_getElem]
      intro p hp
      simp only [List.length_ofFn] at hp
      simp only [List.getElem_ofFn, linkOk, decide_eq_true_eq]
      exact (hn ⟨j, hj⟩ ⟨p, by omega⟩ ⟨p + 1, hp⟩ rfl).symm
  · rw [List.isChain_iff_getElem]
    intro j hj
    simp only [certOf, List.length_ofFn] at hj
    simp [certOf, incOk]
  · intro R hR R' hR'
    simp only [certOf, List.mem_ofFn] at hR hR'
    obtain ⟨j, rfl⟩ := hR
    obtain ⟨k, rfl⟩ := hR'
    by_cases hjk : j = k
    · simp [pairOk, hjk]
    · simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.length_ofFn]
      right
      refine ⟨trivial, ?_⟩
      rw [zip_all_iff _ _ (by simp)]
      intro p hp
      simp only [List.length_ofFn] at hp
      simp only [List.getElem_ofFn, sepOk, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      have h1 := hinj ⟨p, hp⟩
      have hne : σ ⟨p, hp⟩ j ≠ σ ⟨p, hp⟩ k := fun e => hjk (h1 e)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hsep ⟨p, hp⟩ k j h
        omega
      · have := hsep ⟨p, hp⟩ j k h
        omega

/-! ### The check on raw bit strings -/

/-- `a + b = t` for the values of binary payloads, with the SUBSET-SUM verifier. -/
private def addEq (a b t : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat t) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat b))) [true, true]

/-- `a ≤ b` for the values of binary payloads. -/
private def leRaw (a b : List Bool) : Bool := !decide (decodeNat b < decodeNat a)

/-- A raw task of raw length `l` with the raw deadline `d`. -/
private def taskRaw (d l t : List Bool) : Bool :=
  addEq (firstFrame t) l (afterFrame t) && leRaw (afterFrame t) d

/-- A raw task is followed by the end marker or by a task that starts when it completes. -/
private def linkRaw (_c t y : List Bool) : Bool :=
  y.isEmpty || decide (decodeNat (afterFrame t) = decodeNat (firstFrame y))

/-- Consecutive raw tasks are linked. -/
private def chainRaw (T : List Bool) : Bool :=
  T.isEmpty || all2 linkRaw [] T (afterFrame T ++ [false])

/-- The local conditions on a raw job and its raw row, read on `delimit M ++ D`. -/
private def localRaw (c J r : List Bool) : Bool :=
  frameCountEq (firstFrame c) J && all2 (fun d l t => taskRaw d l t) (afterFrame c) J
    (afterFrame r) && chainRaw (afterFrame r)

/-- Two raw tasks are separated. -/
private def sepRaw (_c a b : List Bool) : Bool :=
  (decide (decodeNat (firstFrame a) < decodeNat (firstFrame b)) &&
      leRaw (afterFrame a) (firstFrame b)) ||
    (decide (decodeNat (firstFrame b) < decodeNat (firstFrame a)) &&
      leRaw (afterFrame b) (firstFrame a))

/-- Two raw rows with distinct tags are separated. -/
private def pairRaw (r r' : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame r')) ||
    all2 sepRaw [] (afterFrame r) (afterFrame r')

/-- A raw row is followed by the end marker or by a row with a larger tag. -/
private def incRaw (_c r y : List Bool) : Bool :=
  y.isEmpty || decide (decodeNat (firstFrame r) < decodeNat (firstFrame y))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (m : ℕ) (x w : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (encodeNat m)) &&
    decide (decodeNat [] < decodeNat (firstFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    all2 localRaw (delimit (firstFrame x) ++ afterFrame (afterFrame x))
      (firstFrame (afterFrame x)) w &&
    (w.isEmpty || all2 incRaw [] w (afterFrame w ++ [false])) &&
    allF (fun W r => allF pairRaw r W) w w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (m : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw m q.1 q.2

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

private theorem pair_fields {α : Type} [BitstringEncoding α] {r : List Bool} {a : ℕ} {b : α}
    (h : bitDecode r = some (a, b)) :
    decodeNat (firstFrame r) = a ∧ bitDecode (α := α) (afterFrame r) = some b := by
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  exact ⟨natOf h1, h2⟩

private theorem task_fields {t : List Bool} {T : Task} (h : bitDecode t = some T) :
    decodeNat (firstFrame t) = T.1 ∧ decodeNat (afterFrame t) = T.2 := by
  obtain ⟨a, b⟩ := T
  obtain ⟨h1, h2⟩ := pair_fields h
  exact ⟨h1, natOf h2⟩

private theorem ne_nil_of_decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {r : List Bool} {R : α × β} (h : bitDecode r = some R) : r ≠ [] := by
  obtain ⟨a, b⟩ := R
  obtain ⟨p, q, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  cases p <;> simp [delimit]

private theorem chain_aux {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (Q : α × β → α × β → Bool) (Pr : List Bool → List Bool → Bool)
    (hP : ∀ b b' a a', bitDecode b = some a → bitDecode b' = some a' → Pr b b' = Q a a')
    (bs : List (List Bool)) (W : List (α × β))
    (hf : List.Forall₂ (fun b R => bitDecode (α := α × β) b = some R) bs W) :
    ∀ (b : List Bool) (R : α × β), bitDecode b = some R →
      ((b :: bs).zip (bs ++ [[]])).all (fun p => p.2.isEmpty || Pr p.1 p.2) =
        decide (List.IsChain (fun a b => Q a b = true) (R :: W)) := by
  induction hf with
  | nil =>
    intro b R _
    simp
  | @cons b' R' bs' W' hb' _ ih =>
    intro b R hb
    have hne := ne_nil_of_decode_pair hb'
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, ih b' R' hb']
    simp only [List.isChain_cons_cons]
    cases b' with
    | nil => exact absurd rfl hne
    | cons c cs => simp [hP _ _ _ _ hb hb', Bool.decide_and]

private theorem chain_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (Q : α × β → α × β → Bool) (Pr : List Bool → List Bool → Bool)
    (hP : ∀ b b' a a', bitDecode b = some a → bitDecode b' = some a' → Pr b b' = Q a a')
    {w : List Bool} {W : List (α × β)} (hw : bitDecode w = some W) :
    (w.isEmpty || all2 (fun _ r y => y.isEmpty || Pr r y) [] w (afterFrame w ++ [false])) =
      decide (List.IsChain (fun a b => Q a b = true) W) := by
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
      chain_aux Q Pr hP bs' W' hrest b R hbR]
    simp

private theorem chainRaw_eq {T : List Bool} {TT : List Task} (hT : bitDecode T = some TT) :
    chainRaw T = decide (List.IsChain (fun a b => linkOk a b = true) TT) :=
  chain_eq linkOk (fun t y => decide (decodeNat (afterFrame t) = decodeNat (firstFrame y)))
    (fun b b' a a' hb hb' => by
      obtain ⟨-, e2⟩ := task_fields hb
      obtain ⟨f1, -⟩ := task_fields hb'
      simp only [linkOk, e2, f1]) hT

private theorem localRaw_eq (A B : List Bool) {J r : List Bool} {JJ : List ℕ} {R : Row}
    (hJ : bitDecode J = some JJ) (hr : bitDecode r = some R) :
    localRaw (delimit A ++ B) J r = localOk (decodeNat A) (decodeNat B) JJ R.2 := by
  obtain ⟨t, TT⟩ := R
  obtain ⟨-, hT⟩ := pair_fields hr
  simp only [localRaw, localOk, firstFrame_delimit, afterFrame_delimit,
    frameCountEq_decode hJ, chainRaw_eq hT]
  rw [all2_decode (Q := fun L (Y : Task) => taskOk (decodeNat B) L Y) hJ hT
    (fun l y L Y hl hy => by
      obtain ⟨f1, f2⟩ := task_fields hy
      simp only [taskRaw, taskOk, addEq_eq, leRaw, f1, f2, natOf hl])]

private theorem pairRaw_eq {r r' : List Bool} {R R' : Row}
    (hr : bitDecode r = some R) (hr' : bitDecode r' = some R') :
    pairRaw r r' = pairOk R R' := by
  obtain ⟨a, T⟩ := R
  obtain ⟨a', T'⟩ := R'
  obtain ⟨e1, eT⟩ := pair_fields hr
  obtain ⟨f1, fT⟩ := pair_fields hr'
  simp only [pairRaw, pairOk, e1, f1]
  rw [all2_decode (Q := fun (X Y : Task) => sepOk X Y) eT fT (fun x y X Y hx hy => by
    obtain ⟨g1, g2⟩ := task_fields hx
    obtain ⟨k1, k2⟩ := task_fields hy
    simp only [sepRaw, sepOk, leRaw, g1, g2, k1, k2])]

private theorem inc_eq {w : List Bool} {W : Certificate} (hw : bitDecode w = some W) :
    (w.isEmpty || all2 incRaw [] w (afterFrame w ++ [false])) =
      decide (List.IsChain (fun a b => incOk a b = true) W) :=
  chain_eq incOk (fun r y => decide (decodeNat (firstFrame r) < decodeNat (firstFrame y)))
    (fun b b' a a' hb hb' => by
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := a'
      obtain ⟨e1, -⟩ := pair_fields hb
      obtain ⟨f1, -⟩ := pair_fields hb'
      simp only [incOk, e1, f1]) hw

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq (m : ℕ) {x w : List Bool} {i : Inst} {W : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    checkRaw m x w = check m i W := by
  obtain ⟨M, jobs, D⟩ := i
  obtain ⟨h1, hx1⟩ := decode_pair_fields hx
  obtain ⟨hJ, hD⟩ := decode_pair_fields hx1
  simp only [checkRaw, check]
  rw [all2_decode hJ hw (fun b r J R hb hr => localRaw_eq _ _ hb hr), inc_eq hw,
    allF_decode hw (fun r R hr => by
      rw [allF_decode hw (fun r' R' hr' => pairRaw_eq hr hr')]),
    natOf h1, natOf hD, decode_encodeNat]
  rfl

private theorem verify_of_decode (m : ℕ) {x w : List Bool} {i : Inst} {W : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    verify m (x, w) = check m i W := by
  simp [verify, hx, hw, checkRaw_eq m hx hw]

private theorem verify_of_decode_none_left (m : ℕ) {x : List Bool}
    (hx : bitDecode (α := Inst) x = none) (w : List Bool) : verify m (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right (m : ℕ) {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify m (x, w) = false := by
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

private theorem polyLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => leRaw (a s) (b s) :=
  polyNotB (polyNatLt hb ha)

private theorem polyChain {T : List Bool → List Bool} (hT : IsPolyTime T) :
    IsPolyTime fun s => chainRaw (T s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLink : IsPolyTime fun s => linkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or ((hA.comp hA).comp polyIsEmpty)
      (polyNatEq ((hA.comp hF).comp hA) ((hA.comp hA).comp hF))
  exact combine Bool.or (hT.comp polyIsEmpty)
    (polyAll2 hLink (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hT
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hT.comp hA)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false])))

private theorem polyCheckRaw (m : ℕ) {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw m (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hTask : IsPolyTime fun s => taskRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have ht := hA.comp hA
    exact combine Bool.and (polyAddEq (ht.comp hF) (hA.comp hF) (ht.comp hA))
      (polyLe (ht.comp hA) hF)
  have hLocal : IsPolyTime fun s => localRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hJ := hA.comp hF
    have hr := hA.comp hA
    exact combine Bool.and (combine Bool.and (polyFrameCountEq (hF.comp hF) hJ)
      (polyAll2 (P := fun d l t => taskRaw d l t) hTask (hF.comp hA) hJ (hr.comp hA)))
      (polyChain (hr.comp hA))
  have hSep : IsPolyTime fun s => sepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have ha := hA.comp hF
    have hb := hA.comp hA
    exact combine Bool.or
      (combine Bool.and (polyNatLt (ha.comp hF) (hb.comp hF)) (polyLe (ha.comp hA) (hb.comp hF)))
      (combine Bool.and (polyNatLt (hb.comp hF) (ha.comp hF)) (polyLe (hb.comp hA) (ha.comp hF)))
  have hPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyAll2 hSep (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
        (hF.comp hA) (hA.comp hA))
  have hRow : IsPolyTime fun s => allF pairRaw (afterFrame s) (firstFrame s) :=
    polyAllF hPair hA hF
  have hInc : IsPolyTime fun s => incRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or ((hA.comp hA).comp polyIsEmpty)
      (polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
  have hM := hX.comp hF
  have hJ := (hX.comp hA).comp hF
  have hD := (hX.comp hA).comp hA
  have c1 := polyNatEq hM
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (encodeNat m))
  have c2 := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hM
  have c3 := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hD
  have c4 := polyAll2 hLocal (polyPack hM hD) hJ hW
  have c5 := combine Bool.or (hW.comp polyIsEmpty)
    (polyAll2 hInc (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hW
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hW.comp hA)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false])))
  have c6 := polyAllF (P := fun W r => allF pairRaw r W) hRow hW hW
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and c1 c2) c3) c4) c5) c6

private theorem polyVerify (m : ℕ) : IsPolyTime (verify m) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable Inst :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyCheckRaw m hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_list {α : Type} [BitstringEncoding α] (W : List α) (B : ℕ)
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

private theorem length_encode_pair {α : Type} [BitstringEncoding α] (a : ℕ) (b : α) :
    (bitEncode (a, b)).length = 2 * a.size + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]

private theorem decoded_deadline_size_le {x : List Bool} {i : Inst} (hx : bitDecode x = some i) :
    i.2.2.size ≤ x.length := by
  obtain ⟨p, r, rfl, _, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨q, d, rfl, _, hd⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  change some (Computability.decodeNat d) = some i.2.2 at hd
  have hn := Option.some.inj hd
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at hs
  simp only [List.length_append, length_delimit]
  omega

/-- The bound on the length of a certificate. -/
private noncomputable def certBound (m : ℕ) : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 4 * Polynomial.X + 3 +
    Polynomial.C m * (Polynomial.C 12 * Polynomial.X + 6))

private theorem certBound_eval (m n : ℕ) :
    (certBound m).eval n = n * (4 * n + 3 + m * (12 * n + 6)) := by
  simp [certBound]

private theorem length_certOf_le {m : ℕ} {x : List Bool} {i : Inst}
    (hx : bitDecode x = some i) (hw : WellFormed m i) {σ : Fin i.1 → Fin i.2.1.length → ℕ}
    (hd : ∀ p j, σ p j + taskLength i p j ≤ i.2.2) :
    (bitEncode (certOf i σ)).length ≤ (certBound m).eval x.length := by
  set X := x.length
  have hn : i.2.1.length ≤ X := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hDs : i.2.2 < 2 ^ X := Nat.size_le.mp (decoded_deadline_size_le hx)
  have hXp : X < 2 ^ X := Nat.lt_two_pow_self
  have htask : ∀ (j : Fin i.2.1.length) (p : Fin i.1),
      (bitEncode (σ p j, σ p j + taskLength i p j)).length ≤ 3 * X + 1 := by
    intro j p
    rw [length_encode_pair, BinaryNatEncoding.length_bitEncode]
    have h1 := Nat.size_le.mpr (show σ p j < 2 ^ X by have := hd p j; omega)
    have h2 := Nat.size_le.mpr (show σ p j + taskLength i p j < 2 ^ X by have := hd p j; omega)
    omega
  have hrow : ∀ R ∈ certOf i σ, (bitEncode R).length ≤ 2 * X + 1 + m * (6 * X + 3) := by
    intro R hR
    simp only [certOf, List.mem_ofFn] at hR
    obtain ⟨j, rfl⟩ := hR
    rw [length_encode_pair]
    have hj := Nat.size_le.mpr (show (j : ℕ) < 2 ^ X by have := j.2; omega)
    have hl := length_encode_list
      (List.ofFn fun p : Fin i.1 => (σ p j, σ p j + taskLength i p j)) (3 * X + 1)
      (fun t ht => by
        simp only [List.mem_ofFn] at ht
        obtain ⟨p, rfl⟩ := ht
        exact htask j p)
    have key : ∀ n : ℕ, n * (2 * (3 * X + 1) + 1) = n * (6 * X + 3) := fun n => by ring
    simp only [List.length_ofFn, key] at hl
    rw [← hw.2]
    generalize i.1 * (6 * X + 3) = K at hl ⊢
    omega
  have hlen := length_encode_list _ _ hrow
  have hc : (certOf i σ).length = i.2.1.length := by simp [certOf]
  rw [hc] at hlen
  rw [certBound_eval]
  refine hlen.trans ?_
  have : 2 * (2 * X + 1 + m * (6 * X + 3)) + 1 = 4 * X + 3 + m * (12 * X + 6) := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ hn

end Helpers

/-- **NO-WAIT FLOW-SHOP SCHEDULING belongs to NP for every fixed number `m ≥ 4` of processors.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem noWaitFlowShopFixedProcessors_mem_NP (m : ℕ) (hm : 4 ≤ m) :
    noWaitFlowShopFixedProcessorsDec m ∈ Cslib.Complexity.NP
    := by
  classical
  have _ := hm
  refine ⟨certBound m, verify m, polyVerify m, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance) x with
  | none =>
    simp [noWaitFlowShopFixedProcessorsDec, hx, verify_of_decode_none_left m hx]
  | some i =>
    simp only [noWaitFlowShopFixedProcessorsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hf, hn⟩
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode (certOf i σ),
        length_certOf_le hx hw hf.1.2.2.2, ?_⟩
      rw [verify_of_decode m hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)]
      exact check_complete hw hf hn
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right m hw] at hv
      | some W =>
        rw [verify_of_decode m hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors
