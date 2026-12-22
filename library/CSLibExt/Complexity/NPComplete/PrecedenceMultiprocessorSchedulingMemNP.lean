/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING belongs to NP

A certificate is a triple `(t, R, T)`: a bound `t`, a list `R` of ranks of the jobs, and a list `T`
of entries `(q, s, f, μ)`, one per job: a key `q`, a start `s`, a finish `f` and a machine `μ`. The
check `check i c` asks, for an instance `(d, P, m, D)` with `n` jobs, that `R` and `T` have `n`
entries; that every job has `f = s + d ≤ D` and `μ < m`; that every pair `(a, b)` of `P` names two
different jobs below `n`, `a` of smaller rank than `b`, and that `a` finishes by the start of `b`;
that the keys increase strictly along `T`, the last below `t`; and that any two jobs whose keys are
in increasing order run on different machines or one after the other.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a well-formed feasible instance with `n` jobs passes a certificate whose numbers are at most
  `n + m + D` and whose lists have at most `n` entries.
* `length_certificate_le`: such a certificate has at most `300 (|x| + 1)²` bits on an encoding `x`
  of the instance.
* `checkRaw`: the check on bit strings, read with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, comparing numbers by the values of their binary
  payloads. A finish is checked against its start and duration by adding them in binary
  (`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd`). `checkRaw_eq` relates the check
  on bit strings to `check`, and `polyCheckRaw` makes it polynomial-time.
* `precedenceMultiprocessorScheduling_mem_NP`: PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING
  belongs to NP.

Reused code: the keys are compared with `MaximumLeafSpanningTree.ascending`, and on bit strings
with `MaximumLeafSpanningTree.keyLtRaw` against `MaximumLeafSpanningTree.sentinel`; raw lists are
read with `ThreeColorabilityC6Free.decodeNat_frameAt`, `EdgeMatchingPuzzle.sidesOf_decode` and
`EdgeMatchingPuzzle.sidesOf_frameAt`; the size bounds use
`MinimumEquivalentDigraph.size_decodeNat_le` and `MinimumEquivalentDigraph.length_encode_list_le`;
and membership in NP follows from `DirectedTwoDisjointConnectingPaths.mem_NP_of_check`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (ascending ascending_iff keyLtRaw
  keyLtRaw_eq sentinel decode_shift decode_sentinel)
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph (size_decodeNat_le
  length_encode_list_le)
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free (decodeNat_frameAt)
open MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle (sidesOf sidesOf_def sidesOf_decode
  sidesOf_frameAt)

/-! ### Precedence checks

Checks of a list `P` of precedence pairs over the jobs `0, …, n - 1` with ranks `R`: every pair
names two different jobs, and its first job has the smaller rank. Ranks give an order of the jobs
that lists the first job of every pair before its second (`exists_order_of_rankOk`), and the
positions in such an order are ranks (`rankOk_of_order`). `rankRaw` reads the check on bit strings.
-/

/-- The pair `p` names two different jobs below `n`, the first of smaller rank in `R`. -/
private def rankOk (n : ℕ) (R : List ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < n) && decide (p.2 < n) && !decide (p.1 = p.2) &&
    decide (R.getD p.1 0 < R.getD p.2 0)

private theorem rankOk_iff {n : ℕ} {R : List ℕ} {p : ℕ × ℕ} :
    rankOk n R p = true ↔ p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧ R.getD p.1 0 < R.getD p.2 0 := by
  simp [rankOk, and_assoc]

/-- Ranks give an order: some order of the jobs `0, …, n - 1` lists the first job of every pair
before its second. -/
private theorem exists_order_of_rankOk {n : ℕ} {R : List ℕ} {P : List (ℕ × ℕ)}
    (h : ∀ p ∈ P, rankOk n R p = true) :
    ∃ ord : List ℕ, ord.Perm (List.range n) ∧ ∀ p ∈ P, ord.idxOf p.1 < ord.idxOf p.2 := by
  let le : ℕ → ℕ → Bool := fun x y => decide (R.getD x 0 ≤ R.getD y 0)
  have hperm : ((List.range n).mergeSort le).Perm (List.range n) := List.mergeSort_perm _ _
  have hsort : ((List.range n).mergeSort le).Pairwise (fun x y => le x y = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) _
  refine ⟨_, hperm, fun p hp => ?_⟩
  obtain ⟨h₁, h₂, hne, hlt⟩ := rankOk_iff.mp (h p hp)
  have hm₁ : p.1 ∈ (List.range n).mergeSort le := hperm.mem_iff.mpr (List.mem_range.mpr h₁)
  have hm₂ : p.2 ∈ (List.range n).mergeSort le := hperm.mem_iff.mpr (List.mem_range.mpr h₂)
  have hi₁ := List.idxOf_lt_length_of_mem hm₁
  have hi₂ := List.idxOf_lt_length_of_mem hm₂
  rcases lt_trichotomy (((List.range n).mergeSort le).idxOf p.1)
    (((List.range n).mergeSort le).idxOf p.2) with h' | h' | h'
  · exact h'
  · exact absurd ((List.idxOf_inj hm₁).mp h') hne
  · have hle := List.pairwise_iff_getElem.mp hsort _ _ hi₂ hi₁ h'
    rw [List.getElem_idxOf hi₂, List.getElem_idxOf hi₁] at hle
    simp only [le, decide_eq_true_eq] at hle
    omega

/-- An order that lists the first job of every pair before its second gives ranks: the positions
in the order. -/
private theorem rankOk_of_order {n : ℕ} {P : List (ℕ × ℕ)} {ord : List ℕ}
    (hP : ∀ p ∈ P, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    (hlt : ∀ p ∈ P, ord.idxOf p.1 < ord.idxOf p.2) :
    ∀ p ∈ P, rankOk n ((List.range n).map ord.idxOf) p = true := by
  intro p hp
  obtain ⟨h₁, h₂, hne⟩ := hP p hp
  have hg : ∀ j < n, ((List.range n).map ord.idxOf).getD j 0 = ord.idxOf j := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  rw [rankOk_iff, hg _ h₁, hg _ h₂]
  exact ⟨h₁, h₂, hne, hlt p hp⟩

/-- `rankOk` on bit strings, read on the context `delimit d ++ R`, where `n` is the number of
frames of `d`, and on the pair `p`. -/
private def rankRaw (c p : List Bool) : Bool :=
  frameLt (firstFrame p) (firstFrame c) && frameLt (afterFrame p) (firstFrame c) &&
    !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p)) &&
    decide (decodeNat (frameAt (firstFrame p) (afterFrame c)) <
      decodeNat (frameAt (afterFrame p) (afterFrame c)))

private theorem rankRaw_eq {α : Type} [BitstringEncoding α] {dr Rr p : List Bool} {d : List α}
    {R : List ℕ} {q : ℕ × ℕ} (hd : bitDecode dr = some d) (hR : bitDecode Rr = some R)
    (hp : bitDecode p = some q) : rankRaw (delimit dr ++ Rr) p = rankOk d.length R q := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  rw [rankRaw, rankOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hd,
    frameLt_decode hd, decodeNat_frameAt hR, decodeNat_frameAt hR, Option.some.inj hp₁,
    Option.some.inj hp₂]

private theorem isPolyTime_rankRaw : IsPolyTime fun s => rankRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have pF : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have pA : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have cF : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have cA : IsPolyTime fun s => afterFrame (firstFrame s) := hF.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt pF cF)
    (polyFrameLt pA cF)) (polyNotB (polyNatEq pF pA)))
    (polyNatLt (polyFrameAt pF cA) (polyFrameAt pA cA))

/-! ### The check on decoded instances -/

/-- The certificate: a bound `t` on the keys, the ranks `R` of the jobs and their entries `T`, each
entry `(q, s, f, μ)` being the key `q`, start `s`, finish `f` and machine `μ` of a job. -/
private abbrev Certificate := ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)

/-- The entry `e` of a job of duration `d`, with `m` machines and deadline `D`: `f = s + d`,
`f ≤ D` and `μ < m`. -/
private def jobOk (m D d : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (e.2.1 + d = e.2.2.1) && !decide (D < e.2.2.1) && decide (e.2.2.2 < m)

/-- The first job of the pair `p` finishes by the start of its second. -/
private def timeOk (T : List (ℕ × ℕ × ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  !decide ((T.getD p.2 (0, 0, 0, 0)).2.1 < (T.getD p.1 (0, 0, 0, 0)).2.2.1)

/-- Two jobs with entries `e` and `e'` whose keys are in increasing order run on different
machines, or one finishes by the start of the other. -/
private def apartOk (e e' : ℕ × ℕ × ℕ × ℕ) : Bool :=
  !decide (e.1 < e'.1) || !decide (e.2.2.2 = e'.2.2.2) || !decide (e'.2.1 < e.2.2.1) ||
    !decide (e.2.1 < e'.2.2.1)

/-- The check of a certificate `(t, R, T)` against a decoded instance `(d, P, m, D)`. -/
private def check (i : PrecedenceMultiprocessorSchedulingInstance) (c : Certificate) : Bool :=
  decide (c.2.1.length = i.1.length) &&
    (decide (i.1.length = c.2.2.length) &&
      (i.1.zip c.2.2).all fun q => jobOk i.2.2.1 i.2.2.2 q.1 q.2) &&
    i.2.1.all (fun p => rankOk i.1.length c.2.1 p && timeOk c.2.2 p) &&
    (c.2.2.isEmpty || ascending Prod.fst c.2.2 (c.1, 0, 0, 0)) &&
    c.2.2.all fun e => c.2.2.all (apartOk e)

private theorem jobOk_iff {m D d : ℕ} {e : ℕ × ℕ × ℕ × ℕ} :
    jobOk m D d e = true ↔ e.2.1 + d = e.2.2.1 ∧ e.2.2.1 ≤ D ∧ e.2.2.2 < m := by
  simp [jobOk, and_assoc]

private theorem timeOk_iff {T : List (ℕ × ℕ × ℕ × ℕ)} {p : ℕ × ℕ} :
    timeOk T p = true ↔ (T.getD p.1 (0, 0, 0, 0)).2.2.1 ≤ (T.getD p.2 (0, 0, 0, 0)).2.1 := by
  simp [timeOk]

private theorem apartOk_iff {e e' : ℕ × ℕ × ℕ × ℕ} :
    apartOk e e' = true ↔
      e.1 < e'.1 → e.2.2.2 = e'.2.2.2 → e.2.2.1 ≤ e'.2.1 ∨ e'.2.2.1 ≤ e.2.1 := by
  simp only [apartOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  constructor
  · rintro (((h | h) | h) | h) hq hμ
    · omega
    · exact absurd hμ h
    · exact Or.inl h
    · exact Or.inr h
  · intro h
    by_cases hq : e.1 < e'.1
    · by_cases hμ : e.2.2.2 = e'.2.2.2
      · rcases h hq hμ with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
      · exact Or.inl (Or.inl (Or.inr hμ))
    · exact Or.inl (Or.inl (Or.inl (by omega)))

/-! ### Soundness -/

/-- Along entries whose keys ascend towards `s`, a smaller index has a smaller key. -/
private theorem key_lt_of_ascending {T : List (ℕ × ℕ × ℕ × ℕ)} {s : ℕ × ℕ × ℕ × ℕ}
    (h : ascending Prod.fst T s = true) {a b : ℕ} (hab : a < b) (hb : b < T.length) :
    (T.getD a (0, 0, 0, 0)).1 < (T.getD b (0, 0, 0, 0)).1 := by
  have hp := List.pairwise_iff_getElem.mp (ascending_iff.mp h).2.1 a b
    (by rw [List.length_map]; omega) (by rw [List.length_map]; exact hb) hab
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hb]
  simpa using hp

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : PrecedenceMultiprocessorSchedulingInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PrecedenceMultiprocessorSchedulingFeasible i := by
  obtain ⟨d, P, m, D⟩ := i
  obtain ⟨t, R, T⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hR, hT, hjob⟩, hP⟩, hkeys⟩, happ⟩ := h
  have hrank : ∀ p ∈ P, rankOk d.length R p = true := fun p hp => (hP p hp).1
  have htime : ∀ p ∈ P, timeOk T p = true := fun p hp => (hP p hp).2
  -- The entry of job `j`, and its check.
  have hjob' : ∀ j < d.length,
      jobOk m D (d.getD j 0) (T.getD j (0, 0, 0, 0)) = true := by
    intro j hj
    have hlen : j < (d.zip T).length := by simp only [List.length_zip]; omega
    have := hjob _ (List.getElem_mem hlen)
    rw [List.getElem_zip] at this
    rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
  have hs : ∀ j < d.length, (T.map (·.2.1)).getD j 0 = (T.getD j (0, 0, 0, 0)).2.1 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
    simp
  have hμ : ∀ j < d.length, (T.map (·.2.2.2)).getD j 0 = (T.getD j (0, 0, 0, 0)).2.2.2 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
    simp
  refine ⟨fun p hp => ?_, ⟨T.map (·.2.1), by simp [hT], T.map (·.2.2.2), by simp [hT],
    fun j hj => ?_, fun j hj => ?_, fun p hp => ?_, fun a ha b hb hab hm => ?_⟩⟩
  · obtain ⟨h₁, h₂, hne, -⟩ := rankOk_iff.mp (hrank p hp)
    exact ⟨h₁, h₂, hne, exists_order_of_rankOk hrank⟩
  · rw [hμ j hj]
    exact (jobOk_iff.mp (hjob' j hj)).2.2
  · rw [hs j hj, (jobOk_iff.mp (hjob' j hj)).1]
    exact (jobOk_iff.mp (hjob' j hj)).2.1
  · obtain ⟨h₁, h₂, -, -⟩ := rankOk_iff.mp (hrank p hp)
    rw [hs _ h₁, hs _ h₂, (jobOk_iff.mp (hjob' _ h₁)).1]
    exact timeOk_iff.mp (htime p hp)
  · have ha' : a < d.length := ha
    have hb' : b < d.length := hb
    rw [hμ a ha, hμ b hb] at hm
    rw [hs a ha, hs b hb, (jobOk_iff.mp (hjob' a ha)).1, (jobOk_iff.mp (hjob' b hb)).1]
    have hasc : ascending Prod.fst T (t, 0, 0, 0) = true := by
      rcases Bool.or_eq_true _ _ |>.mp hkeys with h0 | h0
      · rw [List.isEmpty_iff] at h0
        simp only [h0, List.length_nil] at hT
        omega
      · exact h0
    have hka := key_lt_of_ascending hasc hab (by omega)
    have hma : T.getD a (0, 0, 0, 0) ∈ T := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have hmb : T.getD b (0, 0, 0, 0) ∈ T := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact apartOk_iff.mp (happ _ hma _ hmb) hka hm

/-! ### Completeness -/

/-- The size bounds of a certificate that `length_certificate_le` uses: lists of at most `n`
entries and numbers at most `V`. -/
private def Bounded (n V : ℕ) (c : Certificate) : Prop :=
  c.1 ≤ V ∧ c.2.1.length ≤ n ∧ (∀ r ∈ c.2.1, r ≤ V) ∧ c.2.2.length ≤ n ∧
    ∀ e ∈ c.2.2, e.1 ≤ V ∧ e.2.1 ≤ V ∧ e.2.2.1 ≤ V ∧ e.2.2.2 ≤ V

/-- **Completeness.** A well-formed feasible instance with `n` jobs passes a certificate within
the bounds `Bounded n (n + m + D)`. -/
private theorem check_complete {i : PrecedenceMultiprocessorSchedulingInstance}
    (hw : WellFormed i) (hf : PrecedenceMultiprocessorSchedulingFeasible i) :
    ∃ c : Certificate,
      check i c = true ∧ Bounded i.1.length (i.1.length + i.2.2.1 + i.2.2.2) c := by
  obtain ⟨d, P, m, D⟩ := i
  obtain ⟨start, hsl, machine, hml, hmach, hdead, hprec, hpair⟩ := hf
  dsimp only at hw hsl hml hmach hdead hprec hpair ⊢
  set n := d.length with hn
  obtain ⟨ord, hord, hordlt⟩ : ∃ ord : List ℕ, ord.Perm (List.range n) ∧
      ∀ p ∈ P, ord.idxOf p.1 < ord.idxOf p.2 := by
    cases P with
    | nil => exact ⟨List.range n, List.Perm.refl _, by simp⟩
    | cons p P' => exact (hw p List.mem_cons_self).2.2.2
  have hPw : ∀ p ∈ P, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := fun p hp =>
    ⟨(hw p hp).1, (hw p hp).2.1, (hw p hp).2.2.1⟩
  let R : List ℕ := (List.range n).map ord.idxOf
  let T : List (ℕ × ℕ × ℕ × ℕ) := (List.range n).map fun j =>
    (j, start.getD j 0, start.getD j 0 + d.getD j 0, machine.getD j 0)
  have hTl : T.length = n := by simp [T]
  have hTget : ∀ j < n, T.getD j (0, 0, 0, 0) =
      (j, start.getD j 0, start.getD j 0 + d.getD j 0, machine.getD j 0) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by rw [hTl]; exact hj)]
    simp [T]
  have hmemT : ∀ e ∈ T, ∃ j < n, e = T.getD j (0, 0, 0, 0) := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hj' := List.mem_range.mp hj
    exact ⟨j, hj', (hTget j hj').symm⟩
  refine ⟨(n, R, T), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨by simp [R, n], hTl.symm, fun q hq => ?_⟩,
      fun p hp => ⟨rankOk_of_order hPw hordlt p hp, ?_⟩⟩, ?_⟩, fun e he e' he' => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      simp only [List.length_zip, hTl] at hk
      have hk' : k < n := by omega
      rw [List.getElem_zip, ← List.getD_eq_getElem (d := 0),
        ← List.getD_eq_getElem (d := (0, 0, 0, 0)), hTget k hk', jobOk_iff]
      exact ⟨rfl, hdead k hk', hmach k hk'⟩
    · rw [timeOk_iff, hTget _ (hPw p hp).1, hTget _ (hPw p hp).2.1]
      exact hprec p hp
    · rw [Bool.or_eq_true]
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · left
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hTl, hn0]
      · right
        have hT : T.map Prod.fst = List.range n := by
          apply List.ext_getElem (by simp [T])
          intro k h₁ h₂
          simp [T]
        rw [ascending_iff, hT]
        refine ⟨List.ne_nil_of_length_pos (by omega), List.pairwise_lt_range, fun e he => ?_⟩
        obtain ⟨j, hj, rfl⟩ := hmemT e he
        rw [hTget j hj]
        exact hj
    · obtain ⟨a, ha, rfl⟩ := hmemT e he
      obtain ⟨b, hb, rfl⟩ := hmemT e' he'
      rw [hTget a ha, hTget b hb, apartOk_iff]
      intro hab hm
      exact hpair a ha b hb hab hm
  · refine ⟨by omega, by simp [R, n], fun r hr => ?_, by simp [T, n], fun e he => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      have := List.idxOf_le_length (l := ord) (a := j)
      rw [hord.length_eq, List.length_range] at this
      omega
    · obtain ⟨j, hj, rfl⟩ := hmemT e he
      rw [hTget j hj]
      dsimp only
      have h₁ := hdead j hj
      have h₂ := hmach j hj
      refine ⟨by omega, by omega, by omega, by omega⟩

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance `(d, P, m, D)` with `n` jobs, a
certificate within the bounds `Bounded n (n + m + D)` has at most `300 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool}
    {i : PrecedenceMultiprocessorSchedulingInstance} (hx : bitDecode x = some i) {c : Certificate}
    (hb : Bounded i.1.length (i.1.length + i.2.2.1 + i.2.2.2) c) :
    (bitEncode c).length ≤ 300 * (x.length + 1) ^ 2 := by
  obtain ⟨d, P, m, D⟩ := i
  obtain ⟨t, R, T⟩ := c
  obtain ⟨ht, hR₁, hR₂, hT₁, hT₂⟩ := hb
  dsimp only at ht hR₁ hR₂ hT₁ hT₂
  obtain ⟨hd, hPmD⟩ := decode_pair_fields hx
  obtain ⟨-, hmD⟩ := decode_pair_fields hPmD
  obtain ⟨hm, hD⟩ := decode_pair_fields hmD
  have hn : d.length ≤ x.length := decoded_fst_list_length_le hx
  -- The sizes of `m` and `D` are at most `|x| + 1`.
  have l₁ := length_frames x
  have l₂ := length_frames (afterFrame x)
  have l₃ := length_frames (afterFrame (afterFrame x))
  have sm : m.size ≤ x.length + 1 := by
    have := size_decodeNat_le (firstFrame (afterFrame (afterFrame x)))
    rw [Option.some.inj hm] at this
    omega
  have sD : D.size ≤ x.length + 1 := by
    have := size_decodeNat_le (afterFrame (afterFrame (afterFrame x)))
    rw [Option.some.inj hD] at this
    omega
  set B := x.length + 3 with hB
  have hV : (d.length + m + D).size ≤ B := by
    refine Nat.size_le.mpr ?_
    have e₁ : d.length < 2 ^ x.length := lt_of_le_of_lt hn Nat.lt_two_pow_self
    have e₂ : m < 2 ^ (x.length + 1) :=
      lt_of_lt_of_le (Nat.lt_size_self m) (Nat.pow_le_pow_right (by omega) sm)
    have e₃ : D < 2 ^ (x.length + 1) :=
      lt_of_lt_of_le (Nat.lt_size_self D) (Nat.pow_le_pow_right (by omega) sD)
    have e₄ : 2 ^ (x.length + 3) = 8 * 2 ^ x.length := by ring
    have e₅ : 2 ^ (x.length + 1) = 2 * 2 ^ x.length := by ring
    rw [hB, e₄]
    omega
  have hsz : ∀ v ≤ d.length + m + D, v.size ≤ B := fun v hv => (Nat.size_le_size hv).trans hV
  have et : (bitEncode t).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact hsz t ht
  have eR := list_nat_encode_length_le R B fun r hr => hsz r (hR₂ r hr)
  -- Each entry takes at most `7 B + 3` bits.
  have eT : (bitEncode T).length ≤ T.length * (14 * B + 7) :=
    (length_encode_list_le T (7 * B + 3) fun e he => by
      have h₁ := hsz _ (hT₂ e he).1
      have h₂ := hsz _ (hT₂ e he).2.1
      have h₃ := hsz _ (hT₂ e he).2.2.1
      have h₄ := hsz _ (hT₂ e he).2.2.2
      change (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
        (delimit (bitEncode e.2.2.1) ++ bitEncode e.2.2.2))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega).trans_eq (by ring)
  change (delimit (bitEncode t) ++ (delimit (bitEncode R) ++ bitEncode T)).length ≤ _
  simp only [List.length_append, length_delimit]
  have hR' : R.length * (2 * B + 1) ≤ B * (2 * B + 1) := Nat.mul_le_mul_right _ (by omega)
  have hT' : T.length * (14 * B + 7) ≤ B * (14 * B + 7) := Nat.mul_le_mul_right _ (by omega)
  have hB3 : B ≤ 3 * (x.length + 1) := by omega
  nlinarith

/-! ### The check on raw bit strings -/

/-- The job check `jobOk` on bit strings, read on the context `delimit m ++ D`, the duration `d`
and the entry `e`. -/
private def jobRaw (c d e : List Bool) : Bool :=
  decide (decodeNat (encodeNat (decodeNat (firstFrame (afterFrame e)) + decodeNat d)) =
      decodeNat (firstFrame (afterFrame (afterFrame e)))) &&
    !decide (decodeNat (afterFrame c) < decodeNat (firstFrame (afterFrame (afterFrame e)))) &&
    decide (decodeNat (afterFrame (afterFrame (afterFrame e))) < decodeNat (firstFrame c))

/-- The time check `timeOk` on bit strings, read on the entries `T` and the pair `p`. -/
private def timeRaw (T p : List Bool) : Bool :=
  !decide (decodeNat (firstFrame (afterFrame (frameAt (afterFrame p) T))) <
    decodeNat (firstFrame (afterFrame (afterFrame (frameAt (firstFrame p) T)))))

/-- The check `apartOk` on bit strings, read on two entries. -/
private def apartRaw (e e' : List Bool) : Bool :=
  !decide (decodeNat (firstFrame e) < decodeNat (firstFrame e')) ||
    !decide (decodeNat (afterFrame (afterFrame (afterFrame e))) =
      decodeNat (afterFrame (afterFrame (afterFrame e')))) ||
    !decide (decodeNat (firstFrame (afterFrame e')) <
      decodeNat (firstFrame (afterFrame (afterFrame e)))) ||
    !decide (decodeNat (firstFrame (afterFrame e)) <
      decodeNat (firstFrame (afterFrame (afterFrame e'))))

/-- The check on a raw instance `x = delimit d ++ delimit P ++ delimit m ++ D` and a raw certificate
`w = delimit t ++ delimit R ++ T`. Each precedence pair is checked on the context
`delimit d ++ delimit R ++ T`. The keys are compared with those of the next entries, the last
with `t`, by pairing the frames of `T` with the frames of `T` after its first, followed by the
frame of the sentinel record `(t, 0, 0, 0)`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (firstFrame (afterFrame w)) (firstFrame x) &&
    all2 jobRaw (afterFrame (afterFrame x)) (firstFrame x) (afterFrame (afterFrame w)) &&
    allF (fun c p => rankRaw (delimit (firstFrame c) ++ firstFrame (afterFrame c)) p &&
        timeRaw (afterFrame (afterFrame c)) p)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame w)) ++
        afterFrame (afterFrame w))) (firstFrame (afterFrame x)) &&
    ((afterFrame (afterFrame w)).isEmpty ||
      all2 keyLtRaw [] (afterFrame (afterFrame w))
        (afterFrame (afterFrame (afterFrame w)) ++ delimit (sentinel (firstFrame w)))) &&
    allF (fun c e => allF apartRaw e c) (afterFrame (afterFrame w)) (afterFrame (afterFrame w))

/-! ### The raw check reads the decoded instance -/

private theorem jobRaw_eq {c dr er : List Bool} {dv : ℕ} {e : ℕ × ℕ × ℕ × ℕ}
    (hd : bitDecode (α := ℕ) dr = some dv) (he : bitDecode er = some e) :
    jobRaw c dr er = jobOk (decodeNat (firstFrame c)) (decodeNat (afterFrame c)) dv e := by
  obtain ⟨q, s, f, μ⟩ := e
  have hq := sidesOf_decode he
  simp only [sidesOf_def, Prod.mk.injEq] at hq
  rw [jobRaw, hq.2.1, hq.2.2.1, hq.2.2.2, Option.some.inj hd, decode_encodeNat, jobOk]

private theorem keysRaw_eq {Tr tr : List Bool} {T : List (ℕ × ℕ × ℕ × ℕ)}
    (hT : bitDecode Tr = some T) :
    (Tr.isEmpty || all2 keyLtRaw [] Tr (afterFrame Tr ++ delimit (sentinel tr))) =
      (T.isEmpty || ascending Prod.fst T (decodeNat tr, 0, 0, 0)) := by
  have hE : Tr.isEmpty = T.isEmpty := by
    obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hT
    cases hf with
    | nil => rfl
    | @cons b e bs T' _ _ =>
      have hne : ((b :: bs).map delimit).flatten.isEmpty = false := by
        simp only [List.map_cons, List.flatten_cons]
        cases b <;> rfl
      rw [hne, List.isEmpty_cons]
  rw [hE, all2_decode hT (decode_shift hT (decode_sentinel tr)) fun _ _ _ _ hρ hσ =>
    keyLtRaw_eq [] hρ hσ]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PrecedenceMultiprocessorSchedulingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨d, P, m, D⟩ := i
  obtain ⟨t, R, T⟩ := c
  obtain ⟨hd, hPmD⟩ := decode_pair_fields hx
  obtain ⟨hP, hmD⟩ := decode_pair_fields hPmD
  obtain ⟨hm, hD⟩ := decode_pair_fields hmD
  obtain ⟨ht, hRT⟩ := decode_pair_fields hw
  obtain ⟨hR, hT⟩ := decode_pair_fields hRT
  have hlen : all2 (fun _ _ _ => true) [] (firstFrame (afterFrame w)) (firstFrame x) =
      decide (R.length = d.length) := by
    rw [all2_decode (Q := fun _ _ => true) hR hd fun _ _ _ _ _ _ => rfl]
    simp
  have hjob : all2 jobRaw (afterFrame (afterFrame x)) (firstFrame x) (afterFrame (afterFrame w)) =
      (decide (d.length = T.length) && (d.zip T).all fun q => jobOk m D q.1 q.2) := by
    rw [all2_decode (Q := fun dv e => jobOk m D dv e) hd hT fun _ _ _ _ hdv he => by
      rw [jobRaw_eq hdv he, Option.some.inj hm, Option.some.inj hD]]
  have hpair : allF (fun c p => rankRaw (delimit (firstFrame c) ++ firstFrame (afterFrame c)) p &&
        timeRaw (afterFrame (afterFrame c)) p)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame w)) ++
        afterFrame (afterFrame w))) (firstFrame (afterFrame x)) =
      P.all fun p => rankOk d.length R p && timeOk T p := by
    refine allF_decode hP fun p q hp => ?_
    obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
    simp only [firstFrame_delimit, afterFrame_delimit]
    have h₁ := congrArg (·.2.1) (sidesOf_frameAt hT (afterFrame p))
    have h₂ := congrArg (·.2.2.1) (sidesOf_frameAt hT (firstFrame p))
    simp only [sidesOf_def] at h₁ h₂
    rw [rankRaw_eq hd hR hp, timeRaw, h₁, h₂, Option.some.inj hp₁, Option.some.inj hp₂, timeOk]
  have happ : allF (fun c e => allF apartRaw e c) (afterFrame (afterFrame w))
      (afterFrame (afterFrame w)) = T.all fun e => T.all (apartOk e) :=
    allF_decode hT fun _ _ he => allF_decode hT fun _ _ he' => by
      rw [apartRaw, apartOk, ← sidesOf_decode he, ← sidesOf_decode he', sidesOf_def, sidesOf_def]
  rw [checkRaw, hlen, hjob, hpair, keysRaw_eq hT, Option.some.inj ht, happ]
  rfl

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  -- The job check, on `delimit c ++ delimit d ++ e`.
  have hJob : IsPolyTime fun s =>
      jobRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hE : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
    have es := (hE.comp hA).comp hF
    have ef := ((hE.comp hA).comp hA).comp hF
    have eμ := ((hE.comp hA).comp hA).comp hA
    exact combine Bool.and (combine Bool.and (polyNatEq (polyEncodeAdd es (hA.comp hF)) ef)
      (polyNotB (polyNatLt (hF.comp hA) ef))) (polyNatLt eμ (hF.comp hF))
  -- The time check, on `delimit T ++ p`.
  have hTime : IsPolyTime fun s => timeRaw (firstFrame s) (afterFrame s) := by
    have ga := polyFrameAt (hA.comp hF) hF
    have gb := polyFrameAt (hA.comp hA) hF
    exact polyNotB (polyNatLt (gb.comp (hA.comp hF)) (ga.comp ((hA.comp hA).comp hF)))
  -- The pair check, on `delimit (delimit d ++ delimit R ++ T) ++ p`.
  have hPair : IsPolyTime fun s => (fun c p => rankRaw (delimit (firstFrame c) ++
      firstFrame (afterFrame c)) p && timeRaw (afterFrame (afterFrame c)) p)
        (firstFrame s) (afterFrame s) := by
    have h₁ : IsPolyTime fun s => rankRaw (delimit (firstFrame (firstFrame s)) ++
        firstFrame (afterFrame (firstFrame s))) (afterFrame s) := by
      have h := (polyPack (polyPack (hF.comp hF) ((hF.comp hA).comp hF)) hA).comp isPolyTime_rankRaw
      simpa [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
    have h₂ : IsPolyTime fun s =>
        timeRaw (afterFrame (afterFrame (firstFrame s))) (afterFrame s) := by
      have h := (polyPack ((hF.comp hA).comp hA) hA).comp hTime
      simpa [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
    exact combine Bool.and h₁ h₂
  have hKey : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hApart : IsPolyTime fun s => apartRaw (firstFrame s) (afterFrame s) := by
    have q := hF.comp hF
    have q' := hA.comp hF
    have μ := ((hF.comp hA).comp hA).comp hA
    have μ' := ((hA.comp hA).comp hA).comp hA
    have s₁ := (hF.comp hA).comp hF
    have f₁ := ((hF.comp hA).comp hA).comp hF
    have s₂ := (hA.comp hA).comp hF
    have f₂ := ((hA.comp hA).comp hA).comp hF
    exact combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyNatLt q q'))
      (polyNotB (polyNatEq μ μ'))) (polyNotB (polyNatLt s₂ f₁))) (polyNotB (polyNatLt s₁ f₂))
  have hInner : IsPolyTime fun s =>
      (fun c e => allF apartRaw e c) (firstFrame s) (afterFrame s) := polyAllF hApart hA hF
  have hd := hX.comp hF
  have hP := (hX.comp hA).comp hF
  have hmD := (hX.comp hA).comp hA
  have ht := hW.comp hF
  have hR := (hW.comp hA).comp hF
  have hT := (hW.comp hA).comp hA
  have htrue : IsPolyTime fun s => (fun _ _ _ => true : List Bool → List Bool → List Bool → Bool)
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    hnil.comp polyIsEmpty
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 htrue hnil hR hd) (polyAll2 hJob hmD hd hT))
    (polyAllF hPair (polyPack hd (polyPack hR hT)) hP))
    (combine Bool.or (hT.comp polyIsEmpty) (polyAll2 hKey hnil hT
      (polyAppend (hT.comp hA) ((polyAppend (ht.comp polyDelimit)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false, false])).comp
          polyDelimit)))))
    (polyAllF hInner hT hT)

/-! ### Membership -/

/-- **PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceMultiprocessorScheduling_mem_NP :
    precedenceMultiprocessorSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  have hinst : PolyDecodable PrecedenceMultiprocessorSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
          polyDecodable_nat)))))
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ PrecedenceMultiprocessorSchedulingFeasible i) (fun x => ?_)
    checkRaw_eq hinst hcert polyCheckRaw (Polynomial.C 300 * (Polynomial.X + 1) ^ 2)
    (fun _ _ h => check_sound h) (fun x _ hx hP => ?_)
  · unfold precedenceMultiprocessorSchedulingDec
    cases bitDecode (α := PrecedenceMultiprocessorSchedulingInstance) x <;> simp
  · obtain ⟨c, hc, hb⟩ := check_complete hP.1 hP.2
    exact ⟨c, hc, by simpa using length_certificate_le hx hb⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
