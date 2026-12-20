/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDatesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.BinaryNatEncoding

/-!
# TWO-MACHINE FLOW SHOP WITH RELEASE DATES belongs to NP

This module proves `twoMachineFlowShopReleaseDates_mem_NP`: the decision problem TWO-MACHINE FLOW
SHOP WITH RELEASE DATES (F2|r_j|C_max) belongs to NP.

A certificate is a schedule, one row of start times `σ(M₁, j), σ(M₂, j)` per job, in the format of
the certificates of FLOW-SHOP SCHEDULING. The check `checkD` asks that the instance has two
processors and then:

* when the bound `K` is `0`, that every job has two tasks of length `0` and every release date is
  `0`, so that the schedule that starts everything at time `0` is feasible and the certificate
  plays no role;
* when `K` is positive, that FLOW-SHOP SCHEDULING's verifier accepts the schedule for the instance
  without its release dates, which by `FlowShopScheduling.Verification.check_iff` and
  `FlowShopScheduling.Verification.outerD_iff` gives the three schedule conditions, and that every
  release date is at most the start of its job's first task.

FLOW-SHOP SCHEDULING's verifier needs a positive deadline, hence the separate case `K = 0`. The
raw check `checkRaw` runs FLOW-SHOP SCHEDULING's public verifier
`FlowShopScheduling.Verification.check` (polynomial-time by
`FlowShopScheduling.Verification.isPolyTime_check`) and loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`; `checkRaw_eq` relates it to `checkD`. A schedule
of a yes-instance starts every task no later than the bound, so its certificate has at most
`13 (|x| + 1)²` bits on an encoding `x` of the instance.

Source: derived here.
-/

/-! ### Generic verifier lemmas -/

-- Generic lemmas about decoding, encoding lengths and verifiers in NP-membership proofs. They are
-- kept verbatim, as private declarations, so that an import can replace them once they are
-- available publicly. `size_decodeNat_le` is the private lemma of the same name of
-- `ConjunctiveBooleanQueryMemNP.lean`, `length_bitEncode_list_le` is a copy of the private
-- `list_encode_le` of
-- `CSLibExt/Complexity/Parameterized/PermutationConsensusBlockMedian/Internal/Certificate.lean`,
-- and `verifier` and its lemmas generalize the private `verify` layer of
-- `ConjunctiveBooleanQueryMemNP.lean`.

namespace Cslib.Complexity.PolynomialEncoding.NPVerifier

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-- A bit string is empty exactly when its binary value is `0`. -/
private theorem isEmpty_eq_decide_decodeNat_eq_zero (p : List Bool) :
    p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, decodeNat_eq_zero_iff]

/-- **The size of a decoded number.** The number $n$ that a bit string $p$ encodes has at most
$|p| + 1$ binary digits. -/
public theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- The encoding of a list whose entries have encodings of at most `m` bits has at most
`|x| (2 m + 1)` bits. -/
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (x : List α) (m : ℕ)
    (h : ∀ a ∈ x, (bitEncode a).length ≤ m) : (bitEncode x).length ≤ x.length * (2 * m + 1) := by
  induction x with
  | nil =>
    change 0 ≤ 0 * (2 * m + 1)
    omega
  | cons a x ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change (delimit (bitEncode a) ++ bitEncode x).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- **The verifier of a raw check.** On a raw instance `x` and a raw certificate `w`, it accepts
when `x` decodes as an element of `α`, `w` as an element of `β`, and the raw check `R` accepts
`x` and `w`. -/
private def verifier (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && R q.1 q.2

/-- On components that decode, the verifier is the raw check. -/
private theorem verifier_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) {x w : List Bool} {i : α} {c : β}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verifier α β R (x, w) = R x w := by
  simp [verifier, hx, hw]

/-- The verifier rejects an instance that does not decode. -/
private theorem verifier_of_decode_none_left {α : Type} (β : Type) [BitstringEncoding α]
    [BitstringEncoding β] (R : List Bool → List Bool → Bool) {x : List Bool}
    (hx : bitDecode (α := α) x = none) (w : List Bool) : verifier α β R (x, w) = false := by
  simp [verifier, hx]

/-- The verifier rejects a certificate that does not decode. -/
private theorem verifier_of_decode_none_right (α : Type) {β : Type} [BitstringEncoding α]
    [BitstringEncoding β] (R : List Bool → List Bool → Bool) {w : List Bool}
    (hw : bitDecode (α := β) w = none) (x : List Bool) : verifier α β R (x, w) = false := by
  simp [verifier, hw]

/-- **The verifier is polynomial-time** when decoding `α` and `β` is and the raw check is,
uniformly in polynomial-time maps that give its two arguments. -/
private theorem isPolyTime_verifier {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {R : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) :
    IsPolyTime (verifier α β R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hR hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifier]

/-- **Membership in NP from a check on decoded values.** Let `L` accept exactly the bit strings
that decode to an element `i` of `α` with `P i`. Let the raw check `R` be polynomial-time and,
on components that decode to `i` and `c`, agree with a check `check i c`. If every `i` with an
accepted certificate has `P i` (soundness), and every `i` with `P i` decoded from `x` has an
accepted certificate whose encoding has at most `q(|x|)` bits (completeness), then `L` belongs
to NP. -/
private theorem mem_NP_of_check {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : DecisionProblem} {P : α → Prop}
    (hL : ∀ x, L x = true ↔ ∃ i, bitDecode (α := α) x = some i ∧ P i)
    {check : α → β → Bool} {R : List Bool → List Bool → Bool}
    (hR : ∀ {x w : List Bool} {i : α} {c : β}, bitDecode x = some i → bitDecode w = some c →
      R x w = check i c)
    (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hpoly : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s))
    (q : Polynomial ℕ) (hsound : ∀ i c, check i c = true → P i)
    (hcomplete : ∀ x i, bitDecode x = some i → P i →
      ∃ c : β, check i c = true ∧ (bitEncode c).length ≤ q.eval x.length) :
    L ∈ Cslib.Complexity.NP := by
  refine ⟨q, verifier α β R, isPolyTime_verifier hα hβ hpoly, fun x => ?_⟩
  rw [hL]
  constructor
  · rintro ⟨i, hx, hP⟩
    obtain ⟨c, hc, hlen⟩ := hcomplete x i hx hP
    refine ⟨bitEncode c, hlen, ?_⟩
    rw [verifier_of_decode R hx (bitDecode_bitEncode c), hR hx (bitDecode_bitEncode c)]
    exact hc
  · rintro ⟨w, -, hv⟩
    cases hx : bitDecode (α := α) x with
    | none =>
      rw [verifier_of_decode_none_left β R hx] at hv
      exact absurd hv Bool.false_ne_true
    | some i =>
      cases hw : bitDecode (α := β) w with
      | none =>
        rw [verifier_of_decode_none_right α R hw] at hv
        exact absurd hv Bool.false_ne_true
      | some c =>
        rw [verifier_of_decode R hx hw, hR hx hw] at hv
        exact ⟨i, rfl, hsound i c hv⟩

end Cslib.Complexity.PolynomialEncoding.NPVerifier

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair)
open Cslib.Complexity.PolynomialEncoding.NPVerifier
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open FlowShopScheduling (len)
open FlowShopScheduling.Verification (check check_iff isPolyTime_check outerD outerD_iff localD
  localD_iff pairD pairD_iff)

/-! ### The check on decoded instances -/

/-- A job `row` of two tasks of length `0` with release date `r = 0`. -/
private def zeroJob (row : List ℕ) (r : ℕ) : Bool :=
  decide (row.length = 2) && row.all (fun a => decide (a = 0)) && decide (r = 0)

/-- A release date `r` at most the start of the first task of the job's schedule row `row`. -/
private def releaseOK (r : ℕ) (row : List ℕ) : Bool := decide (r ≤ row.headD 0)

/-- The check of a schedule `sched` against a decoded instance `((m, jobs, K), rel)`. -/
private def checkD (i : TwoMachineFlowShopReleaseDatesInstance) (sched : List (List ℕ)) : Bool :=
  decide (i.1.1 = 2) &&
    if i.1.2.2 = 0 then
      decide (i.1.2.1.length = i.2.length) && (i.1.2.1.zip i.2).all fun p => zeroJob p.1 p.2
    else
      (decide (0 < i.1.1) && decide (0 < i.1.2.2) && outerD i.1.1 i.1.2.2 i.1.2.1 sched) &&
        (decide (i.2.length = sched.length) && (i.2.zip sched).all fun p => releaseOK p.1 p.2)

private theorem getElem_mem_zip {α β : Type} (l₁ : List α) (l₂ : List β) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : (l₁[i], l₂[i]) ∈ l₁.zip l₂ := by
  have hi : i < (l₁.zip l₂).length := by simp [h₁, h₂]
  simpa [List.getElem_zip] using List.getElem_mem hi

/-- **Soundness.** A schedule that passes the check gives a well-formed, feasible instance. -/
private theorem check_sound {i : TwoMachineFlowShopReleaseDatesInstance} {sched : List (List ℕ)}
    (h : checkD i sched = true) :
    WellFormed i ∧ TwoMachineFlowShopReleaseDatesFeasible i := by
  obtain ⟨⟨m, jobs, D⟩, rel⟩ := i
  simp only [checkD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  by_cases hD : D = 0
  · -- The bound is `0`: every task length and release date is `0`, and the zero schedule works.
    subst hD
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hlen, hz⟩ := h
    have hjob : ∀ (j : ℕ) (hj : j < jobs.length), jobs[j].length = 2 ∧
        (∀ a ∈ jobs[j], a = 0) ∧ rel[j]'(hlen ▸ hj) = 0 := by
      intro j hj
      have := hz _ (getElem_mem_zip jobs rel hj (hlen ▸ hj))
      simpa [zeroJob, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] using this
    refine ⟨⟨rfl, fun job hjb => ?_, hlen.symm⟩, ⟨fun _ _ => 0, fun p j => ?_, fun p j k _ => ?_,
      fun p hp j => ?_, fun p _ j => ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjb
      exact (hjob j hj).1
    · -- Every task length is `0`.
      have hl : len (2, jobs, 0) p j = 0 := by
        simp only [len, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
          Option.getD_some]
        rcases h' : jobs[j.1][p.1]? with _ | a
        · rfl
        · exact (hjob j j.isLt).2.1 a (List.mem_of_getElem? h')
      simp [hl]
    · left
      have hl : len (2, jobs, 0) p j = 0 := by
        simp only [len, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
          Option.getD_some]
        rcases h' : jobs[j.1][p.1]? with _ | a
        · rfl
        · exact (hjob j j.isLt).2.1 a (List.mem_of_getElem? h')
      simp [hl]
    · have hl : len (2, jobs, 0) p j = 0 := by
        simp only [len, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
          Option.getD_some]
        rcases h' : jobs[j.1][p.1]? with _ | a
        · rfl
        · exact (hjob j j.isLt).2.1 a (List.mem_of_getElem? h')
      simp [hl]
    · have hj : j.1 < rel.length := hlen ▸ j.isLt
      change rel.getD j 0 ≤ 0
      rw [List.getD_eq_getElem _ _ hj, (hjob j j.isLt).2.2]
  · -- The bound is positive: FLOW-SHOP SCHEDULING's conditions on the schedule rows.
    simp only [hD, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨-, -⟩, ho⟩, hrl, hrel⟩ := h
    rw [outerD_iff] at ho
    obtain ⟨hsl, hloc, hpair⟩ := ho
    have hloc' := fun j hj => (localD_iff D none _ _ 2).mp (hloc j hj)
    have hjl : ∀ job ∈ jobs, job.length = 2 := by
      intro job hjb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjb
      have := (hloc' j hj).1
      rwa [List.getD_eq_getElem _ _ hj] at this
    refine ⟨⟨rfl, hjl, show rel.length = jobs.length by omega⟩,
      ⟨fun p j => (sched.getD j []).getD p 0, fun p j => ?_,
      fun p j k hjk => ?_, fun p hp j => ?_, fun p hp0 j => ?_⟩⟩
    · exact (hloc' j j.isLt).2.2.1 p p.isLt
    · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := (pairD_iff _ _ _ _).mp (hpair j k hlt k.isLt)
        have hl : (jobs.getD j []).length = 2 :=
          hjl _ (List.getD_eq_getElem _ _ j.isLt ▸ List.getElem_mem j.isLt)
        exact this.2.2.2 p (by rw [hl]; exact p.isLt)
      · have := (pairD_iff _ _ _ _).mp (hpair k j hgt j.isLt)
        have hl : (jobs.getD k []).length = 2 :=
          hjl _ (List.getD_eq_getElem _ _ k.isLt ▸ List.getElem_mem k.isLt)
        exact (this.2.2.2 p (by rw [hl]; exact p.isLt)).symm
    · exact (hloc' j j.isLt).2.2.2.1 p hp
    · have hj0 : j.1 < jobs.length := j.isLt
      have hj : j.1 < rel.length := by omega
      have hjs : j.1 < sched.length := by omega
      have := hrel _ (getElem_mem_zip rel sched hj hjs)
      simp only [releaseOK, decide_eq_true_eq] at this
      change rel.getD j 0 ≤ (sched.getD j []).getD p 0
      rw [hp0, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjs]
      cases h : sched[j.1] with
      | nil => simp [h] at this ⊢; omega
      | cons a l => simpa [h] using this

/-- **Completeness.** A well-formed instance with a feasible schedule `σ` passes the check with the
rows of `σ`. -/
private theorem check_complete {i : TwoMachineFlowShopReleaseDatesInstance} (hw : WellFormed i)
    {σ : Fin i.1.1 → Fin i.1.2.1.length → ℕ}
    (h1 : ∀ p j, σ p j + len i.1 p j ≤ i.1.2.2)
    (h2 : ∀ p j k, j ≠ k → σ p j + len i.1 p j ≤ σ p k ∨ σ p k + len i.1 p k ≤ σ p j)
    (h3 : ∀ (p : Fin i.1.1) (hp : p.1 + 1 < i.1.1) j, σ p j + len i.1 p j ≤ σ ⟨p.1 + 1, hp⟩ j)
    (h4 : ∀ (p : Fin i.1.1), p.1 = 0 → ∀ j : Fin i.1.2.1.length, i.2.getD j 0 ≤ σ p j) :
    checkD i (List.ofFn fun j => List.ofFn fun p => σ p j) = true := by
  obtain ⟨⟨m, jobs, D⟩, rel⟩ := i
  obtain ⟨hm, hjl, hrl⟩ := hw
  dsimp only at hm hjl hrl σ h1 h2 h3 h4 ⊢
  subst hm
  generalize hrows :
    (List.ofFn fun (j : Fin jobs.length) => List.ofFn fun (p : Fin 2) => σ p j) = rows
  have hrl' : rows.length = jobs.length := by rw [← hrows, List.length_ofFn]
  have hrow : ∀ (j : Fin jobs.length), rows.getD j [] = List.ofFn fun (p : Fin 2) => σ p j := by
    intro j
    rw [← hrows, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
      List.getElem_ofFn]
  have hent : ∀ (p : Fin 2) (j : Fin jobs.length), (rows.getD j []).getD p 0 = σ p j := by
    intro p j
    rw [hrow, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact p.isLt),
      List.getElem_ofFn]
  have hlen : ∀ (p : Fin 2) (j : Fin jobs.length),
      len (2, jobs, D) p j = (jobs.getD j []).getD p 0 := fun _ _ => rfl
  have hjobl : ∀ (j : Fin jobs.length), (jobs.getD j []).length = 2 := fun j =>
    hjl _ (List.getD_eq_getElem _ _ j.isLt ▸ List.getElem_mem j.isLt)
  simp only [checkD, decide_true, Bool.true_and]
  by_cases hD : D = 0
  · subst hD
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hrl.symm, fun q hq => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    have hk1 : k < jobs.length := by simp at hk; omega
    have hk2 : k < rel.length := by simp at hk; omega
    simp only [List.getElem_zip, zeroJob, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    have hjk := hjobl ⟨k, hk1⟩
    rw [List.getD_eq_getElem _ _ hk1] at hjk
    refine ⟨⟨hjk, fun a ha => ?_⟩, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
      have := h1 ⟨p, by omega⟩ ⟨k, hk1⟩
      rw [hlen, List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hp] at this
      omega
    · have h4' := h4 ⟨0, by omega⟩ rfl ⟨k, hk1⟩
      have h1' := h1 ⟨0, by omega⟩ ⟨k, hk1⟩
      rw [List.getD_eq_getElem _ _ hk2] at h4'
      omega
  · simp only [hD, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by omega, by omega⟩, (outerD_iff 2 D jobs rows).mpr ⟨hrl', fun j hj => ?_,
      fun j k hjk hk => ?_⟩⟩, by omega, fun q hq => ?_⟩
    · -- The local conditions of job `j`.
      refine (localD_iff D none _ _ 2).mpr ⟨hjobl ⟨j, hj⟩, by rw [hrow ⟨j, hj⟩]; simp,
        fun p hp => ?_, fun p hp => ?_, fun v hv => absurd hv (by simp)⟩
      · have := h1 ⟨p, hp⟩ ⟨j, hj⟩
        rwa [hlen, ← hent ⟨p, hp⟩ ⟨j, hj⟩] at this
      · have := h3 ⟨p, by omega⟩ hp ⟨j, hj⟩
        rwa [hlen, ← hent ⟨p, by omega⟩ ⟨j, hj⟩, ← hent ⟨p + 1, hp⟩ ⟨j, hj⟩] at this
    · -- Jobs `j` and `k` do not overlap.
      have hj : j < jobs.length := by omega
      have hl : (jobs.getD j []).length = 2 := hjobl ⟨j, hj⟩
      refine (pairD_iff _ _ _ _).mpr ⟨by rw [hrow ⟨j, hj⟩, hl]; simp,
        by rw [hjobl ⟨k, hk⟩, hl], by rw [hrow ⟨k, hk⟩, hl]; simp, fun p hp => ?_⟩
      rw [hl] at hp
      have hne : (⟨j, hj⟩ : Fin jobs.length) ≠ ⟨k, hk⟩ := fun h => by
        simp only [Fin.mk.injEq] at h
        omega
      have := h2 ⟨p, hp⟩ ⟨j, hj⟩ ⟨k, hk⟩ hne
      rwa [hlen, hlen, ← hent ⟨p, hp⟩ ⟨j, hj⟩, ← hent ⟨p, hp⟩ ⟨k, hk⟩] at this
    · -- Every release date is at most the start of its job's first task.
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
      have hk1 : k < rel.length := by simp at hk; omega
      have hk2 : k < jobs.length := by omega
      simp only [List.getElem_zip, releaseOK, decide_eq_true_eq]
      have h4' := h4 0 rfl ⟨k, hk2⟩
      rw [List.getD_eq_getElem _ _ hk1] at h4'
      have hkr : k < rows.length := by omega
      have he : rows[k].headD 0 = σ 0 ⟨k, hk2⟩ := by
        rw [← List.getD_eq_getElem _ [] hkr, hrow ⟨k, hk2⟩, List.ofFn_succ]
        rfl
      rw [he]
      exact h4'

/-! ### The check on raw bit strings -/

/-- A raw job row `row` of two tasks of length `0` with raw release date `r` of value `0` (the
empty bit string), where `two` is the raw number `2`. -/
private def zeroJobRaw (two row r : List Bool) : Bool :=
  frameCountEq two row && allF (fun _ v => v.isEmpty) [] row && r.isEmpty

/-- A raw release date `r` at most the start of the first task of the raw schedule row `row`. -/
private def releaseRaw (r row : List Bool) : Bool :=
  !decide (decodeNat (firstFrame row) < decodeNat r)

/-- The check on a raw instance `x = delimit X ++ R`, with a raw FLOW-SHOP SCHEDULING instance
`X = delimit m ++ (delimit J ++ K)` and raw release dates `R`, and a raw schedule `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame x)) = 2) &&
    if (afterFrame (afterFrame (firstFrame x))).isEmpty then
      all2 zeroJobRaw (encodeNat 2) (firstFrame (afterFrame (firstFrame x))) (afterFrame x)
    else
      check (firstFrame x) w && all2 (fun _ r row => releaseRaw r row) [] (afterFrame x) w

-- The first frame of a raw list of numbers has the value of the list's first entry; the private
-- `firstFrame_decode` of `MinimumEquivalentDigraphMemNP.lean` states the same.
private theorem decodeNat_firstFrame {r : List Bool} {row : List ℕ}
    (h : bitDecode r = some row) : decodeNat (firstFrame r) = row.headD 0 := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps]
  cases ps with
  | nil => rfl
  | cons p ps => simp [firstFrame_delimit]

/-- On a decoded instance and schedule, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TwoMachineFlowShopReleaseDatesInstance}
    {sched : List (List ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some sched) :
    checkRaw x w = checkD i sched := by
  obtain ⟨⟨m, jobs, D⟩, rel⟩ := i
  obtain ⟨hX, hR⟩ := decode_pair_fields hx
  obtain ⟨hM, hJD⟩ := decode_pair_fields hX
  obtain ⟨hJ, hD⟩ := decode_pair_fields hJD
  have em : decodeNat (firstFrame (firstFrame x)) = m := Option.some.inj hM
  have ed : decodeNat (afterFrame (afterFrame (firstFrame x))) = D := Option.some.inj hD
  unfold checkRaw checkD
  rw [em, isEmpty_eq_decide_decodeNat_eq_zero, ed]
  by_cases hD0 : D = 0
  · simp only [hD0, decide_true, ↓reduceIte]
    congr 1
    refine all2_decode hJ hR fun rowR rR row r hrow hr => ?_
    have hz : allF (fun _ v => v.isEmpty) [] rowR = row.all fun a => decide (a = 0) :=
      allF_decode hrow fun b a hb => by
        rw [isEmpty_eq_decide_decodeNat_eq_zero, (Option.some.inj hb : decodeNat b = a)]
    rw [zeroJobRaw, frameCountEq_decode hrow, Computability.decode_encodeNat, hz,
      isEmpty_eq_decide_decodeNat_eq_zero, (Option.some.inj hr : decodeNat rR = r), zeroJob]
  · simp only [hD0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hc : check (firstFrame x) w =
        (decide (0 < m) && decide (0 < D) && outerD m D jobs sched) := by
      rw [Bool.eq_iff_iff, check_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨m', jobs', D', sched', h1, h2, hm, hD', ho⟩
        rw [hX] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        have : sched' = sched := Option.some.inj (h2.symm.trans hw)
        subst this
        exact ⟨⟨hm, hD'⟩, ho⟩
      · rintro ⟨⟨hm, hD'⟩, ho⟩
        exact ⟨m, jobs, D, sched, hX, hw, hm, hD', ho⟩
    rw [hc, all2_decode (Q := fun r row => releaseOK r row) hR hw fun rR rowR r row hr hrow => by
      rw [releaseRaw, decodeNat_firstFrame hrow, (Option.some.inj hr : decodeNat rR = r),
        releaseOK, Bool.eq_iff_iff]
      simp [not_lt]]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX1 := hX.comp hF
  have hM := hX1.comp hF
  have hJ := (hX1.comp hA).comp hF
  have hDr := (hX1.comp hA).comp hA
  have hR := hX.comp hA
  have h2 : IsPolyTime fun s => decide (decodeNat (firstFrame (firstFrame (X s))) = 2) := by
    simpa [Computability.decode_encodeNat] using polyNatEq hM (polyConst (encodeNat 2))
  have hZ : IsPolyTime fun s => zeroJobRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq hF (hA.comp hF))
      (polyAllF (P := fun _ v => v.isEmpty) (hA.comp polyIsEmpty) (polyConst []) (hA.comp hF)))
      ((hA.comp hA).comp polyIsEmpty)
  have hRel : IsPolyTime fun s => releaseRaw (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (polyNatLt ((hA.comp hA).comp hF) (hA.comp hF))
  have hchk : IsPolyTime fun s => check (firstFrame (X s)) (W s) :=
    (polyPair hX1 hW).comp isPolyTime_check
  exact combine Bool.and h2 (polyIteB (hDr.comp polyIsEmpty)
    (polyAll2 hZ (polyConst (encodeNat 2)) hJ hR)
    (combine Bool.and hchk
      (polyAll2 (P := fun _ r row => releaseRaw r row) hRel (polyConst []) hR hW)))

/-! ### The certificate is short -/

/-- **The certificate is short.** The rows of a schedule of a two-processor instance whose start
times are at most the bound have at most `13 (|x| + 1)²` bits on an encoding `x` of the instance. -/
private theorem length_rows_le {x : List Bool} {i : TwoMachineFlowShopReleaseDatesInstance}
    (hx : bitDecode x = some i) (hm : i.1.1 = 2) {σ : Fin i.1.1 → Fin i.1.2.1.length → ℕ}
    (hσ : ∀ p j, σ p j ≤ i.1.2.2) :
    (bitEncode (List.ofFn fun j => List.ofFn fun p => σ p j)).length ≤
      13 * (x.length + 1) ^ 2 := by
  obtain ⟨⟨m, jobs, D⟩, rel⟩ := i
  dsimp only at hm σ hσ ⊢
  subst hm
  obtain ⟨X1, Rr, rfl, hX1, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Mr, Y, rfl, -, hY⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hX1
  obtain ⟨Jr, Dr, rfl, hJr, hDr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hY
  have ed : decodeNat Dr = D := Option.some.inj hDr
  have hjobs : jobs.length ≤ Jr.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hJr
  have hsize : ∀ p j, (σ p j).size ≤ Dr.length + 1 := fun p j =>
    (Nat.size_le_size (hσ p j)).trans (ed ▸ size_decodeNat_le Dr)
  have hrow : ∀ a ∈ List.ofFn (fun (j : Fin jobs.length) => List.ofFn fun (p : Fin 2) => σ p j),
      (bitEncode a).length ≤ 2 * (2 * (Dr.length + 1) + 1) := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
      (List.ofFn fun (p : Fin 2) => σ p j) (Dr.length + 1) (fun b hb => by
        obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hb
        exact hsize p j)
    simpa using this
  have hL := length_bitEncode_list_le _ _ hrow
  rw [List.length_ofFn] at hL
  simp only [List.length_append, length_delimit] at hjobs ⊢
  generalize hn : 2 * (2 * Mr.length + 1 + (2 * Jr.length + 1 + Dr.length)) + 1 + Rr.length = L
  have h5 : jobs.length * (2 * (2 * (2 * (Dr.length + 1) + 1)) + 1) ≤ L * (8 * L + 13) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### Membership in NP -/

/-- **TWO-MACHINE FLOW SHOP WITH RELEASE DATES (F2|r_j|C_max) belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineFlowShopReleaseDates_mem_NP :
    twoMachineFlowShopReleaseDatesDec ∈ Cslib.Complexity.NP := by
  classical
  have hinst : PolyDecodable TwoMachineFlowShopReleaseDatesInstance :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
      (polyDecodable_list polyDecodable_nat)
  have hcert : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_check (α := TwoMachineFlowShopReleaseDatesInstance) (β := List (List ℕ))
    (P := fun i => WellFormed i ∧ TwoMachineFlowShopReleaseDatesFeasible i) (fun x => ?_)
    (fun hx hw => checkRaw_eq hx hw) hinst hcert polyCheckRaw
    (Polynomial.C 13 * (Polynomial.X + 1) ^ 2) (fun i c h => check_sound h) ?_
  · unfold twoMachineFlowShopReleaseDatesDec
    cases bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) x <;> simp
  · rintro x i hx ⟨hw, σ, h1, h2, h3, h4⟩
    refine ⟨_, check_complete hw h1 h2 h3 h4, ?_⟩
    simpa using length_rows_le hx hw.1 fun p j => (Nat.le_add_right _ _).trans (h1 p j)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates
