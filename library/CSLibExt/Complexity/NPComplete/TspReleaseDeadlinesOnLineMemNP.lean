/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Pairwise

/-!
# TSP WITH RELEASE TIMES AND DEADLINES ON A LINE belongs to NP

A schedule executes job `a` at time `t a`. Ordering the jobs by their times shows that times `t`
inside the windows come from a feasible schedule exactly when every job `a` is reachable from
`x*` by time `t a`, and every job `b` with `t a ≤ t b` is reachable from job `a` at time `t a` by
time `t b`, that is, `t a + |x_a - x_b| ≤ t b` (`reach_of_feasible` for one direction).

With `P = t + x` and `Q = t + (M - x)` for a bound `M` on the locations, the condition
`t a + |x_a - x_b| ≤ t b` reads `P_a ≤ P_b` and `Q_a ≤ Q_b`. So a certificate is a tuple
`(M, D₀, C)` with one record `(T, P, D, Q)` per job: the check `check i c` asks that the instance
has a job, that each record has its time `T` in the window of its job at location `x`, with
`T + x = P`, `D + x = M`, `T + D = Q`, `x* ≤ P` and `D₀ ≤ Q`, that `D₀ + x* = M`, and that any
two records with `T ≤ T'` have `P ≤ P'` and `Q ≤ Q'`. Every number is only compared or added,
never enumerated.

* `check_sound`, `check_complete`, `exists_certificate`: a passing certificate gives a well-formed
  feasible instance (its jobs sorted by time), and a well-formed feasible instance passes the
  certificate of a feasible schedule, which with `M = 2 ^ |x|` on an encoding `x` has at most
  `14 (|x| + 1)²` bits.
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, comparisons of binary numbers, and the
  SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` for each sum; `checkRaw_eq` relates
  it to `check`.
* `tspReleaseDeadlinesOnLine_mem_NP`: TSP WITH RELEASE TIMES AND DEADLINES ON A LINE belongs to NP.
  Its proof follows the proof of `conjunctiveBooleanQuery_mem_NP` in `ConjunctiveBooleanQueryMemNP`,
  and the helpers adapted from other modules are credited where they are stated.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Certificates -/

/-- The certificate `(M, D₀, C)`: a bound `M` on the locations, `D₀ = M - x*`, and the records `C`
of the jobs, in the order of the jobs. The record `(T, P, D, Q)` of a job at location `x` holds its
time `T`, `P = T + x`, `D = M - x` and `Q = T + D`. -/
private abbrev Certificate := ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)

/-! ### Helpers copied or adapted from other modules -/

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Copy of the private `polyNatAdd` of `MaximumWeightConnectedSubgraphMemNP.lean`: `a + b = c` on
-- raw payloads, decided by the SUBSET-SUM verifier on the numbers `a` and `b`, the target `c` and
-- the mask that selects both numbers.
private theorem polyNatAdd {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hin : IsPolyTime fun s => delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hin
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext s
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) =
      Cslib.Complexity.Karp.encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simp [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp only [Function.comp_apply, he]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, for a raw check `R`:
-- the instance and the certificate decode, and `R` accepts them.
private def verify (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TspReleaseDeadlinesOnLineInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && R q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, for a raw check
-- `R` that is polynomial-time on polynomial-time arguments.
private theorem polyVerify {R : List Bool → List Bool → Bool}
    (hinst : PolyDecodable TspReleaseDeadlinesOnLineInstance) (hcert : PolyDecodable Certificate)
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) :
    IsPolyTime (verify R) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hR hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Feasible schedules -/

/-- The visit `q` (a place and a time) can follow the visit `p`: the time of `p` plus the distance
between the places is at most the time of `q`. -/
private def Reach (p q : ℕ × ℕ) : Prop := p.2 + Nat.dist p.1 q.1 ≤ q.2

/-- A relation holds between consecutive entries of a list exactly when it holds on the pairs of
the list zipped with its tail. -/
private theorem isChain_iff_zip_tail {α : Type} {R : α → α → Prop} {l : List α} :
    List.IsChain R l ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2 := by
  have hz : l.zip l.tail = l.dropLast.zip l.tail := by
    rw [List.zip_eq_zip_take_min, List.dropLast_eq_take, List.length_tail,
      min_eq_right (Nat.sub_le _ _), List.take_of_length_le (l := l.tail) (by simp)]
  rw [List.isChain_iff_forall₂, List.forall₂_iff_zip, hz]
  simp only [List.length_dropLast, List.length_tail, true_and, Prod.forall]

/-- **Feasible times form a light cone.** In a feasible schedule, every job `a` is reachable from
`x*` by its time `t a`, and every job `b` with `t a ≤ t b` is reachable from job `a` at time
`t a` by time `t b`. -/
private theorem reach_of_feasible {i : TspReleaseDeadlinesOnLineInstance} {order : List ℕ}
    (hp : order.Perm (List.range (numJobs i))) {t : ℕ → ℕ}
    (hhead : ∀ a ∈ order.head?, Nat.dist i.1 (location i a) ≤ t a)
    (hzip : ∀ p ∈ order.zip order.tail,
      t p.1 + Nat.dist (location i p.1) (location i p.2) ≤ t p.2) :
    (∀ a < numJobs i, Nat.dist i.1 (location i a) ≤ t a) ∧
      ∀ a < numJobs i, ∀ b < numJobs i, t a ≤ t b →
        t a + Nat.dist (location i a) (location i b) ≤ t b := by
  let f : ℕ → ℕ × ℕ := fun a => (location i a, t a)
  -- `Reach` is transitive by the triangle inequality.
  have : Trans Reach Reach Reach := ⟨fun {p q r} h₁ h₂ => by
    have := Nat.dist.triangle_inequality p.1 q.1 r.1
    unfold Reach at h₁ h₂ ⊢
    omega⟩
  have hc : List.IsChain Reach ((i.1, 0) :: order.map f) := by
    refine List.isChain_cons.mpr ⟨fun y hy => ?_, ?_⟩
    · rw [List.head?_map] at hy
      obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hy
      simpa [Reach, f] using hhead a ha
    · rw [List.isChain_map]
      exact isChain_iff_zip_tail.mpr hzip
  obtain ⟨h0, hpw⟩ := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hc)
  have hmem : ∀ a < numJobs i, f a ∈ order.map f := fun a ha =>
    List.mem_map_of_mem (hp.mem_iff.mpr (List.mem_range.mpr ha))
  refine ⟨fun a ha => by simpa [Reach, f] using h0 _ (hmem a ha), fun a ha b hb hab => ?_⟩
  by_cases he : f a = f b
  · simp only [f, Prod.mk.injEq] at he
    rw [he.1, Nat.dist_self]
    omega
  · have : Std.Symm fun p q : ℕ × ℕ => Reach p q ∨ Reach q p := ⟨fun _ _ h => h.symm⟩
    have hpw' : (order.map f).Pairwise fun p q => Reach p q ∨ Reach q p := hpw.imp Or.inl
    rcases hpw'.forall (hmem a ha) (hmem b hb) he with h | h
    · exact h
    · simp only [Reach, f] at h
      rw [Nat.dist_comm] at h
      omega

/-! ### The check on decoded instances -/

/-- The record `e` of the job `(x, r, d)`, for `x*`, `M` and `D₀`: its time `T` lies in `[r, d]`,
`T + x = P`, `D + x = M`, `T + D = Q`, `x* ≤ P` and `D₀ ≤ Q`. -/
private def jobOk (xs M D₀ : ℕ) (job : ℕ × ℕ × ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (job.2.1 ≤ e.1) && decide (e.1 ≤ job.2.2) && decide (e.1 + job.1 = e.2.1) &&
    decide (e.2.2.1 + job.1 = M) && decide (e.1 + e.2.2.1 = e.2.2.2) && decide (xs ≤ e.2.1) &&
    decide (D₀ ≤ e.2.2.2)

/-- The records `e` and `f` with `T_e ≤ T_f` have `P_e ≤ P_f` and `Q_e ≤ Q_f`. -/
private def pairOk (e f : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (f.1 < e.1) || decide (e.2.1 ≤ f.2.1) && decide (e.2.2.2 ≤ f.2.2.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : TspReleaseDeadlinesOnLineInstance) (c : Certificate) : Bool :=
  decide (0 < i.2.length) &&
    (decide (i.2.length = c.2.2.length) &&
      (i.2.zip c.2.2).all fun p => jobOk i.1 c.1 c.2.1 p.1 p.2) &&
    decide (c.2.1 + i.1 = c.1) && c.2.2.all fun e => c.2.2.all (pairOk e)

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule:
the jobs sorted by the times of their records. -/
private theorem check_sound {i : TspReleaseDeadlinesOnLineInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ TspReleaseDeadlinesOnLineFeasible i := by
  obtain ⟨xs, jobs⟩ := i
  obtain ⟨M, D₀, C⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, hlen, hjobs⟩, hD⟩, hpair⟩ := h
  have key : ∀ a < jobs.length,
      jobOk xs M D₀ (jobs.getD a (0, 0, 0)) (C.getD a (0, 0, 0, 0)) = true := by
    intro a ha
    refine hjobs (jobs.getD a (0, 0, 0), C.getD a (0, 0, 0, 0)) ?_
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ (hlen ▸ ha)]
    exact List.mem_iff_getElem.mpr ⟨a, by simp [ha, ← hlen], by simp⟩
  have hrec : ∀ a < jobs.length, C.getD a (0, 0, 0, 0) ∈ C := fun a ha => by
    rw [List.getD_eq_getElem _ _ (hlen ▸ ha)]
    exact List.getElem_mem _
  set t : ℕ → ℕ := fun a => (C.getD a (0, 0, 0, 0)).1 with ht
  have hsort := List.pairwise_mergeSort (le := fun a b => decide (t a ≤ t b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by rcases Nat.le_total (t a) (t b) with h | h <;> simp [h])
    (List.range jobs.length)
  have hperm := List.mergeSort_perm (List.range jobs.length) (fun a b => decide (t a ≤ t b))
  refine ⟨hn, _, hperm, t, fun a ha => ?_, fun a ha => ?_, fun p hp => ?_⟩
  · have := key a ha
    simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1.1.1.1, this.1.1.1.1.1.2⟩
  · have ha' : a < jobs.length := by
      simpa using hperm.mem_iff.mp (List.mem_of_mem_head? ha)
    have := key a ha'
    simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [location, ht, Nat.dist]
    omega
  · have hp₁ : p.1 < jobs.length := by
      simpa using hperm.mem_iff.mp (List.of_mem_zip hp).1
    have hp₂ : p.2 < jobs.length := by
      simpa using hperm.mem_iff.mp (List.mem_of_mem_tail (List.of_mem_zip hp).2)
    have hle : t p.1 ≤ t p.2 := by
      simpa using isChain_iff_zip_tail.mp hsort.isChain p hp
    have h₁ := key _ hp₁
    have h₂ := key _ hp₂
    have h₃ := hpair _ (hrec _ hp₁) _ (hrec _ hp₂)
    simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₃
    simp only [location, ht, Nat.dist] at hle ⊢
    omega

/-- **Completeness.** A well-formed instance with a feasible schedule passes the certificate of
that schedule with the bound `M`, for any `M` at least `x*` and every location. Each record of that
certificate is the record `(T, T + x_a, M - x_a, T + (M - x_a))` of a job `a`, with `T ≤ d_a`. -/
private theorem check_complete {i : TspReleaseDeadlinesOnLineInstance} (hw : WellFormed i)
    (hf : TspReleaseDeadlinesOnLineFeasible i) {M : ℕ} (hxs : i.1 ≤ M)
    (hloc : ∀ a < numJobs i, location i a ≤ M) :
    ∃ C : List (ℕ × ℕ × ℕ × ℕ), C.length = numJobs i ∧ check i (M, M - i.1, C) = true ∧
      ∀ e ∈ C, ∃ a < numJobs i, e.1 ≤ deadline i a ∧ e.2.1 = e.1 + location i a ∧
        e.2.2.1 = M - location i a ∧ e.2.2.2 = e.1 + (M - location i a) := by
  obtain ⟨order, hp, t, hwin, hhead, hzip⟩ := hf
  obtain ⟨h0, hcone⟩ := reach_of_feasible hp hhead hzip
  refine ⟨(List.range (numJobs i)).map fun a =>
    (t a, t a + location i a, M - location i a, t a + (M - location i a)), by simp, ?_,
    fun e he => ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
      List.length_range]
    refine ⟨⟨⟨hw, trivial, fun p hp => ?_⟩, by omega⟩, fun e he f hf => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hk' : k < numJobs i := by simpa using hk
      have hd := h0 k hk'
      obtain ⟨hr, hdl⟩ := hwin k hk'
      have hl := hloc k hk'
      simp only [location, release, deadline, List.getD_eq_getElem _ _ hk', Nat.dist]
        at hd hr hdl hl
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range, jobOk, location,
        List.getD_eq_getElem _ _ hk', Bool.and_eq_true, decide_eq_true_eq, and_true]
      omega
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
      rw [List.mem_range] at ha hb
      have hla := hloc a ha
      have hlb := hloc b hb
      simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hab : t a ≤ t b
      · have := hcone a ha b hb hab
        simp only [Nat.dist] at this
        omega
      · omega
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact ⟨a, List.mem_range.mp ha, (hwin a (List.mem_range.mp ha)).2, rfl, rfl, rfl⟩

/-! ### The check on raw bit strings -/

/-- A raw job `δ(x) δ(r) d` and its raw record `δ(T) δ(P) δ(D) Q`, read on
`δ(δ(M) δ(x*) D₀) δ(job) e`. -/
private def jobOkRaw (c job e : List Bool) : Bool :=
  jobOk (decodeNat (firstFrame (afterFrame c))) (decodeNat (firstFrame c))
    (decodeNat (afterFrame (afterFrame c)))
    (decodeNat (firstFrame job), decodeNat (firstFrame (afterFrame job)),
      decodeNat (afterFrame (afterFrame job)))
    (decodeNat (firstFrame e), decodeNat (firstFrame (afterFrame e)),
      decodeNat (firstFrame (afterFrame (afterFrame e))),
      decodeNat (afterFrame (afterFrame (afterFrame e))))

/-- Two raw records `δ(T) δ(P) δ(D) Q`, read on `δ(e) f`: `T_f < T_e`, or `P_e ≤ P_f` and
`Q_e ≤ Q_f`. -/
private def pairOkRaw (e f : List Bool) : Bool :=
  let e' := afterFrame e
  let f' := afterFrame f
  decide (decodeNat (firstFrame f) < decodeNat (firstFrame e)) ||
    decide (decodeNat (firstFrame e') ≤ decodeNat (firstFrame f')) &&
      decide (decodeNat (afterFrame (afterFrame e')) ≤ decodeNat (afterFrame (afterFrame f')))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameLt [] (afterFrame x) &&
    all2 jobOkRaw (delimit (firstFrame w) ++ (delimit (firstFrame x) ++ firstFrame (afterFrame w)))
      (afterFrame x) (afterFrame (afterFrame w)) &&
    decide (decodeNat (firstFrame (afterFrame w)) + decodeNat (firstFrame x) =
      decodeNat (firstFrame w)) &&
    allF (fun C e => allF pairOkRaw e C) (afterFrame (afterFrame w)) (afterFrame (afterFrame w))

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TspReleaseDeadlinesOnLineInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨xs, jobs⟩ := i
  obtain ⟨M, D₀, C⟩ := c
  obtain ⟨hxs, hjobs⟩ := decode_pair_fields hx
  obtain ⟨hM, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hD, hC⟩ := decode_pair_fields hw₁
  have exs := Option.some.inj hxs
  have eM := Option.some.inj hM
  have eD := Option.some.inj hD
  -- The four numbers of a raw record that decodes.
  have hrec {e : List Bool} {r : ℕ × ℕ × ℕ × ℕ} (he : bitDecode e = some r) :
      decodeNat (firstFrame e) = r.1 ∧ decodeNat (firstFrame (afterFrame e)) = r.2.1 ∧
        decodeNat (firstFrame (afterFrame (afterFrame e))) = r.2.2.1 ∧
          decodeNat (afterFrame (afterFrame (afterFrame e))) = r.2.2.2 := by
    obtain ⟨T, P, D, Q⟩ := r
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
    obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
    exact ⟨Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₅, Option.some.inj h₆⟩
  simp only [checkRaw, check, frameLt_decode hjobs, show decodeNat [] = 0 from rfl]
  rw [all2_decode (Q := jobOk xs M D₀) hjobs hC (fun b e j r hb he => by
      obtain ⟨x', r', d'⟩ := j
      obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
      obtain ⟨hb₃, hb₄⟩ := decode_pair_fields hb₂
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hrec he
      simp only [jobOkRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hb₁,
        Option.some.inj hb₃, Option.some.inj hb₄, e₁, e₂, e₃, e₄, exs, eM, eD]),
    allF_decode (P := fun C e => allF pairOkRaw e C) (c := afterFrame (afterFrame w))
      (Q := fun e => C.all (pairOk e)) hC (fun e r he =>
        allF_decode (Q := pairOk r) hC (fun f s hf => by
          obtain ⟨e₁, e₂, -, e₄⟩ := hrec he
          obtain ⟨f₁, f₂, -, f₄⟩ := hrec hf
          simp only [pairOkRaw, pairOk, e₁, e₂, e₄, f₁, f₂, f₄])),
    exs, eM, eD]

/-! ### The raw check is polynomial-time -/

-- `a ≤ b` on raw payloads, as the negation of `b < a`.
private theorem polyNatLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  have h := polyNotB (polyNatLt hb ha)
  simp only [← decide_not, Nat.not_lt] at h
  exact h

private theorem polyJobOkRaw : IsPolyTime fun s =>
    jobOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hj := hA.comp hF
  have he := hA.comp hA
  have hM := hF.comp hF
  have hxs := (hF.comp hA).comp hF
  have hD₀ := (hF.comp hA).comp hA
  have hx := hj.comp hF
  have hr := (hj.comp hA).comp hF
  have hd := (hj.comp hA).comp hA
  have hT := he.comp hF
  have hP := (he.comp hA).comp hF
  have hD := ((he.comp hA).comp hA).comp hF
  have hQ := ((he.comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatLe hr hT) (polyNatLe hT hd))
      (polyNatAdd hT hx hP)) (polyNatAdd hD hx hM)) (polyNatAdd hT hD hQ))
    (polyNatLe hxs hP)) (polyNatLe hD₀ hQ)

private theorem polyPairOkRaw : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hTe := hF.comp hF
  have hTf := hA.comp hF
  have hPe := (hF.comp hA).comp hF
  have hPf := (hA.comp hA).comp hF
  have hQe := ((hF.comp hA).comp hA).comp hA
  have hQf := ((hA.comp hA).comp hA).comp hA
  exact combine Bool.or (polyNatLt hTf hTe)
    (combine Bool.and (polyNatLe hPe hPf) (polyNatLe hQe hQf))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC := (hW.comp hA).comp hA
  have hctx := polyPack (hW.comp hF) (polyPack (hX.comp hF) ((hW.comp hA).comp hF))
  have hRow : IsPolyTime fun s => allF pairOkRaw (afterFrame s) (firstFrame s) :=
    polyAllF polyPairOkRaw hA hF
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) (hX.comp hA))
    (polyAll2 polyJobOkRaw hctx (hX.comp hA) hC))
    (polyNatAdd ((hW.comp hA).comp hF) (hX.comp hF) (hW.comp hF)))
    (polyAllF (P := fun C e => allF pairOkRaw e C) hRow hC hC)

/-! ### The certificate is short -/

/-- The numbers of a decoded instance are below `2 ^ |x|` on an encoding `x`. -/
private theorem lt_two_pow_of_decode {x : List Bool} {i : TspReleaseDeadlinesOnLineInstance}
    (hx : bitDecode x = some i) :
    i.1 < 2 ^ x.length ∧
      ∀ a < numJobs i, location i a < 2 ^ x.length ∧ deadline i a < 2 ^ x.length := by
  obtain ⟨xs, jobs⟩ := i
  obtain ⟨p, J, rfl, hp, hJ⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hsum := sum_le_of_decode (fun j : ℕ × ℕ × ℕ => j.1.size + j.2.2.size) (fun b j hb => by
    obtain ⟨x, r, d⟩ := j
    obtain ⟨px, b', rfl, hpx, hb'⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    obtain ⟨pr, pd, rfl, -, hpd⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb'
    have h₁ := size_decodeNat_le px
    have h₂ := size_decodeNat_le pd
    rw [Option.some.inj hpx] at h₁
    rw [Option.some.inj hpd] at h₂
    simp only [List.length_append, length_delimit]
    omega) hJ
  have hs := size_decodeNat_le p
  rw [Option.some.inj hp] at hs
  simp only [List.length_append, length_delimit] at hsum ⊢
  refine ⟨Nat.size_le.mp (by omega), fun a ha => ?_⟩
  change a < jobs.length at ha
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fun j : ℕ × ℕ × ℕ =>
    j.1.size + j.2.2.size) (List.getElem_mem ha))
  simp only [location, deadline, List.getD_eq_getElem _ _ ha]
  exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩

/-- The encoding of a certificate whose numbers have at most `K` binary digits has at most
`4 K + 2 + |C| (14 K + 7)` bits. -/
private theorem length_bitEncode_le (c : Certificate) (K : ℕ) (hM : c.1.size ≤ K)
    (hD : c.2.1.size ≤ K)
    (hC : ∀ e ∈ c.2.2, e.1.size ≤ K ∧ e.2.1.size ≤ K ∧ e.2.2.1.size ≤ K ∧ e.2.2.2.size ≤ K) :
    (bitEncode c).length ≤ 4 * K + 2 + c.2.2.length * (14 * K + 7) := by
  obtain ⟨M, D₀, C⟩ := c
  have hl : (bitEncode C).length ≤ C.length * (14 * K + 7) := by
    change (((C.map bitEncode).map delimit).flatten).length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    refine (List.sum_le_length_nsmul _ (14 * K + 7) fun m hm => ?_).trans (by simp)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hC e he
    change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
      (delimit (bitEncode e.2.2.1) ++ bitEncode e.2.2.2)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  change (delimit (bitEncode M) ++ (delimit (bitEncode D₀) ++ bitEncode C)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  dsimp only at hM hD
  omega

/-- **The certificate is short.** A well-formed feasible instance with encoding `x` has a passing
certificate of at most `14 (|x| + 1)²` bits. -/
private theorem exists_certificate {x : List Bool} {i : TspReleaseDeadlinesOnLineInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : TspReleaseDeadlinesOnLineFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 14 * (x.length + 1) ^ 2 := by
  obtain ⟨hxs, hjob⟩ := lt_two_pow_of_decode hx
  obtain ⟨C, hlen, hc, hnum⟩ := check_complete hw hf (M := 2 ^ x.length) hxs.le
    (fun a ha => (hjob a ha).1.le)
  refine ⟨_, hc, ?_⟩
  have hn : numJobs i ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le (by exact hx)
  have hK : ∀ v, v < 2 * 2 ^ x.length → v.size ≤ x.length + 1 := fun v hv =>
    Nat.size_le.mpr (by rw [pow_succ]; omega)
  have hb := length_bitEncode_le (2 ^ x.length, 2 ^ x.length - i.1, C) (x.length + 1)
    (hK (2 ^ x.length) (by omega)) (hK (2 ^ x.length - i.1) (by omega)) (fun e he => by
      obtain ⟨a, ha, hd, h₂, h₃, h₄⟩ := hnum e he
      have := hjob a ha
      rw [h₂, h₃, h₄]
      exact ⟨hK _ (by omega), hK _ (by omega), hK _ (by omega), hK _ (by omega)⟩)
  dsimp only at hb
  rw [hlen] at hb
  nlinarith

/-! ### Membership in NP -/

private theorem polyDecodable_instance : PolyDecodable TspReleaseDeadlinesOnLineInstance :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
    polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))

private theorem polyDecodable_certificate : PolyDecodable Certificate :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))

/-- **TSP WITH RELEASE TIMES AND DEADLINES ON A LINE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem tspReleaseDeadlinesOnLine_mem_NP :
    tspReleaseDeadlinesOnLineDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 14 * (Polynomial.X + 1) ^ 2, verify checkRaw,
    polyVerify polyDecodable_instance polyDecodable_certificate polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := TspReleaseDeadlinesOnLineInstance) x with
  | none => simp [tspReleaseDeadlinesOnLineDec, hx, verify]
  | some i =>
    simp only [tspReleaseDeadlinesOnLineDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := exists_certificate hx hw hf
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine
