/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespanDefs

import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MPT OPEN SHOP (`OMPT||C_max`)

`satDec_polyManyOneRed_multiprocessorTaskOpenShopMakespan`: a polynomial-time many-one reduction
from SAT to `OMPT||C_max`.

SAT reduces to the binary PARTITION problem (`Partition.partition_npComplete`). A PARTITION
instance `a₀, …, a_{n-1}` with total `S > 0` is sent to the MPT open shop with three processors,
the three stages `μ_1 = {M_1}`, `μ_2 = {M_2}`, `μ_3 = {M_3}` (the classical open shop), the
bound `K = 3S`, one job `(S, S, S)`, and one job `(w, w, w)` for each nonzero doubled weight
`w = 2aⱼ` (the construction of Gonzalez and Sahni). Every processor is busy for the whole time
`3S`. The three tasks of the job `(S, S, S)` fill `[0, 3S)`, so one of them runs during
`[S, 2S)`; on that processor the other jobs fill `[0, S)` and `[2S, 3S)`, which splits the
doubled weights into two halves. Conversely, a partition gives a schedule in which the job
`(S, S, S)`, the jobs of one half and the jobs of the other half cycle through the three phases
`[0, S)`, `[S, 2S)` and `[2S, 3S)`. A total `S = 0` is sent to a fixed yes-instance, and
undecodable bit strings to an instance with no processors, which is malformed.

The doubled weights and their sum come from the PARTITION-to-SUBSET-SUM map of the library. The
jobs are emitted with a bounded loop over a unary counter, and the bound `3S` with a
finite-state scan that adds `S` and `2S` bit by bit.

Source:
T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of the ACM 23
(1976), 665-679;
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 11 (multiprocessor
tasks: the MPT open-shop model);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING, p. 241
(comment: "NP-complete in the strong sense for m arbitrary [Lenstra, 1977]", a private
communication);
D. P. Williamson, L. A. Hall, J. A. Hoogeveen, C. A. J. Hurkens, J. K. Lenstra,
S. V. Sevast'janov and D. B. Shmoys, "Short shop schedules", Operations Research 45 (1997),
288-294, doi:10.1287/opre.45.2.288;
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor
tasks", which lists `OMPT||C_max` as minimal NP-hard (strongly), crediting an unpublished
result of J. K. Lenstra.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance)
open MultiprocessorTaskOpenShopThreeMachines (MultiprocessorTaskOpenShopThreeMachinesFeasible)

section Helpers

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

/-! ### The target instance -/

-- The nonzero doubled weights.
private def items (as : List ℕ) : List ℕ := (as.map (· * 2)).filter (· != 0)

private def target (as : List ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  (3, [[0], [1], [2]], [as.sum, as.sum, as.sum] :: (items as).map (fun c => [c, c, c]),
    3 * as.sum)

-- An instance with no processors: malformed.
private def noInstance : MultipurposeFlowShopThreeJobsInstance := (0, [], [], 1)

private theorem sum_items (as : List ℕ) : (items as).sum = as.sum * 2 := by
  rw [items, List.sum_filter_bne_zero]
  simpa using List.sum_map_mul_right as id 2

private theorem pos_items (as : List ℕ) {j : ℕ} (hj : j < (items as).length) :
    0 < (items as).getD j 0 := by
  have hm : (items as)[j] ∈ (as.map (· * 2)).filter (· != 0) := List.getElem_mem hj
  rw [List.mem_filter, bne_iff_ne] at hm
  rw [List.getD_eq_getElem _ _ hj]
  exact Nat.pos_of_ne_zero hm.2

private theorem stagesWellFormed_three : StagesWellFormed 3 [[0], [1], [2]] :=
  ⟨by simp, by simp, by decide⟩

private theorem wellFormed_target (as : List ℕ) : WellFormed (target as) := by
  refine ⟨by simp [target], stagesWellFormed_three, ?_⟩
  intro job hj
  simp only [target, List.mem_cons, List.mem_map] at hj
  rcases hj with rfl | ⟨c, -, rfl⟩ <;> rfl

private theorem disjoint_of_sep {s t a b : ℕ} (h : s + a ≤ t ∨ t + b ≤ s) :
    Disjoint (Finset.Ico s (s + a)) (Finset.Ico t (t + b)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_Ico] at hx hy
  omega

private theorem sep_of_disjoint {s t a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : Disjoint (Finset.Ico s (s + a)) (Finset.Ico t (t + b))) : s + a ≤ t ∨ t + b ≤ s := by
  rw [Finset.disjoint_left] at h
  by_contra hsep
  by_cases hst : s ≤ t
  · exact h (a := t) (Finset.mem_Ico.mpr ⟨hst, by omega⟩) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  · exact h (a := s) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

-- The length of every task of job `j`.
private def len (as : List ℕ) (j : ℕ) : ℕ :=
  if j = 0 then as.sum else (items as).getD (j - 1) 0

private theorem len_pos (as : List ℕ) (hS : 0 < as.sum) {j : ℕ}
    (hj : j < (items as).length + 1) : 0 < len as j := by
  cases j with
  | zero => simpa [len] using hS
  | succ i => simpa [len] using pos_items as (show i < (items as).length by omega)

private theorem length_target (as : List ℕ) :
    (target as).2.2.1.length = (items as).length + 1 := by
  simp [target]

private theorem processingTime_target (as : List ℕ) (j : Job (target as))
    (s : Stage (target as)) : processingTime (target as) j s = len as j := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨s, hs⟩ := s
  change s < 3 at hs
  unfold processingTime
  cases j with
  | zero =>
    simp only [target, len, List.get_eq_getElem, List.getElem_cons_zero, ↓reduceIte]
    interval_cases s <;> rfl
  | succ j =>
    have hj' : j < (items as).length := by
      simp only [target, List.length_cons, List.length_map] at hj
      omega
    simp only [target, len, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj']
    interval_cases s <;> rfl

-- Stage `s` uses exactly processor `s`.
private theorem mem_stage (as : List ℕ) (s : Stage (target as)) {k : ℕ}
    (hk : k ∈ (target as).2.1.get s) : k = s.val := by
  obtain ⟨s, hs⟩ := s
  change s < 3 at hs
  interval_cases s <;> simpa [target] using hk

private theorem self_mem_stage (as : List ℕ) (s : Stage (target as)) :
    s.val ∈ (target as).2.1.get s := by
  obtain ⟨s, hs⟩ := s
  change s < 3 at hs
  interval_cases s <;> simp [target]

-- Pairwise disjoint intervals inside `[lo, hi)` have total length at most `hi - lo`.
private theorem sum_le_of_packing (F : Finset ℕ) (σ c : ℕ → ℕ) (lo hi : ℕ)
    (hin : ∀ j ∈ F, lo ≤ σ j ∧ σ j + c j ≤ hi)
    (hdis : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → σ j + c j ≤ σ k ∨ σ k + c k ≤ σ j) :
    ∑ j ∈ F, c j ≤ hi - lo := by
  have hcard : (F.biUnion fun j => Finset.Ico (σ j) (σ j + c j)).card = ∑ j ∈ F, c j := by
    rw [Finset.card_biUnion]
    · simp
    intro j hj k hk hjk
    change Disjoint (Finset.Ico _ _) (Finset.Ico _ _)
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_Ico] at ht ht'
    rcases hdis j hj k hk hjk with h | h <;> omega
  have hsub : (F.biUnion fun j => Finset.Ico (σ j) (σ j + c j)) ⊆ Finset.Ico lo hi := by
    intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_Ico] at ht ⊢
    obtain ⟨j, hj, h1, h2⟩ := ht
    have := hin j hj
    omega
  have := Finset.card_le_card hsub
  rw [hcard, Nat.card_Ico] at this
  exact this

private theorem prefix_le (t : ℕ → ℕ) {j k : ℕ} (hjk : j < k) :
    ∑ i ∈ Finset.range j, t i + t j ≤ ∑ i ∈ Finset.range k, t i := by
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hjk)

private theorem sublist_iff_choice (as : List ℕ) (k : ℕ) :
    (∃ s : List ℕ, s.Sublist as ∧ s.sum = k) ↔
      ∃ τ : ℕ → Bool, ∑ v ∈ Finset.range as.length, (if τ v then as.getD v 0 else 0) = k := by
  induction as generalizing k with
  | nil =>
    simp only [List.sublist_nil, List.length_nil, Finset.range_zero, Finset.sum_empty]
    constructor
    · rintro ⟨s, rfl, rfl⟩
      exact ⟨fun _ => false, rfl⟩
    · rintro ⟨-, rfl⟩
      exact ⟨[], rfl, rfl⟩
  | cons a as ih =>
    rw [List.length_cons]
    simp only [Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
      · obtain ⟨τ, hτ⟩ := (ih s.sum).mp ⟨s, hs, rfl⟩
        exact ⟨fun i => if i = 0 then false else τ (i - 1), by simpa using hτ⟩
      · obtain ⟨τ, hτ⟩ := (ih r.sum).mp ⟨r, hr, rfl⟩
        refine ⟨fun i => if i = 0 then true else τ (i - 1), ?_⟩
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hτ, List.sum_cons]
        omega
    · rintro ⟨τ, rfl⟩
      obtain ⟨s, hs, hsum⟩ := (ih _).mpr ⟨fun i => τ (i + 1), rfl⟩
      cases h0 : τ 0
      · exact ⟨s, hs.cons a, by simp [hsum]⟩
      · exact ⟨a :: s, hs.cons_cons a, by simp only [List.sum_cons, hsum]; simp; omega⟩

private theorem sum_range_getD (as : List ℕ) :
    ∑ v ∈ Finset.range as.length, as.getD v 0 = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    omega

-- A choice of items with total `S`.
private def Choice (as : List ℕ) : Prop :=
  ∃ τ : ℕ → Bool, ∑ v ∈ Finset.range (items as).length,
    (if τ v then (items as).getD v 0 else 0) = as.sum

private theorem partition_iff (as : List ℕ) : Partition.PartitionFeasible as ↔ Choice as := by
  rw [Partition.feasible_iff_doubled_sublist, Choice, ← sublist_iff_choice]
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s.filter (· != 0), hs.filter _, by rw [List.sum_filter_bne_zero, he]⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans List.filter_sublist, he⟩

/-! ### From a partition to a schedule -/

-- Job `0` is in group `0`, and the item `i` (job `i + 1`) in group `1` or `2` by its side.
private def grp (τ : ℕ → Bool) (j : ℕ) : ℕ := if j = 0 then 0 else if τ (j - 1) then 1 else 2

-- The total length of the items before `i` on side `b`.
private def pre (as : List ℕ) (τ : ℕ → Bool) (b : Bool) (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range i, if τ k = b then (items as).getD k 0 else 0

-- The offset of job `j` inside its phase.
private def off (as : List ℕ) (τ : ℕ → Bool) (j : ℕ) : ℕ :=
  if j = 0 then 0 else pre as τ (τ (j - 1)) (j - 1)

-- Group `g` runs on processor `p` in phase `(p + g) % 3`.
private def sched (as : List ℕ) (τ : ℕ → Bool) (p j : ℕ) : ℕ :=
  ((p + grp τ j) % 3) * as.sum + off as τ j

private theorem pre_full (as : List ℕ) (τ : ℕ → Bool) (hτ : ∑ v ∈ Finset.range (items as).length,
    (if τ v then (items as).getD v 0 else 0) = as.sum) (b : Bool) :
    pre as τ b (items as).length = as.sum := by
  have ht : pre as τ true (items as).length = as.sum := by
    rw [← hτ]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases τ v <;> rfl
  cases b with
  | true => exact ht
  | false =>
    have hs : pre as τ true (items as).length + pre as τ false (items as).length =
        as.sum * 2 := by
      rw [← sum_items, ← sum_range_getD, pre, pre, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases τ v <;> simp
    omega

private theorem off_bound (as : List ℕ) (τ : ℕ → Bool) (hτ : ∑ v ∈ Finset.range (items as).length,
    (if τ v then (items as).getD v 0 else 0) = as.sum) (hS : 0 < as.sum) {j : ℕ}
    (hj : j < (items as).length + 1) :
    off as τ j + len as j ≤ as.sum ∧ 0 < len as j ∧ grp τ j < 3 := by
  cases j with
  | zero => simp [off, len, grp, hS]
  | succ i =>
    have hi : i < (items as).length := by omega
    have hp := prefix_le (fun k => if τ k = τ i then (items as).getD k 0 else 0) hi
    simp only [↓reduceIte] at hp
    rw [← pre, ← pre, pre_full as τ hτ] at hp
    refine ⟨?_, ?_, ?_⟩
    · simpa [off, len] using hp
    · simpa [len] using pos_items as hi
    · simp only [grp]
      split_ifs <;> omega

private theorem grp_succ_ne (τ : ℕ → Bool) (k : ℕ) : grp τ (k + 1) ≠ 0 := by
  simp only [grp, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  cases τ k <;> simp

private theorem off_sep (as : List ℕ) (τ : ℕ → Bool) {j k : ℕ} (hjk : j ≠ k)
    (hg : grp τ j = grp τ k) :
    off as τ j + len as j ≤ off as τ k ∨ off as τ k + len as k ≤ off as τ j := by
  cases j with
  | zero =>
    cases k with
    | zero => exact absurd rfl hjk
    | succ k => exact absurd (by rw [← hg]; simp [grp]) (grp_succ_ne τ k)
  | succ i =>
    cases k with
    | zero => exact absurd (by rw [hg]; simp [grp]) (grp_succ_ne τ i)
    | succ i' =>
      have hb : τ i = τ i' := by
        simp only [grp, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hg
        cases h : τ i <;> cases h' : τ i' <;> simp [h, h'] at hg ⊢
      simp only [off, len, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rcases Nat.lt_or_gt_of_ne (show i ≠ i' by omega) with hl | hl
      · have hp := prefix_le (fun k => if τ k = τ i then (items as).getD k 0 else 0) hl
        simp only [↓reduceIte] at hp
        rw [← pre, ← pre] at hp
        rw [← hb]
        exact Or.inl hp
      · have hp := prefix_le (fun k => if τ k = τ i' then (items as).getD k 0 else 0) hl
        simp only [↓reduceIte] at hp
        rw [← pre, ← pre] at hp
        rw [hb]
        exact Or.inr hp

private theorem phase_sep (S a b x y lx ly : ℕ) (ha : a < 3) (hb : b < 3) (hab : a ≠ b)
    (hx : x + lx ≤ S) (hy : y + ly ≤ S) :
    a * S + x + lx ≤ b * S + y ∨ b * S + y + ly ≤ a * S + x := by
  interval_cases a <;> interval_cases b <;> omega

private theorem sched_sep (as : List ℕ) (τ : ℕ → Bool) (hτ : ∑ v ∈ Finset.range (items as).length,
    (if τ v then (items as).getD v 0 else 0) = as.sum) (hS : 0 < as.sum) {p j k : ℕ}
    (hj : j < (items as).length + 1) (hk : k < (items as).length + 1) (hjk : j ≠ k) :
    sched as τ p j + len as j ≤ sched as τ p k ∨ sched as τ p k + len as k ≤ sched as τ p j := by
  obtain ⟨hj1, -, hj3⟩ := off_bound as τ hτ hS hj
  obtain ⟨hk1, -, hk3⟩ := off_bound as τ hτ hS hk
  unfold sched
  by_cases hg : grp τ j = grp τ k
  · rw [hg]
    generalize ((p + grp τ k) % 3) * as.sum = A
    rcases off_sep as τ hjk hg with h | h <;> omega
  · exact phase_sep _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (by omega) hj1 hk1

private theorem sched_job (as : List ℕ) (τ : ℕ → Bool) (hτ : ∑ v ∈ Finset.range (items as).length,
    (if τ v then (items as).getD v 0 else 0) = as.sum) (hS : 0 < as.sum) {p q j : ℕ}
    (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) (hj : j < (items as).length + 1) :
    sched as τ p j + len as j ≤ sched as τ q j ∨ sched as τ q j + len as j ≤ sched as τ p j := by
  obtain ⟨hj1, -, hj3⟩ := off_bound as τ hτ hS hj
  exact phase_sep _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (by omega) hj1 hj1

private theorem sched_end (as : List ℕ) (τ : ℕ → Bool) (hτ : ∑ v ∈ Finset.range (items as).length,
    (if τ v then (items as).getD v 0 else 0) = as.sum) (hS : 0 < as.sum) {p j : ℕ}
    (hj : j < (items as).length + 1) : sched as τ p j + len as j ≤ 3 * as.sum := by
  obtain ⟨hj1, -, -⟩ := off_bound as τ hτ hS hj
  unfold sched
  have ha : (p + grp τ j) % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize (p + grp τ j) % 3 = a at ha
  interval_cases a <;> omega

private theorem feasible_of_choice (as : List ℕ) (hS : 0 < as.sum) (h : Choice as) :
    MultiprocessorTaskOpenShopThreeMachinesFeasible (target as) := by
  obtain ⟨τ, hτ⟩ := h
  have hJ (j : Job (target as)) : j.val < (items as).length + 1 :=
    lt_of_lt_of_eq j.isLt (length_target as)
  have hP (p : Stage (target as)) : p.val < 3 := p.isLt
  refine ⟨fun j p => sched as τ p.val j.val, ⟨?_, ?_⟩, ?_⟩
  · intro j p q hpq
    rw [processingTime_target, processingTime_target]
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    exact disjoint_of_sep (sched_job as τ hτ hS (hP p) (hP q) hpq' (hJ j))
  · rintro j p k q hne ⟨x, hx, hx'⟩
    have hpq : p = q := Fin.ext ((mem_stage as p hx).symm.trans (mem_stage as q hx'))
    subst hpq
    have hjk : j.val ≠ k.val := fun h => hne (by rw [Fin.ext h])
    rw [processingTime_target, processingTime_target]
    exact disjoint_of_sep (sched_sep as τ hτ hS (p := p.val) (hJ j) (hJ k) hjk)
  · intro j
    unfold completionTime
    refine Finset.sup_le fun p _ => ?_
    rw [processingTime_target]
    exact sched_end as τ hτ hS (hJ j)

/-! ### From a schedule to a partition -/

private theorem middle_of_three (S a b c : ℕ)
    (hab : a + S ≤ b ∨ b + S ≤ a) (hac : a + S ≤ c ∨ c + S ≤ a) (hbc : b + S ≤ c ∨ c + S ≤ b)
    (ha : a + S ≤ 3 * S) (hb : b + S ≤ 3 * S) (hc : c + S ≤ 3 * S) :
    a = S ∨ b = S ∨ c = S := by
  rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc | hbc <;> omega

private theorem choice_of_feasible (as : List ℕ) (hS : 0 < as.sum)
    (h : MultiprocessorTaskOpenShopThreeMachinesFeasible (target as)) : Choice as := by
  obtain ⟨σ, hσ, hK⟩ := h
  have hlen := length_target as
  let J : ℕ → Job (target as) := fun j => ⟨min j (items as).length, by rw [hlen]; omega⟩
  let M : ℕ → Stage (target as) := fun p => ⟨min p 2, by change min p 2 < 3; omega⟩
  have hpos : ∀ j : Job (target as), 0 < len as j := fun j =>
    len_pos as hS (lt_of_lt_of_eq j.isLt hlen)
  have hlen0 : len as (J 0) = as.sum := by simp [J, len]
  have hJv : ∀ i < (items as).length, (J (i + 1)).val = i + 1 := by
    intro i hi
    simp only [J]
    omega
  have hleni : ∀ i < (items as).length, len as (J (i + 1)) = (items as).getD i 0 := by
    intro i hi
    rw [hJv i hi]
    simp [len]
  -- The job `(S, S, S)`.
  have hbig : ∀ p q : ℕ, p ≤ 2 → q ≤ 2 → p ≠ q →
      σ (J 0) (M p) + as.sum ≤ σ (J 0) (M q) ∨ σ (J 0) (M q) + as.sum ≤ σ (J 0) (M p) := by
    intro p q hp hq hpq
    have hne : M p ≠ M q := by
      intro h
      have := congrArg Fin.val h
      simp only [M] at this
      omega
    have hd := hσ.1 (J 0) (M p) (M q) hne
    rw [processingTime_target, processingTime_target, hlen0] at hd
    exact sep_of_disjoint hS hS hd
  have hend : ∀ j p, σ j p + len as j ≤ 3 * as.sum := by
    intro j p
    have h1 : σ j p + processingTime (target as) j p ≤
        completionTime (processingTime (target as)) σ j :=
      Finset.le_sup (f := fun s => σ j s + processingTime (target as) j s) (Finset.mem_univ p)
    rw [processingTime_target] at h1
    exact h1.trans (hK j)
  -- Two different jobs on the same stage.
  have hstage : ∀ (p : Stage (target as)) (j k : Job (target as)), j ≠ k →
      σ j p + len as j ≤ σ k p ∨ σ k p + len as k ≤ σ j p := by
    intro p j k hjk
    have hd := hσ.2 j p k p (fun h => hjk (congrArg Prod.fst h))
      ⟨p.val, self_mem_stage as p, self_mem_stage as p⟩
    rw [processingTime_target, processingTime_target] at hd
    exact sep_of_disjoint (hpos j) (hpos k) hd
  have hmid : ∃ p, σ (J 0) p = as.sum := by
    have e0 := hend (J 0) (M 0)
    have e1 := hend (J 0) (M 1)
    have e2 := hend (J 0) (M 2)
    rw [hlen0] at e0 e1 e2
    rcases middle_of_three _ _ _ _ (hbig 0 1 (by omega) (by omega) (by omega))
      (hbig 0 2 (by omega) (by omega) (by omega)) (hbig 1 2 (by omega) (by omega) (by omega))
      e0 e1 e2 with h | h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨p, hp⟩ := hmid
  -- The items on the processor where the job `(S, S, S)` runs during `[S, 2S)`.
  let c : ℕ → ℕ := fun i => (items as).getD i 0
  let e : ℕ → ℕ := fun i => σ (J (i + 1)) p
  have hsep : ∀ i < (items as).length, ∀ i' < (items as).length, i ≠ i' →
      e i + c i ≤ e i' ∨ e i' + c i' ≤ e i := by
    intro i hi i' hi' hii
    have hne : J (i + 1) ≠ J (i' + 1) := by
      intro h
      have := congrArg Fin.val h
      rw [hJv i hi, hJv i' hi'] at this
      omega
    have := hstage p _ _ hne
    rwa [hleni i hi, hleni i' hi'] at this
  have hside : ∀ i < (items as).length, 2 * as.sum ≤ e i ∨ e i + c i ≤ as.sum := by
    intro i hi
    have hne : J 0 ≠ J (i + 1) := by
      intro h
      have := congrArg Fin.val h
      rw [hJv i hi] at this
      simp [J] at this
    have := hstage p _ _ hne
    rw [hlen0, hleni i hi, hp] at this
    change as.sum + as.sum ≤ e i ∨ e i + c i ≤ as.sum at this
    omega
  have hend' : ∀ i < (items as).length, e i + c i ≤ 3 * as.sum := by
    intro i hi
    have := hend (J (i + 1)) p
    rwa [hleni i hi] at this
  let τ : ℕ → Bool := fun i => decide (e i + c i ≤ as.sum)
  have hA : ∑ i ∈ (Finset.range (items as).length).filter (fun i => τ i = true), c i ≤
      as.sum - 0 := by
    refine sum_le_of_packing _ e c 0 as.sum ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, τ, decide_eq_true_eq] at hi
      exact ⟨Nat.zero_le _, hi.2⟩
    · intro i hi i' hi' hii
      exact hsep i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) i'
        (Finset.mem_range.mp (Finset.mem_filter.mp hi').1) hii
  have hB : ∑ i ∈ (Finset.range (items as).length).filter (fun i => ¬ τ i = true), c i ≤
      3 * as.sum - 2 * as.sum := by
    refine sum_le_of_packing _ e c (2 * as.sum) (3 * as.sum) ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, τ, decide_eq_true_eq] at hi
      have h1 := hend' i hi.1
      rcases hside i hi.1 with h | h <;> omega
    · intro i hi i' hi' hii
      exact hsep i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) i'
        (Finset.mem_range.mp (Finset.mem_filter.mp hi').1) hii
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (Finset.range (items as).length) (fun i => τ i = true) c
  have htot : ∑ i ∈ Finset.range (items as).length, c i = as.sum * 2 := by
    rw [sum_range_getD, sum_items]
  rw [htot] at hsplit
  refine ⟨τ, ?_⟩
  rw [← Finset.sum_filter]
  change ∑ i ∈ (Finset.range (items as).length).filter (fun i => τ i = true), c i = as.sum
  omega

private theorem feasible_target (as : List ℕ) (hS : 0 < as.sum) :
    MultiprocessorTaskOpenShopThreeMachinesFeasible (target as) ↔
      Partition.PartitionFeasible as := by
  rw [partition_iff]
  exact ⟨choice_of_feasible as hS, feasible_of_choice as hS⟩

/-! ### Emitting the target instance -/

-- Adding `S` and `2S` bit by bit: the state holds the previous bit of `S` and the carry.
private def tripleStep (q : Bool × Bool) (b : Bool) : (Bool × Bool) × List Bool :=
  ((b, decide (2 ≤ b.toNat + q.1.toNat + q.2.toNat)),
    [decide ((b.toNat + q.1.toNat + q.2.toNat) % 2 = 1)])

private def tripleFinish (q : Bool × Bool) : List Bool := encodeNat (q.1.toNat + q.2.toNat)

private def triple : Bits → Bits := scan tripleStep tripleFinish (false, false)

private theorem encodeNat_zero : encodeNat 0 = [] := rfl

private theorem scan_triple (n : ℕ) : ∀ q : Bool × Bool,
    scan tripleStep tripleFinish q (encodeNat n) = encodeNat (q.1.toNat + q.2.toNat + 3 * n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q
    by_cases hn : n = 0
    · subst hn
      rw [encodeNat_zero]
      rfl
    · have hlt : n / 2 < n := by omega
      have hm : q.1.toNat + q.2.toNat + 3 * n ≠ 0 := by omega
      rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hn, scan, ih _ hlt,
        MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hm]
      have hb : (decide (n % 2 = 1)).toNat = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
      have h1 := Bool.toNat_le q.1
      have h2 := Bool.toNat_le q.2
      simp only [tripleStep, hb, List.singleton_append, List.cons.injEq]
      constructor
      · exact decide_eq_decide.mpr (by omega)
      · congr 1
        by_cases h : 2 ≤ n % 2 + q.1.toNat + q.2.toNat
        · simp only [h, decide_true, Bool.toNat_true]
          omega
        · simp only [h, decide_false, Bool.toNat_false]
          omega

private theorem triple_encode (n : ℕ) : triple (encodeNat n) = encodeNat (3 * n) := by
  unfold triple
  rw [scan_triple]
  simp

private theorem isEmpty_encodeNat (w : ℕ) : (encodeNat w).isEmpty = decide (w = 0) := by
  by_cases hw : w = 0
  · subst hw
    rfl
  · rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hw]
    simp [hw]

-- The job `(w, w, w)` of a weight frame `w`, or nothing for the weight zero.
private def jobOf (w : Bits) : Bits :=
  if w.isEmpty then [] else delimit (delimit w ++ (delimit w ++ (delimit w ++ [])))

-- The job of the item with a unary index `i`, read from the weight frames.
private def jobEmit (s : Bits) : Bits :=
  jobOf (frameAt (bitEncode (firstFrame s).length) (afterFrame (afterFrame s)))

private def body (y : Bits) : Bits :=
  delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode ([[0], [1], [2]] : List (List ℕ))) ++
    (delimit (delimit (delimit (firstFrame y) ++ (delimit (firstFrame y) ++
      (delimit (firstFrame y) ++ []))) ++
      collect jobEmit (frameMarks (afterFrame y)).length y) ++ triple (firstFrame y)))

private def emitInstance (y : Bits) : Bits :=
  if (firstFrame y).isEmpty then bitEncode (target [1, 1]) else body y

private theorem polyEmit : IsPolyTime emitInstance := by
  have hmarks : IsPolyTime frameMarks := polyScan _ _ _
  have hm := polyAfterFrame.comp hmarks
  have hjobOf : IsPolyTime jobOf :=
    polyIte polyIsEmpty (polyConst [])
      ((polyPack polyId (polyPack polyId (polyPack polyId (polyConst [])))).comp polyDelimit)
  have hjob : IsPolyTime jobEmit :=
    (polyFrameAt (polyFirstFrame.comp polyNumber) (polyAfterFrame.comp polyAfterFrame)).comp
      hjobOf
  have h3 : IsPolyTime fun y => collect jobEmit (frameMarks (afterFrame y)).length y := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hm polyId).comp (polyCollect hjob)
  have hbig : IsPolyTime fun y => delimit (firstFrame y) ++ (delimit (firstFrame y) ++
      (delimit (firstFrame y) ++ [])) :=
    polyPack polyFirstFrame (polyPack polyFirstFrame (polyPack polyFirstFrame (polyConst [])))
  have htriple : IsPolyTime triple := polyScan _ _ _
  have hbody : IsPolyTime body :=
    polyAppend (polyConst _) (polyAppend (polyConst _)
      (polyPack (polyPack hbig h3) (polyFirstFrame.comp htriple)))
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _) hbody

private theorem encode_list_eq {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  change ((l.map bitEncode).map delimit).flatten = _
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

private theorem flatMap_range_getD {β : Type} (l : List ℕ) (F : ℕ → List β) :
    (List.range l.length).flatMap (fun i => F (l.getD i 0)) = l.flatMap F := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih, List.flatMap_cons]

private theorem getD_map_encode (ws : List ℕ) (i : ℕ) :
    (ws.map encodeNat).getD i [] = encodeNat (ws.getD i 0) := by
  induction ws generalizing i with
  | nil => simp only [List.map_nil, List.getD_nil]; rfl
  | cons w ws ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ i => simp only [List.map_cons, List.getD_cons_succ, ih]

private theorem jobOf_encode (w : ℕ) :
    jobOf (encodeNat w) = if w = 0 then [] else delimit (bitEncode [w, w, w]) := by
  rw [jobOf, isEmpty_encodeNat]
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem flatMap_filter (ws : List ℕ) :
    (ws.flatMap fun w => if w = 0 then [] else delimit (bitEncode [w, w, w])) =
      (ws.filter (· != 0)).flatMap fun w => delimit (bitEncode [w, w, w]) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : w = 0
    · simp [hw, ih]
    · simp [hw, ih]

private theorem collect_job (ws : List ℕ) (S : ℕ) :
    collect jobEmit ws.length (delimit (encodeNat S) ++ ((ws.map encodeNat).map delimit).flatten) =
      bitEncode ((ws.filter (· != 0)).map fun c => [c, c, c]) := by
  have hf : (fun i => jobEmit (delimit (unary i) ++
      (delimit (encodeNat S) ++ ((ws.map encodeNat).map delimit).flatten))) =
      fun i => (fun w => if w = 0 then [] else delimit (bitEncode [w, w, w])) (ws.getD i 0) := by
    funext i
    simp only [jobEmit, firstFrame_delimit, afterFrame_delimit, unary, List.length_replicate,
      frameAt, undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
      getD_map_encode, jobOf_encode]
  rw [collect, hf,
    flatMap_range_getD _ (fun w => if w = 0 then [] else delimit (bitEncode [w, w, w])),
    flatMap_filter, encode_list_eq, List.flatMap_map]

private theorem emit_eq (as : List ℕ) (hS : 0 < as.sum) :
    emitInstance (encodeSS (as.map (· * 2)) as.sum) = bitEncode (target as) := by
  have hX : ((as.map (· * 2)).flatMap fun a => delimit (encodeNat a)) =
      (((as.map (· * 2)).map encodeNat).map delimit).flatten := by
    rw [List.map_map, ← List.flatMap_def]
    rfl
  have hm : frameMarks (((as.map (· * 2)).map encodeNat).map delimit).flatten =
      List.replicate (as.map (· * 2)).length true := by
    rw [frameMarks_frames, List.length_map]
  have he : (encodeNat as.sum).isEmpty = false := by
    rw [isEmpty_encodeNat]
    simp only [decide_eq_false_iff_not]
    omega
  simp only [emitInstance, body, encodeSS, firstFrame_delimit, afterFrame_delimit, hX, hm,
    List.length_replicate, collect_job, triple_encode, he, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem emit_eq_zero (as : List ℕ) (hS : as.sum = 0) :
    emitInstance (encodeSS (as.map (· * 2)) as.sum) = bitEncode (target [1, 1]) := by
  simp [emitInstance, encodeSS, hS, encodeNat_zero]

/-! ### The reduction -/

private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then emitInstance (Partition.reduceToSubsetSum x)
  else bitEncode noInstance

private theorem polyReduce : IsPolyTime reduce := by
  have hd : IsPolyTime fun s : Bits => (bitDecode (α := List ℕ) s).isSome :=
    polyDecodable_list polyDecodable_nat _ polyId
  exact polyIte hd (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyEmit)
    (polyConst _)

private theorem dec_target (as : List ℕ) (hS : 0 < as.sum) :
    multiprocessorTaskOpenShopMakespanDec (bitEncode (target as)) = true ↔
      Partition.PartitionFeasible as := by
  simp only [multiprocessorTaskOpenShopMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    feasible_target as hS]
  exact ⟨fun h => h.2, fun h => ⟨wellFormed_target as, h⟩⟩

private theorem reduce_correct (x : Bits) :
    Partition.partitionDec x = multiprocessorTaskOpenShopMakespanDec (reduce x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp only [reduce, hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hp : Partition.partitionDec x = false := by simp [Partition.partitionDec, hd]
    rw [hp, eq_comm, Bool.eq_false_iff, ne_eq]
    simp only [multiprocessorTaskOpenShopMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
    rintro ⟨⟨h, -⟩, -⟩
    exact absurd h (lt_irrefl 0)
  | some as =>
    have hr : Partition.reduceToSubsetSum x = encodeSS (as.map (· * 2)) as.sum := by
      simp [Partition.reduceToSubsetSum, hd]
    simp only [reduce, hd, Option.isSome_some, ↓reduceIte, hr]
    rw [Bool.eq_iff_iff]
    simp only [Partition.partitionDec, hd, decide_eq_true_eq]
    by_cases hS : as.sum = 0
    · rw [emit_eq_zero as hS, dec_target [1, 1] (by decide)]
      exact ⟨fun _ => ⟨[1], by simp, rfl⟩, fun _ => ⟨[], List.nil_sublist _, by simp [hS]⟩⟩
    · rw [emit_eq as (by omega), dec_target as (by omega)]

end Helpers

/-- **SAT reduces to `OMPT||C_max`.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 11; Garey and Johnson (1979),
[SS14] (Lenstra, 1977), and Williamson et al. (1997), via the classical open shop; Brucker and
Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopMakespanDec
    := Cslib.Complexity.PolyManyOneRed.trans
      (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
      ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan
