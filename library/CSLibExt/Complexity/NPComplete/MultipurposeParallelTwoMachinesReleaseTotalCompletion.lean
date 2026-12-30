/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Prod

/-!
# SAT reduces to two-machine multipurpose scheduling with release dates

Use both machines for binary PARTITION. For each weight `x`, release a pair of jobs of
lengths `D + 2*x` and `D` at the next multiple of `D`, starting with time zero. Subtracting
all release dates and processing times from the objective leaves just the total waiting time.
Choose `D` larger than its entire budget. Each pair must split across the machines, and jobs
on each machine run in release order. Thus the excess durations assigned to one machine are
twice a sublist sum. The two waits in each round together are at least twice the sum of all
previous weights, with equality for a schedule without idle time.

The budget is the sum of these lower bounds. Two final jobs released at half the total work
of the rounds must therefore start immediately, forcing equal loads.

Source: derived here. The use of pairs with and without an added weight is inspired by
`CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionHardness`; here the spacing
of the release dates enforces the order, and no job uses two machines.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion

open Partition
open MultiPurposeJobShopThreeJobs (Operation opLength eligible MPMWellFormed)

/-! ### Scheduling with a waiting-time budget -/

-- A job is a duration and a release date. Both machines are eligible.
private abbrev Job := ℕ × ℕ

private def finish (j : Job) (w : ℕ) := j.2 + w + j.1

-- `d` gives the two deadlines left by jobs already placed on the machines.
private def Fits (js : List Job) (B : ℕ) (d : Bool → ℕ) : Prop :=
  ∃ (a : Fin js.length → Bool) (w : Fin js.length → ℕ),
    (∀ i, finish (js.get i) (w i) ≤ d (a i)) ∧
    (∀ i j, i ≠ j → a i = a j →
      finish (js.get i) (w i) ≤ (js.get j).2 + w j ∨
      finish (js.get j) (w j) ≤ (js.get i).2 + w i) ∧
    (∑ i, w i) ≤ B

-- No job released by `r` can wait until the new job finishes. On the machine chosen for
-- the new job, its start thus becomes the deadline for all remaining jobs.
private theorem fits_cons {js : List Job} {B p r : ℕ} (d : Bool → ℕ)
    (hp : B < p) (hr : ∀ j ∈ js, j.2 ≤ r) :
    Fits ((p, r) :: js) B d ↔ ∃ b w, w ≤ B ∧ r + w + p ≤ d b ∧
      Fits js (B - w) (fun m => if m = b then r + w else d m) := by
  constructor
  · rintro ⟨a, w, hd, hn, hB⟩
    erw [Fin.sum_univ_succ (n := js.length) w] at hB
    refine ⟨a 0, w 0, by omega, hd 0, fun i => a i.succ, fun i => w i.succ, ?_, ?_,
      Nat.le_sub_of_add_le' hB⟩
    · intro i
      dsimp only
      split
      · rename_i he
        have h : finish (js.get i) (w i.succ) ≤ r + w 0 ∨
            r + w 0 + p ≤ (js.get i).2 + w i.succ :=
          hn i.succ 0 (Fin.succ_ne_zero i) he
        have hw : w i.succ ≤ ∑ j : Fin js.length, w j.succ :=
          Finset.single_le_sum (f := fun j : Fin js.length => w j.succ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have := hr _ (List.get_mem js i)
        omega
      · exact hd i.succ
    · exact fun i j h => hn i.succ j.succ (Fin.succ_injective _ |>.ne h)
  · rintro ⟨b, w, hw, he, a, v, hd, hn, hB⟩
    have before (i : Fin js.length) (h : a i = b) : finish (js.get i) (v i) ≤ r + w := by
      simpa only [h, ↓reduceIte] using hd i
    refine ⟨Fin.cons b a, Fin.cons w v, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [finish] using he
      | succ i =>
        simp only [Fin.cons_succ]
        by_cases h : a i = b
        · rw [h]
          exact (before i h).trans (by omega)
        · simpa only [h, ↓reduceIte] using! hd i
    · intro i j hij h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · rename_i j
        simp only [Fin.cons_zero, Fin.cons_succ] at h ⊢
        exact Or.inr (before j h.symm)
      · rename_i i
        simp only [Fin.cons_zero, Fin.cons_succ] at h ⊢
        exact Or.inl (before i h)
      · rename_i i j
        simp only [Fin.cons_succ] at h ⊢
        exact hn i j (fun e => hij (congrArg Fin.succ e)) h
    · change (∑ i : Fin (js.length + 1), Fin.cons w v i) ≤ B
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega

private def ends (u v : ℕ) (b : Bool) := if b then u else v

-- `u` and `v` are the waits on machines true and false, not in list order.
private theorem fits_pair {js : List Job} {B p q r : ℕ} (d : Bool → ℕ)
    (hp : B < p) (hq : B < q) (hr : ∀ j ∈ js, j.2 ≤ r) :
    Fits ((p, r) :: (q, r) :: js) B d ↔
      ∃ u v, u + v ≤ B ∧ Fits js (B - (u + v)) (ends (r + u) (r + v)) ∧
        ((r + u + p ≤ d true ∧ r + v + q ≤ d false) ∨
         (r + u + q ≤ d true ∧ r + v + p ≤ d false)) := by
  rw [fits_cons d hp (by simp only [List.forall_mem_cons]; exact ⟨le_rfl, hr⟩)]
  have second (w : ℕ) (e : Bool → ℕ) := fits_cons e (show B - w < q by omega) hr
  simp only [second, Nat.sub_sub]
  have tf (u v : ℕ) : (fun m => if m = false then v else if m = true then u else d m) =
      ends u v := by funext m; cases m <;> rfl
  have ft (u v : ℕ) : (fun m => if m = true then u else if m = false then v else d m) =
      ends u v := by funext m; cases m <;> rfl
  constructor
  · rintro ⟨b, u, hu, he, c, v, hv, hf, h⟩
    have hbc : c ≠ b := by
      intro e
      rw [ite_eq_left e] at hf
      omega
    cases b <;> cases c <;> try contradiction
    · rw [ft, add_comm u v] at h
      exact ⟨v, u, by omega, h, Or.inr ⟨hf, he⟩⟩
    · rw [tf] at h
      exact ⟨u, v, by omega, h, Or.inl ⟨he, hf⟩⟩
  · rintro ⟨u, v, hw, h, h' | h'⟩
    · refine ⟨true, u, by omega, h'.1, false, v, by omega, h'.2, ?_⟩
      rwa [tf]
    · refine ⟨false, v, by omega, h'.2, true, u, by omega, h'.1, ?_⟩
      rwa [ft, add_comm v u]

/-! ### The rounds and their attainable loads -/

-- The list is in reverse chronological order so that the last pair is at the head.
private def rounds (D : ℕ) : List ℕ → List Job
  | [] => []
  | x :: xs => (D + 2 * x, D * xs.length) :: (D, D * xs.length) :: rounds D xs

private def budget : List ℕ → ℕ
  | [] => 0
  | _ :: xs => 2 * xs.sum + budget xs

private theorem released (D : ℕ) (xs : List ℕ) :
    ∀ j ∈ rounds D xs, j.2 ≤ D * xs.length := by
  induction xs with
  | nil => simp [rounds]
  | cons x xs ih =>
    simp only [rounds, List.forall_mem_cons, List.length_cons, Nat.mul_succ]
    exact ⟨by omega, by omega, fun j hj => (ih j hj).trans (Nat.le_add_right _ _)⟩

-- The first machine gets the extra processing for a sublist `l`, the second for its complement.
private theorem fits_rounds (D : ℕ) (xs : List ℕ) (B : ℕ) (d : Bool → ℕ) (hB : B < D) :
    Fits (rounds D xs) B d ↔ budget xs ≤ B ∧ ∃ l : List ℕ, l.Sublist xs ∧
      D * xs.length + 2 * l.sum ≤ d true ∧ D * xs.length + 2 * xs.sum ≤ d false + 2 * l.sum := by
  induction xs generalizing B d with
  | nil =>
    simp only [rounds, budget, List.sum_nil, List.length_nil, mul_zero, Nat.zero_le, true_and]
    exact ⟨fun _ => ⟨[], .slnil, by simp⟩, fun _ => ⟨fun _ => true, fun _ => 0, by simp⟩⟩
  | cons x xs ih =>
    rw [rounds, fits_pair d (by omega) hB (released D xs), budget]
    simp only [List.length_cons, Nat.mul_succ, List.sum_cons]
    constructor
    · rintro ⟨u, v, huv, h, he⟩
      obtain ⟨hc, l, hl, hu, hv⟩ := (ih _ _ (by omega)).mp h
      simp only [ends, ↓reduceIte, Bool.false_eq_true] at hu hv
      refine ⟨by omega, ?_⟩
      rcases he with he | he
      · refine ⟨x :: l, hl.cons_cons x, ?_⟩
        rw [List.sum_cons]; omega
      · exact ⟨l, hl.cons x, by omega⟩
    · rintro ⟨hc, l, hl, he⟩
      have place (t : List ℕ) (ht : t.Sublist xs) :
          2 * t.sum + (2 * xs.sum - 2 * t.sum) ≤ B ∧
          Fits (rounds D xs) (B - (2 * t.sum + (2 * xs.sum - 2 * t.sum)))
            (ends (D * xs.length + 2 * t.sum) (D * xs.length + (2 * xs.sum - 2 * t.sum))) := by
        have := ht.sum_le_sum (fun _ _ => Nat.zero_le _)
        refine ⟨by omega, (ih _ _ (by omega)).mpr ⟨by omega, t, ht, ?_⟩⟩
        simp only [ends, ↓reduceIte, Bool.false_eq_true]; omega
      rcases List.sublist_cons_iff.mp hl with hl | ⟨t, rfl, ht⟩
      · exact ⟨_, _, (place l hl).1, (place l hl).2, Or.inr (by
          have := hl.sum_le_sum (fun _ _ => Nat.zero_le _); omega)⟩
      · rw [List.sum_cons] at he
        exact ⟨_, _, (place t ht).1, (place t ht).2, Or.inl (by
          have := ht.sum_le_sum (fun _ _ => Nat.zero_le _); omega)⟩

private def jobs (xs : List ℕ) : List Job :=
  let D := budget xs + 1
  let H := D * xs.length + xs.sum
  (D, H) :: (D, H) :: rounds D xs

private theorem jobs_correct (xs : List ℕ) :
    (∃ d, Fits (jobs xs) (budget xs) d) ↔ PartitionFeasible xs := by
  let D := budget xs + 1
  let H := D * xs.length + xs.sum
  have hr : ∀ j ∈ rounds D xs, j.2 ≤ H :=
    fun j hj => (released D xs j hj).trans (Nat.le_add_right _ _)
  have pair (d : Bool → ℕ) := fits_pair d (show budget xs < D by exact Nat.lt_succ_self _)
    (show budget xs < D by exact Nat.lt_succ_self _) hr
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨u, v, _, ht, _⟩ := (pair d).mp h
    obtain ⟨hc, l, hl, hu, hv⟩ := (fits_rounds D xs _ _ (by unfold D; omega)).mp ht
    simp only [ends, ↓reduceIte, Bool.false_eq_true, H] at hu hv
    exact ⟨l, hl, by omega⟩
  · rintro ⟨l, hl, he⟩
    refine ⟨fun _ => H + D, (pair _).mpr ⟨0, 0, Nat.zero_le _, ?_, Or.inl ⟨le_rfl, le_rfl⟩⟩⟩
    apply (fits_rounds D xs _ _ (by unfold D; omega)).mpr
    refine ⟨le_rfl, l, hl, ?_⟩
    simp only [ends, ↓reduceIte, Bool.false_eq_true, H]; omega

/-! ### One operation per job in the MPM model -/

private def shop (js : List Job) (B : ℕ) :
    MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance :=
  ((2, js.map (fun j => [(j.1, [1, 2])]), (js.map (fun j => j.2 + j.1)).sum + B),
    js.map Prod.snd)

private theorem formed (js : List Job) (B : ℕ) : WellFormed (shop js B) := by
  simp only [WellFormed, shop, MPMWellFormed, List.forall_mem_map]
  simp

private theorem shop_iff (js : List Job) (B : ℕ) (hp : ∀ j ∈ js, 0 < j.1) :
    MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible (shop js B) ↔
      ∃ d, Fits js B d := by
  let i := shop js B
  have one (j : Fin i.1.2.1.length) : (i.1.2.1.get j).length = 1 :=
    (formed js B).2.1 _ (List.get_mem _ j)
  let instOne (j : Fin i.1.2.1.length) : Unique (Fin (i.1.2.1.get j).length) := by
    rw [one]; infer_instance
  let e : Operation i.1 ≃ Fin js.length :=
    (Equiv.sigmaUnique _ _).trans (finCongr (List.length_map _))
  have op (t : Operation i.1) : opLength i.1 t = (js.get (e t)).1 ∧
      eligible i.1 t = [1, 2] := by
    have h : i.1.2.1.get t.1 = [((js.get (e t)).1, [1, 2])] := by
      simp only [i, shop, List.get_eq_getElem, List.getElem_map]; rfl
    have ht : (opLength i.1 t, eligible i.1 t) ∈ i.1.2.1.get t.1 :=
      List.get_mem _ t.2
    rw [h] at ht
    exact Prod.mk.inj (List.mem_singleton.mp ht)
  have release (t : Operation i.1) : i.2.getD t.1.val 0 = (js.get (e t)).2 := by
    rw [List.getD_eq_getElem _ _ (by simpa [i, shop] using t.1.isLt)]
    simp only [i, shop, List.get_eq_getElem, List.getElem_map]; rfl
  have cost (s : Operation i.1 → ℕ) (w : Fin js.length → ℕ)
      (hs : ∀ t, s t = (js.get (e t)).2 + w (e t)) :
      (∑ t, (s t + opLength i.1 t)) ≤ i.1.2.2 ↔ (∑ j, w j) ≤ B := by
    have hc := Fintype.sum_equiv e (fun t => s t + opLength i.1 t)
      (fun j => (js.get j).2 + (js.get j).1 + w j) (fun t => by rw [hs, (op t).1]; omega)
    have hb : ∑ j, ((js.get j).2 + (js.get j).1) = (js.map (fun j => j.2 + j.1)).sum := by
      exact Fin.sum_univ_fun_getElem js (fun j => j.2 + j.1)
    rw [hc, Finset.sum_add_distrib, hb]
    exact Nat.add_le_add_iff_left
  change MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible i ↔ _
  constructor
  · rintro ⟨m, s, ⟨hm, hn, _⟩, hr, hc⟩
    let w := fun j => s (e.symm j) - (js.get j).2
    let a := fun j => decide (m (e.symm j) = 1)
    have hs (t : Operation i.1) : s t = (js.get (e t)).2 + w (e t) := by
      have h := hr t
      rw [release] at h
      simp only [w, Equiv.symm_apply_apply]; omega
    have ha (t : Operation i.1) : m t = if a (e t) then 1 else 2 := by
      have h : m t = 1 ∨ m t = 2 := by simpa [(op t).2] using hm t
      rcases h with h | h <;> simp [a, h]
    refine ⟨fun _ => ∑ j, finish (js.get j) (w j), a, w,
      fun j => Finset.single_le_sum (f := fun k => finish (js.get k) (w k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j), ?_, (cost s w hs).mp hc⟩
    intro j k hjk he
    have pos (t : Operation i.1) : 0 < opLength i.1 t := by
      rw [(op t).1]; exact hp _ (List.get_mem _ _)
    have h := hn (e.symm j) (e.symm k) (e.symm.injective.ne hjk) (by
      rw [ha, ha, e.apply_symm_apply, e.apply_symm_apply, he]) (pos _) (pos _)
    rw [hs, hs, (op _).1, (op _).1, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h
  · rintro ⟨d, a, w, _, hn, hc⟩
    refine ⟨fun t => if a (e t) then 1 else 2, fun t => (js.get (e t)).2 + w (e t),
      ⟨?_, ?_, ?_⟩, ?_, (cost _ w (fun _ => rfl)).mpr hc⟩
    · intro t
      rw [(op t).2]
      dsimp only
      split <;> simp
    · intro t u hne he _ _
      have h : a (e t) = a (e u) := by
        dsimp only at he
        cases ht : a (e t) <;> cases hu : a (e u) <;> simp [ht, hu] at he ⊢
      rw [(op t).1, (op u).1]
      exact hn _ _ (e.injective.ne hne) h
    · intro j k l h
      have := k.isLt
      have := l.isLt
      have := one j
      omega
    · intro t
      rw [release]; exact Nat.le_add_right _ _

private theorem positive (xs : List ℕ) : ∀ j ∈ jobs xs, 0 < j.1 := by
  have h (D : ℕ) (hD : 0 < D) (ys : List ℕ) : ∀ j ∈ rounds D ys, 0 < j.1 := by
    induction ys with
    | nil => simp [rounds]
    | cons y ys ih =>
      simp only [rounds, List.forall_mem_cons]; exact ⟨by omega, hD, ih⟩
  simp only [jobs, List.forall_mem_cons]
  exact ⟨by omega, by omega, h _ (by omega) _⟩

/-! ### Computing the reduction on binary encodings -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PolyRaw (const pair fst snd snd_fst snd_snd natAdd natSub natMul cons singleton)

/-- The first frame of the PARTITION membership reduction is the sum of its input, as used
for addition in `CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionHardness`.
Here we use it directly on lists of arbitrary length. -/
private theorem rawSum : PolyRaw (fun xs : List ℕ => xs.sum) := by
  refine ⟨_, MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame, fun xs => ?_⟩
  simp only [Function.comp_apply, reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, PolyRaw.encode_nat]

-- Each weight contributes twice its value for every round chronologically after it.
private theorem rawBudget : PolyRaw budget := by
  have formula (xs : List ℕ) (k : ℕ) :
      ((xs.zipIdx k).map fun a => 2 * (a.2 * a.1)).sum = budget xs + 2 * (k * xs.sum) := by
    induction xs generalizing k with
    | nil => simp [budget]
    | cons x xs ih =>
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, budget, List.sum_cons]
      simp only [Nat.succ_mul, Nat.mul_add]; omega
  have h := PolyRaw.listMapIdx (h := fun xs : List ℕ => xs) (f := fun _ a => 2 * (a.2 * a.1))
    PolyRaw.id (natMul (const 2) (natMul snd_snd snd_fst))
  exact (h.comp rawSum).congr fun xs => by simpa using formula xs 0

-- The index counted from the other end of the list is the release date in units of `D`.
private theorem rawJobs : PolyRaw jobs := by
  let emit := fun D n (a : ℕ × ℕ) =>
    [(D + 2 * a.1, D * (n - (a.2 + 1))), (D, D * (n - (a.2 + 1)))]
  have formula (D : ℕ) (xs : List ℕ) : xs.zipIdx.flatMap (emit D xs.length) = rounds D xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.zipIdx_cons', List.flatMap_cons, List.flatMap_map, rounds, ← ih]
      simp [emit, Nat.succ_sub_succ_eq_sub]
  have hD := rawBudget.comp PolyRaw.succ
  have hL : PolyRaw (fun p : List ℕ × ℕ × ℕ => p.1.length) := fst.comp PolyRaw.length
  have hP : PolyRaw (fun p : List ℕ × ℕ × ℕ => budget p.1 + 1) := fst.comp hD
  have hr := natMul hP (natSub hL (snd_snd.comp PolyRaw.succ))
  have h := PolyRaw.listFlatMapIdx (h := fun xs : List ℕ => xs)
    (f := fun xs => emit (budget xs + 1) xs.length) PolyRaw.id
    (cons (pair (natAdd hP (natMul (const 2) snd_fst)) hr) (singleton (pair hP hr)))
  have last := pair hD (natAdd (natMul hD PolyRaw.length) rawSum)
  exact cons last (cons last (h.congr (fun xs => formula (budget xs + 1) xs)))

private def gadget (xs : List ℕ) := shop (jobs xs) (budget xs)

private theorem rawGadget : PolyRaw gadget := by
  have ops := PolyRaw.listMap (f := fun _ (j : Job) => [(j.1, ([1, 2] : List ℕ))]) rawJobs
    (singleton (pair snd_fst (const [1, 2])))
  have times := PolyRaw.listMap (f := fun _ (j : Job) => j.2 + j.1) rawJobs (natAdd snd_snd snd_fst)
  have releases := PolyRaw.listMap (f := fun _ (j : Job) => j.2) rawJobs snd_snd
  exact pair (pair (const 2) (pair ops (natAdd (times.comp rawSum) rawBudget))) releases

-- Invalid list framing goes to a shop with zero machines. The decoder also handles
-- valid frames with noncanonical binary representations.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List ℕ) x).elim ((0, [], 0), []) gadget)

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) rawGadget ((0, [], 0), [])).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem correct (x : List Bool) :
    partitionDec x = multipurposeParallelTwoMachinesReleaseTotalCompletionDec (reduce x) := by
  rw [Bool.eq_iff_iff]
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp [partitionDec, reduce, hx, multipurposeParallelTwoMachinesReleaseTotalCompletionDec,
      WellFormed, MPMWellFormed]
  | some xs =>
    simp only [partitionDec, hx, multipurposeParallelTwoMachinesReleaseTotalCompletionDec,
      reduce, Option.elim_some, bitDecode_bitEncode, decide_eq_true_eq, gadget, formed, true_and,
      shop_iff _ _ (positive xs), jobs_correct]

/-- **SAT reduces to MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification ("Single-machine
problem": Lenstra, Rinnooy Kan and Brucker (1977), `1|r_i|ΣC_i`); Brucker (2007), Chapter 10
(model). -/
public theorem satDec_polyManyOneRed_multipurposeParallelTwoMachinesReleaseTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesReleaseTotalCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ cook_levin_SAT_np_complete.1) ⟨reduce, polyReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
