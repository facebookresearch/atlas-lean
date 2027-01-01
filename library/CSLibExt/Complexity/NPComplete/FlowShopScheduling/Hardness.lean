/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FlowShopSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.FlowShop
import CSLibExt.Computability.Complexity.Karp.FlowShop.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.BitOps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.Data.Num.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FLOW-SHOP SCHEDULING is NP-hard

3-machine flow shop reduces to FLOW-SHOP SCHEDULING with `m` part of the instance. The reduction
prepends the framed number of processors `3` and keeps the rest of the input. A 3-machine
instance with deadline `0` is feasible exactly when every job is all zero, while FLOW-SHOP
SCHEDULING requires a positive deadline; so the deadline `1` is appended exactly when the input
encodes a list of jobs `[0, 0, 0]` with an empty deadline. These inputs form a regular language
(repeated copies of one fixed frame and a terminator), so a finite-state transducer computes the
reduction. Other inputs with an empty deadline are rejected on both sides.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), [SS15];
M. R. Garey, D. S. Johnson and R. Sethi, "The complexity of flowshop and jobshop scheduling",
Mathematics of Operations Research 1 (1976), 117-129.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling

open MetaMathlibExt.BitstringEncoding

/-- Well-formedness transfers between `m = 3` scheduling and 3-machine flow shop. -/
private theorem sched_wellFormed_mk3 {jobs : List (List ℕ)} {D : ℕ} (hD : 0 < D) :
    MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling.WellFormed (3, jobs, D) ↔
      MetaMathlibExt.Complexity.NPComplete.FlowShop.WellFormed (jobs, D) := by
  constructor
  · intro h job hj
    exact (h.2.1 job hj)
  · intro h
    refine ⟨?_, h, hD⟩
    change (0 : ℕ) < 3
    decide

/-- The three per-job inequalities bound each task's finish by the deadline and, when
there is a next task, by its start time. -/
private theorem task_bounds {start job : List ℕ} {D : ℕ}
    (h : start.getD 0 0 + job.getD 0 0 ≤ start.getD 1 0 ∧
      start.getD 1 0 + job.getD 1 0 ≤ start.getD 2 0 ∧
      start.getD 2 0 + job.getD 2 0 ≤ D) (p : Fin 3) :
    start.getD p 0 + job.getD p 0 ≤ D ∧
      (p.val + 1 < 3 → start.getD p 0 + job.getD p 0 ≤ start.getD (p.val + 1) 0) := by
  fin_cases p <;> simp only [Nat.reduceAdd] <;> omega

/-- Feasibility transfers from 3-machine flow shop to `m = 3` scheduling. -/
private theorem feasible_of_flowShop {jobs : List (List ℕ)} {D : ℕ}
    (h : MetaMathlibExt.Complexity.NPComplete.FlowShop.FlowShopFeasible (jobs, D)) :
    MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling.FlowShopSchedulingFeasible
      (3, jobs, D) := by
  obtain ⟨start, -, -, hjob, hmach⟩ := h
  refine ⟨fun p j => (start.getD j.val []).getD p.val 0, ?_, ?_, ?_⟩
  · intro p j
    exact (task_bounds (hjob j.val j.isLt) p).1
  · intro p j k hne
    have hne' : j.val ≠ k.val := fun he => hne (Fin.ext he)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hmach p.val p.isLt j.val j.isLt k.val k.isLt hlt
    · exact (hmach p.val p.isLt k.val k.isLt j.val j.isLt hgt).symm
  · intro p hp j
    exact (task_bounds (hjob j.val j.isLt) p).2 hp

/-- Feasibility transfers from `m = 3` scheduling to 3-machine flow shop. -/
private theorem feasible_of_sched {jobs : List (List ℕ)} {D : ℕ}
    (h : MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling.FlowShopSchedulingFeasible
      (3, jobs, D)) :
    MetaMathlibExt.Complexity.NPComplete.FlowShop.FlowShopFeasible (jobs, D) := by
  obtain ⟨σ, hdead, hsep, hord⟩ := h
  have lt0 : (0 : ℕ) < (3, jobs, D).1 := by change (0 : ℕ) < 3; decide
  have lt1 : (1 : ℕ) < (3, jobs, D).1 := by change (1 : ℕ) < 3; decide
  have lt2 : (2 : ℕ) < (3, jobs, D).1 := by change (2 : ℕ) < 3; decide
  have hp0 : (⟨0, lt0⟩ : Fin (3, jobs, D).1).val + 1 < (3, jobs, D).1 := by
    change (1 : ℕ) < 3; decide
  have hp1 : (⟨1, lt1⟩ : Fin (3, jobs, D).1).val + 1 < (3, jobs, D).1 := by
    change (2 : ℕ) < 3; decide
  have hget : ∀ (j : ℕ) (hj : j < jobs.length) (k : ℕ) (hk : k < 3),
      List.getD (List.getD (List.ofFn (fun j : Fin jobs.length =>
        [σ ⟨0, lt0⟩ j, σ ⟨1, lt1⟩ j, σ ⟨2, lt2⟩ j])) j [])
        k 0 = σ ⟨k, hk⟩ ⟨j, hj⟩ := by
    intro j hj k hk
    have hj' : j < (List.ofFn (fun j : Fin jobs.length =>
        [σ ⟨0, lt0⟩ j, σ ⟨1, lt1⟩ j, σ ⟨2, lt2⟩ j])).length := by
      simpa using hj
    rw [List.getD_eq_getElem _ _ hj', List.getElem_ofFn hj']
    interval_cases k <;> rfl
  refine ⟨List.ofFn (fun j : Fin jobs.length =>
    [σ ⟨0, lt0⟩ j, σ ⟨1, lt1⟩ j, σ ⟨2, lt2⟩ j]), ?_, ?_, ?_, ?_⟩
  · simp
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_ofFn hi]
    rfl
  · intro j hj
    dsimp only
    rw [hget j hj 0 (by decide), hget j hj 1 (by decide), hget j hj 2 (by decide)]
    have hjJ : j < (3, jobs, D).2.1.length := hj
    have h0 := hord ⟨0, lt0⟩ hp0 ⟨j, hjJ⟩
    have h1 := hord ⟨1, lt1⟩ hp1 ⟨j, hjJ⟩
    have h2 := hdead ⟨2, lt2⟩ ⟨j, hjJ⟩
    exact ⟨h0, h1, h2⟩
  · intro k hk a ha b hb hab
    dsimp only
    rw [hget a ha k hk, hget b hb k hk]
    have haJ : a < (3, jobs, D).2.1.length := ha
    have hbJ : b < (3, jobs, D).2.1.length := hb
    have hk3 : k < (3, jobs, D).1 := hk
    have hne : (⟨a, haJ⟩ : Fin (3, jobs, D).2.1.length) ≠ ⟨b, hbJ⟩ := by
      intro he
      have hav : a = b := by simpa using he
      omega
    exact hsep ⟨k, hk3⟩ ⟨a, haJ⟩ ⟨b, hbJ⟩ hne

/-- A feasible 3-machine flow-shop instance with deadline `0` has all-zero entries. -/
private theorem flowShop_D0_allZero {jobs : List (List ℕ)}
    (h : MetaMathlibExt.Complexity.NPComplete.FlowShop.FlowShopFeasible (jobs, 0)) :
    ∀ j < jobs.length, ∀ k < 3, (jobs.getD j []).getD k 0 = 0 := by
  obtain ⟨_, hdead, -, -⟩ := feasible_of_flowShop h
  intro j hj k hk
  exact Nat.eq_zero_of_le_zero (le_trans (Nat.le_add_left _ _) (hdead ⟨k, hk⟩ ⟨j, hj⟩))

/-- Starting every task at zero meets any deadline when all three task lengths are zero. -/
private theorem sched_feasible_mk3_of_allZero {jobs : List (List ℕ)} {D : ℕ}
    (hall : ∀ j < jobs.length, ∀ k < 3, (jobs.getD j []).getD k 0 = 0) :
    FlowShopSchedulingFeasible (3, jobs, D) := by
  have hlen (p : Fin 3) (j : Fin jobs.length) : len (3, jobs, D) p j = 0 :=
    hall j.val j.isLt p.val p.isLt
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩ <;> simp [hlen]

-- The canonical natural-number decoder is total.
theorem bitDecode_nat_eq (e : List Bool) :
    bitDecode (α := ℕ) e = some (Computability.decodeNat e) := rfl

-- The canonical pair decoder reads a delimited first component, then decodes the rest.
theorem bitDecode_pair_eq {β γ : Type} [MetaMathlibExt.BitstringEncoding β]
    [MetaMathlibExt.BitstringEncoding γ] (x : List Bool) :
    bitDecode (α := β × γ) x =
      match undelimit x with
      | none => none
      | some (block, rest) =>
        match bitDecode block, bitDecode rest with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

private theorem decodeNat_nil : Computability.decodeNat ([] : List Bool) = 0 := rfl

-- A binary payload decodes to `0` exactly when it is empty.
theorem decodeNat_eq_zero_iff (E : List Bool) :
    Computability.decodeNat E = 0 ↔ E = [] := by
  constructor
  · intro h
    by_contra hne
    have hdecode : Computability.decodeNum E = ↑(Computability.decodePosNum E) := by
      unfold Computability.decodeNum
      simp [hne]
    have hne0 : (Computability.decodeNum E : ℕ) ≠ 0 := by
      rw [hdecode]
      have hq := PosNum.to_nat_pos (Computability.decodePosNum E)
      have hcoe : (((Computability.decodePosNum E : PosNum) : Num) : ℕ) =
          ((Computability.decodePosNum E : PosNum) : ℕ) := by simp
      rw [hcoe]
      exact ne_of_gt hq
    simp only [Computability.decodeNat] at h
    exact hne0 h
  · intro h
    rw [h]
    rfl

/-- Decoding the jobs gives one block per job, whose number blocks decode to its task lengths. -/
private theorem decoded_job_blocks {Jp : List Bool} {jobs : List (List ℕ)}
    (hdec : bitDecode Jp = some jobs) :
    ∃ blocks, undelimitBlocks Jp = some blocks ∧ jobs.length = blocks.length ∧
      ∀ j (hj : j < blocks.length), ∃ nums, undelimitBlocks blocks[j] = some nums ∧
        nums.map Computability.decodeNat = jobs.getD j [] := by
  change (undelimitBlocks Jp).bind (List.mapM bitDecode) = some jobs at hdec
  obtain ⟨blocks, hb, hm⟩ := Option.bind_eq_some_iff.mp hdec
  have hrows := List.mapM_eq_some_iff_forall₂.mp hm
  refine ⟨blocks, hb, hrows.length_eq.symm, ?_⟩
  intro j hj
  have hj' : j < jobs.length := hrows.length_eq ▸ hj
  have hjob : bitDecode blocks[j] = some jobs[j] := hrows.get hj hj'
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hjob
  rw [List.getD_eq_getElem _ _ hj']
  exact Option.map_eq_some_iff.mp hjob

/-- Bit-level all-zero test on a jobs payload: every job block parses and its first three
number blocks are empty. -/
private def allZeroBits (Jp : List Bool) : Bool :=
  match undelimitBlocks Jp with
  | none => false
  | some jobss => jobss.all fun job =>
      match undelimitBlocks job with
      | none => false
      | some nums => (nums.getD 0 [] == []) && (nums.getD 1 [] == []) && (nums.getD 2 [] == [])

/-- The framed encoding of `3` prepended by the reduction. -/
private def redConst : List Bool := delimit (Computability.encodeNat 3)

/-- Bitstring reduction from 3-machine flow shop to general flow-shop scheduling. -/
private def redFun (x : List Bool) : List Bool :=
  match undelimit x with
  | none => redConst ++ x
  | some (Jp, E) =>
      let E' := if E == [] && allZeroBits Jp then Computability.encodeNat 1 else E
      redConst ++ delimit Jp ++ E'

open Classical in
private theorem flowShopDec_eq (x : List Bool) :
    MetaMathlibExt.Complexity.NPComplete.FlowShop.flowShopDec x =
    match undelimit x with
    | none => false
    | some (Jp, E) =>
        match bitDecode (α := List (List ℕ)) Jp with
        | none => false
        | some jobsL =>
            decide (MetaMathlibExt.Complexity.NPComplete.FlowShop.WellFormed
                (jobsL, Computability.decodeNat E) ∧
              MetaMathlibExt.Complexity.NPComplete.FlowShop.FlowShopFeasible
                (jobsL, Computability.decodeNat E)) := by
  unfold MetaMathlibExt.Complexity.NPComplete.FlowShop.flowShopDec
  rw [bitDecode_pair_eq]
  cases hux : undelimit x with
  | none => rfl
  | some q =>
    obtain ⟨Jp, E⟩ := q
    cases hj : bitDecode (α := List (List ℕ)) Jp with
    | none => simp [hj, bitDecode_nat_eq]
    | some jobsL => simp [hj, bitDecode_nat_eq]

/-- On a decoded payload, the bit test succeeds exactly when the first three lengths of
each job are zero, with missing lengths read as zero. -/
private theorem allZeroBits_iff {Jp : List Bool} {jobs : List (List ℕ)}
    (hdec : bitDecode Jp = some jobs) :
    allZeroBits Jp = true ↔ ∀ j < jobs.length, ∀ k < 3, (jobs.getD j []).getD k 0 = 0 := by
  obtain ⟨blocks, hb, hlen, hjob⟩ := decoded_job_blocks hdec
  simp only [allZeroBits, hb, List.all_eq_true, List.forall_mem_iff_getElem, hlen]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  obtain ⟨nums, hn, hm⟩ := hjob j hj
  have hzero (k : ℕ) : (nums.map Computability.decodeNat).getD k 0 = 0 ↔ nums.getD k [] = [] := by
    change (nums.map Computability.decodeNat).getD k (Computability.decodeNat []) = 0 ↔ _
    rw [List.getD_map, decodeNat_eq_zero_iff]
  simp only [hn, ← hm, Bool.and_eq_true, beq_iff_eq, hzero]
  rw [Nat.forall_lt_succ_right, Nat.forall_lt_succ_right, Nat.forall_lt_succ_right]
  simp

open Classical in
private theorem schedDec_eq (y : List Bool) : flowShopSchedulingDec y =
    match undelimit y with
    | none => false
    | some (M, R1) =>
        match undelimit R1 with
        | none => false
        | some (Jp, E) =>
            match bitDecode (α := List (List ℕ)) Jp with
            | none => false
            | some jobsL =>
                decide (MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling.WellFormed
                    (Computability.decodeNat M, jobsL, Computability.decodeNat E) ∧
                  MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling.FlowShopSchedulingFeasible
                    (Computability.decodeNat M, jobsL, Computability.decodeNat E)) := by
  unfold flowShopSchedulingDec
  simp only [bitDecode_pair_eq, bitDecode_nat_eq]
  cases hux : undelimit y with
  | none => simp
  | some q =>
    obtain ⟨M, R1⟩ := q
    cases hu2 : undelimit R1 with
    | none =>
      simp [hu2]
    | some q2 =>
      obtain ⟨Jp, E⟩ := q2
      cases hj : bitDecode (α := List (List ℕ)) Jp with
      | none => simp [hu2, hj]
      | some jobsL => simp [hu2, hj]

private theorem decodeNat_pos_of_ne_nil {E : List Bool} (h : E ≠ []) :
    0 < Computability.decodeNat E := by
  have hne : Computability.decodeNat E ≠ 0 :=
    fun hz => h ((decodeNat_eq_zero_iff E).mp hz)
  omega

open Classical in
private theorem redFun_correct (x : List Bool) :
    MetaMathlibExt.Complexity.NPComplete.FlowShop.flowShopDec x =
      flowShopSchedulingDec (redFun x) := by
  rw [flowShopDec_eq, schedDec_eq]
  unfold redFun
  cases hux : undelimit x with
  | none =>
    dsimp only
    unfold redConst
    simp [undelimit_delimit, hux]
  | some q =>
    obtain ⟨Jp, E⟩ := q
    dsimp only
    unfold redConst
    simp only [List.append_assoc, undelimit_delimit]
    cases hj : bitDecode (α := List (List ℕ)) Jp with
    | none => simp
    | some jobsL =>
      dsimp only
      cases E with
      | nil =>
        cases haz : allZeroBits Jp with
        | true =>
          apply Bool.decide_congr
          simp only [Computability.decode_encodeNat, BEq.rfl, Bool.and_self, ↓reduceIte]
          have hall := (allZeroBits_iff hj).mp haz
          have hw := sched_wellFormed_mk3 (jobs := jobsL) (D := 1) (by decide)
          constructor
          · rintro ⟨hwf, -⟩
            exact ⟨hw.mpr hwf, sched_feasible_mk3_of_allZero hall⟩
          · rintro ⟨hwf, -⟩
            exact ⟨hw.mp hwf, feasible_of_sched (sched_feasible_mk3_of_allZero hall)⟩
        | false =>
          apply Bool.decide_congr
          simp only [Computability.decode_encodeNat, BEq.rfl, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
          constructor
          · intro ⟨hwf, hfeas⟩
            have hall := flowShop_D0_allZero hfeas
            have haz' := (allZeroBits_iff hj).mpr hall
            rw [haz] at haz'
            simp at haz'
          · intro ⟨hwf, hfeas⟩
            have h0 : ¬ (0 : ℕ) < (3, jobsL, 0).2.2 := by change ¬ (0 : ℕ) < 0; decide
            exact absurd hwf.2.2 h0
      | cons b E2 =>
        have hDpos : 0 < Computability.decodeNat (b :: E2) :=
          decodeNat_pos_of_ne_nil (by simp)
        apply Bool.decide_congr
        simp only [Computability.decode_encodeNat, List.beq_nil_eq, List.isEmpty_cons,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro ⟨hwf, hfeas⟩
          exact ⟨(sched_wellFormed_mk3 hDpos).mpr hwf, feasible_of_flowShop hfeas⟩
        · intro ⟨hwf, hfeas⟩
          exact ⟨(sched_wellFormed_mk3 hDpos).mp hwf, feasible_of_sched hfeas⟩

/-! ### A regular test for the all-zero, zero-deadline family -/

/-- The encoding of the job `[0, 0, 0]` as a framed list block. -/
private abbrev zjob : List Bool := delimit [false, false, false]

/-- The encoding of the jobs part `(n copies of [0, 0, 0])` followed by an empty deadline. -/
private def zenc (n : ℕ) : List Bool := delimit (List.replicate n zjob).flatten

/-- The framed form of one `zjob` block. -/
private abbrev W : List Bool :=
  [true, true, true, false, true, true, true, false, true, true, true, false, true, false]

private theorem delimit_append (a b : List Bool) :
    delimit (a ++ b) = a.flatMap (fun x => [true, x]) ++ delimit b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [delimit, ih]

private theorem zenc_eq (n : ℕ) : zenc n = (List.replicate n W).flatten ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zenc, List.replicate_succ, List.flatten_cons, delimit_append, ← zenc, ih]
    rfl

/-- Transition function of the automaton recognizing `W* false`: state `k < 14` is the position
inside `W`, `14` accepts, `15` rejects. -/
private def δ (k : ℕ) (b : Bool) : ℕ :=
  if k = 0 then (if b then 1 else 14)
  else if k < 14 then (if b = W.getD k false then (k + 1) % 14 else 15) else 15

private theorem δ_lt (k : ℕ) (b : Bool) : δ k b < 16 := by
  unfold δ
  split_ifs <;> omega

private def run (k : ℕ) (x : List Bool) : ℕ := x.foldl δ k

private theorem run_dead : ∀ x : List Bool, run 15 x = 15
  | [] => rfl
  | _ :: x => run_dead x

private theorem run_acc (x : List Bool) : run 14 x = 14 ↔ x = [] := by
  cases x with
  | nil => simp [run]
  | cons b x =>
    simp only [reduceCtorEq, iff_false]
    change run 15 x ≠ 14
    rw [run_dead]
    omega

private theorem run_W (r : List Bool) : run 0 (W ++ r) = run 0 r := by
  unfold run
  rw [List.foldl_append]
  rfl

private theorem drop_W : ∀ k < 14, W.drop k = W.getD k false :: W.drop (k + 1) := by decide

private theorem run_mid : ∀ (x : List Bool) (k : ℕ), 1 ≤ k → k ≤ 13 → run k x = 14 →
    ∃ r, x = W.drop k ++ r ∧ run 0 r = 14
  | [], k, _, h₂, h => by simp [run] at h; omega
  | b :: x, k, h₁, h₂, h => by
    change run (δ k b) x = 14 at h
    have hk0 : k ≠ 0 := by omega
    by_cases hb : b = W.getD k false
    · have hδ : δ k b = (k + 1) % 14 := by
        unfold δ
        simp only [hk0, ↓reduceIte, show k < 14 by omega, hb]
      rw [hδ] at h
      rw [drop_W k (by omega), ← hb]
      by_cases h13 : k = 13
      · subst h13
        exact ⟨x, rfl, h⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        obtain ⟨r, rfl, hr⟩ := run_mid x (k + 1) (by omega) (by omega) h
        exact ⟨r, rfl, hr⟩
    · have hδ : δ k b = 15 := by
        unfold δ
        simp only [hk0, ↓reduceIte, show k < 14 by omega, hb]
      rw [hδ, run_dead] at h
      omega

private theorem run_zero_iff : ∀ (n : ℕ) (x : List Bool), x.length ≤ n →
    (run 0 x = 14 ↔ ∃ m, x = (List.replicate m W).flatten ++ [false]) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hx)]
    constructor
    · intro h; simp [run] at h
    · rintro ⟨m, hm⟩; simp at hm
  | succ n ih =>
    intro x hx
    constructor
    · intro h
      match x, hx, h with
      | [], _, h => simp [run] at h
      | false :: r, _, h =>
        change run 14 r = 14 at h
        rw [run_acc] at h
        exact ⟨0, by simp [h]⟩
      | true :: r, hx, h =>
        change run 1 r = 14 at h
        obtain ⟨r', rfl, hr'⟩ := run_mid r 1 le_rfl (by omega) h
        have hl : r'.length ≤ n := by simp at hx; omega
        obtain ⟨m, rfl⟩ := (ih r' hl).1 hr'
        exact ⟨m + 1, by simp [List.replicate_succ]⟩
    · rintro ⟨m, rfl⟩
      clear hx ih
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [List.replicate_succ, List.flatten_cons, List.append_assoc, run_W]
        exact ihm

private theorem run_zero_zenc (x : List Bool) : run 0 x = 14 ↔ ∃ n, x = zenc n := by
  rw [run_zero_iff x.length x le_rfl]
  simp only [zenc_eq]

/-- The reduction used below: as `redFun`, but the deadline `1` is supplied exactly on the
regular family of inputs encoding all-zero jobs `[0, 0, 0]` and an empty deadline. -/
private def redFun' (x : List Bool) : List Bool :=
  redConst ++ x ++ (if run 0 x = 14 then [true] else [])

private theorem undelimitBlocks_zjobs (n : ℕ) :
    undelimitBlocks (List.replicate n zjob).flatten =
      some (List.replicate n [false, false, false]) := by
  have h := undelimitBlocks_flatten_delimit (List.replicate n [false, false, false])
  simpa [List.map_replicate] using h

private theorem allZeroBits_zjobs (n : ℕ) : allZeroBits (List.replicate n zjob).flatten = true := by
  unfold allZeroBits
  rw [undelimitBlocks_zjobs]
  simp only [List.all_eq_true, List.mem_replicate]
  rintro job ⟨-, rfl⟩
  rfl

private theorem redFun_zenc (n : ℕ) : redFun (zenc n) = redConst ++ zenc n ++ [true] := by
  have hu : undelimit (zenc n) = some ((List.replicate n zjob).flatten, []) := by
    have := undelimit_delimit (List.replicate n zjob).flatten []
    simpa [zenc] using this
  unfold redFun
  rw [hu]
  simp only [allZeroBits_zjobs, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  simp [zenc, List.append_assoc]
  rfl

private theorem nums_zero {nums : List (List Bool)}
    (h : nums.map Computability.decodeNat = [0, 0, 0]) : nums = [[], [], []] := by
  match nums, h with
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp at h
  | [a, b, c], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    rw [(decodeNat_eq_zero_iff a).1 h.1, (decodeNat_eq_zero_iff b).1 h.2.1,
      (decodeNat_eq_zero_iff c).1 h.2.2]

private theorem jp_zero {Jp : List Bool} {jobsL : List (List ℕ)}
    (hdec : bitDecode (α := List (List ℕ)) Jp = some jobsL)
    (hall : ∀ job ∈ jobsL, job = [0, 0, 0]) :
    ∃ n, Jp = (List.replicate n zjob).flatten := by
  obtain ⟨blocks, hb, hlen, hjob⟩ := decoded_job_blocks hdec
  refine ⟨blocks.length, ?_⟩
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  apply congrArg List.flatten
  rw [List.map_eq_replicate_iff, List.forall_mem_iff_getElem]
  intro j hj
  obtain ⟨nums, hn, hm⟩ := hjob j hj
  have hj' : j < jobsL.length := hlen.symm ▸ hj
  rw [List.getD_eq_getElem _ _ hj', hall _ (List.getElem_mem hj')] at hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hn, nums_zero hm]
  rfl

open Classical in
private theorem redFun'_correct (x : List Bool) :
    MetaMathlibExt.Complexity.NPComplete.FlowShop.flowShopDec x =
      flowShopSchedulingDec (redFun' x) := by
  by_cases hz : ∃ n, x = zenc n
  · obtain ⟨n, rfl⟩ := hz
    have hr : redFun' (zenc n) = redFun (zenc n) := by
      rw [redFun_zenc, redFun']
      simp only [(run_zero_zenc _).2 ⟨n, rfl⟩, ↓reduceIte]
    rw [hr]
    exact redFun_correct _
  · have hr : redFun' x = redConst ++ x := by
      have hn : ¬ run 0 x = 14 := fun h => hz ((run_zero_zenc x).1 h)
      simp only [redFun', hn, ↓reduceIte, List.append_nil]
    rw [hr]
    cases hux : undelimit x with
    | none =>
      have : redFun x = redConst ++ x := by unfold redFun; rw [hux]
      rw [← this]
      exact redFun_correct x
    | some q =>
      obtain ⟨Jp, E⟩ := q
      have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hux
      by_cases hc : E = [] ∧ allZeroBits Jp = true
      · obtain ⟨rfl, haz⟩ := hc
        have hsched : flowShopSchedulingDec (redConst ++ x) = false := by
          rw [schedDec_eq]
          unfold redConst
          simp only [undelimit_delimit, hux]
          cases bitDecode (α := List (List ℕ)) Jp with
          | none => rfl
          | some jobsL =>
            simp only [decide_eq_false_iff_not, not_and]
            intro hwf
            exact absurd hwf.2.2 (by simp [decodeNat_nil])
        rw [hsched, flowShopDec_eq, hux]
        dsimp only
        cases hj : bitDecode (α := List (List ℕ)) Jp with
        | none => rfl
        | some jobsL =>
          dsimp only
          simp only [decide_eq_false_iff_not, not_and]
          intro hwf hfeas
          have hall0 := flowShop_D0_allZero (by simpa [decodeNat_nil] using hfeas)
          have hall : ∀ job ∈ jobsL, job = [0, 0, 0] := by
            intro job hmem
            obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hmem
            have hl : jobsL[j].length = 3 := hwf _ hmem
            have h0 := hall0 j hj' 0 (by decide)
            have h1 := hall0 j hj' 1 (by decide)
            have h2 := hall0 j hj' 2 (by decide)
            rw [List.getD_eq_getElem _ _ hj'] at h0 h1 h2
            match hjob : jobsL[j], hl with
            | [a, b, c], _ =>
              rw [hjob] at h0 h1 h2
              simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
              rw [h0, h1, h2]
          obtain ⟨n, rfl⟩ := jp_zero hj hall
          exact hz ⟨n, by simpa [zenc] using hx⟩
      · have : redFun x = redConst ++ x := by
          unfold redFun
          rw [hux]
          have hne : ¬ ((E == [] && allZeroBits Jp) = true) := by
            simpa [Bool.and_eq_true, beq_iff_eq] using hc
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [hx, List.append_assoc]
        rw [← this]
        exact redFun_correct x

/-! ### Polynomial time

The reduction is a finite-state scan, so `StreamScan.polyScan` bounds its running time. -/

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan)

/-- The streaming form of `redFun'`: the state is `none` before the first bit, then the
automaton state; the prefix `redConst` is emitted with the first bit or at the end. -/
private def stepR : Option (Fin 16) → Bool → Option (Fin 16) × List Bool
  | none, b => (some ⟨δ 0 b, δ_lt 0 b⟩, redConst ++ [b])
  | some k, b => (some ⟨δ k b, δ_lt k b⟩, [b])

private def finishR : Option (Fin 16) → List Bool
  | none => redConst
  | some k => if k.val = 14 then [true] else []

private theorem scan_some : ∀ (x : List Bool) (k : Fin 16),
    scan stepR finishR (some k) x = x ++ (if run k x = 14 then [true] else [])
  | [], k => rfl
  | b :: x, k => by
    rw [scan, stepR, scan_some x]
    rfl

private theorem scan_eq : scan stepR finishR none = redFun' := by
  funext x
  cases x with
  | nil => rfl
  | cons b x =>
    rw [scan, stepR, scan_some x, redFun']
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl

private theorem isPolyTime_redFun' : MetaMathlibExt.ComplexityTheory.IsPolyTime redFun' :=
  scan_eq ▸ polyScan stepR finishR none

/-- **FLOW-SHOP SCHEDULING is NP-hard.** 3-machine flow shop reduces to it by prepending
`m = 3` and supplying the deadline `1` on the regular family of all-zero inputs with an empty
deadline. -/
theorem flowShopScheduling_npHard : ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
    L ∈ MetaMathlibExt.ComplexityTheory.NP →
      Cslib.CookLevin.PolyManyOneRed L flowShopSchedulingDec := fun L hL =>
  Cslib.Complexity.PolyManyOneRed.trans
    (MetaMathlibExt.Complexity.NPComplete.FlowShop.flowShop_npComplete.2 L hL)
    ⟨redFun', isPolyTime_redFun', redFun'_correct⟩


end MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling
