/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopThreeMachinesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.List.GetD
import Mathlib.Data.Num.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to three-machine multi-purpose flow shop

`satDec_polyManyOneRed_mpmFlowShopThreeMachines` assigns each stage its own machine.
The source permits deadline zero. A finite-state scan raises that deadline to one
exactly for lists of three-operation jobs whose processing times are all zero.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines

section Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

-- The schedule conversions and zero-deadline recognizer are adapted from
-- CSLibExt.Complexity.NPComplete.FlowShopScheduling.Hardness.
/-- Feasibility transfers from 3-machine flow shop to `m = 3` scheduling. -/
private theorem feasible_of_flowShop {jobs : List (List ℕ)} {D : ℕ}
    (h : FlowShop.FlowShopFeasible (jobs, D)) :
    FlowShopScheduling.FlowShopSchedulingFeasible
      (3, jobs, D) := by
  obtain ⟨start, hlen, hrows, hjob, hmach⟩ := h
  refine ⟨fun p j => (start.getD j.val []).getD p.val 0, ?_, ?_, ?_⟩
  · intro p j
    dsimp only
    unfold FlowShopScheduling.len
    dsimp only
    have hj := hjob j.val j.isLt
    dsimp only at hj
    fin_cases p <;> dsimp only at hj ⊢ <;> omega
  · intro p j k hne
    dsimp only
    unfold FlowShopScheduling.len
    dsimp only
    have hne' : j.val ≠ k.val := fun he => hne (Fin.ext he)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hmach p.val p.isLt j.val j.isLt k.val k.isLt hlt
    · exact (hmach p.val p.isLt k.val k.isLt j.val j.isLt hgt).symm
  · intro p hp j
    dsimp only
    unfold FlowShopScheduling.len
    dsimp only
    have hj := hjob j.val j.isLt
    dsimp only at hj
    fin_cases p
    · simpa using hj.1
    · simpa using hj.2.1
    · dsimp only at hp; omega

/-- Feasibility transfers from `m = 3` scheduling to 3-machine flow shop. -/
private theorem feasible_of_sched {jobs : List (List ℕ)} {D : ℕ}
    (h : FlowShopScheduling.FlowShopSchedulingFeasible
      (3, jobs, D)) :
    FlowShop.FlowShopFeasible (jobs, D) := by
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

/-- A feasible 3-machine flow-shop instance with deadline `0` has zero processing times
at each of the first three positions (missing positions count as zero). -/
private theorem flowShop_D0_allZero {jobs : List (List ℕ)}
    (h : FlowShop.FlowShopFeasible (jobs, 0)) :
    ∀ j < jobs.length, ∀ k < 3, (jobs.getD j []).getD k 0 = 0 := by
  obtain ⟨start, hlen, hrows, hjob, hmach⟩ := h
  intro j hj k hk
  have hj3 := hjob j hj
  dsimp only at hj3
  interval_cases k
  · omega
  · omega
  · omega

private theorem bitDecode_pair_eq {β γ : Type} [MetaMathlibExt.BitstringEncoding β]
    [MetaMathlibExt.BitstringEncoding γ] (x : List Bool) :
    bitDecode (α := β × γ) x =
      match undelimit x with
      | none => none
      | some (block, rest) =>
        match bitDecode block, bitDecode rest with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

private theorem bitDecode_list_eq {β : Type} [MetaMathlibExt.BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := List β) x = (undelimitBlocks x).bind (·.mapM bitDecode) := rfl

private theorem decodeNat_eq_zero_iff (E : List Bool) :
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

private theorem nums_zero {nums : List (List Bool)}
    (h : nums.map Computability.decodeNat = [0, 0, 0]) : nums = [[], [], []] := by
  match nums, h with
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp at h
  | [a, b, c], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    rw [(decodeNat_eq_zero_iff a).1 h.1, (decodeNat_eq_zero_iff b).1 h.2.1,
      (decodeNat_eq_zero_iff c).1 h.2.2]

private theorem job_bits_zero {b : List Bool}
    (h : bitDecode (α := List ℕ) b = some [0, 0, 0]) : b = [false, false, false] := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨nums, hn, hm⟩ := Option.map_eq_some_iff.1 h
  have hb := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hn
  rw [hb, nums_zero hm]
  rfl

private theorem jobs_bits_zero : ∀ (jobss : List (List Bool)) (jobsL : List (List ℕ)),
    jobss.mapM (bitDecode (α := List ℕ)) = some jobsL → (∀ job ∈ jobsL, job = [0, 0, 0]) →
      jobss = List.replicate jobss.length [false, false, false]
  | [], _, _, _ => rfl
  | b :: bs, jobsL, h, hall => by
    simp only [List.mapM_cons, Bind.bind, Option.bind] at h
    cases hb : bitDecode (α := List ℕ) b with
    | none => simp [hb] at h
    | some j =>
      cases hbs : bs.mapM (bitDecode (α := List ℕ)) with
      | none => simp [hb, hbs] at h
      | some js =>
        have he : j :: js = jobsL := by simpa [hb, hbs] using h
        subst he
        have hj : j = [0, 0, 0] := hall j (by simp)
        rw [hj] at hb
        rw [job_bits_zero hb, jobs_bits_zero bs js hbs (fun k hk => hall k (by simp [hk]))]
        simp [List.replicate_succ]

private theorem jp_zero {Jp : List Bool} {jobsL : List (List ℕ)}
    (hdec : bitDecode (α := List (List ℕ)) Jp = some jobsL)
    (hall : ∀ job ∈ jobsL, job = [0, 0, 0]) :
    ∃ n, Jp = (List.replicate n zjob).flatten := by
  rw [bitDecode_list_eq] at hdec
  obtain ⟨jobss, hblocks, hmap⟩ := Option.bind_eq_some_iff.mp hdec
  have hJp := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hblocks
  refine ⟨jobss.length, ?_⟩
  rw [hJp, jobs_bits_zero jobss jobsL hmap hall, List.map_replicate]
  simp


private def machines : List (List ℕ) := [[0], [1], [2]]

private def embed (i : FlowShop.FlowShopInstance) : MPMFlowShopInstance :=
  ((3, i), machines)

private theorem fixed_machine (i : FlowShop.FlowShopInstance) (p : Fin 3) :
    machineSet (embed i) p = [p.val] := by
  fin_cases p <;> rfl

private theorem feasible_iff (i : FlowShop.FlowShopInstance) :
    MPMFlowShopThreeMachinesFeasible (embed i) ↔ FlowShop.FlowShopFeasible i := by
  rcases i with ⟨jobs, D⟩
  constructor
  · rintro ⟨σ, a, ⟨ha, hsep, hord⟩, hd⟩
    apply feasible_of_sched
    refine ⟨σ, hd, ?_, hord⟩
    intro p j k hjk
    apply hsep p j p k (fun h => hjk (congrArg Prod.snd h))
    have hj := ha p j
    have hk := ha p k
    rw [fixed_machine (jobs, D) p, List.mem_singleton] at hj hk
    exact hj.trans hk.symm
  · intro h
    obtain ⟨σ, hd, hsep, hord⟩ := feasible_of_flowShop h
    refine ⟨σ, fun p _ => p.val, ⟨?_, ?_, hord⟩, hd⟩
    · intro p j
      rw [fixed_machine (jobs, D) p]
      exact List.mem_singleton.mpr rfl
    · intro p j q k hne he
      obtain rfl : p = q := Fin.ext he
      exact hsep p j k (fun h => hne (by rw [h]))

private theorem wellFormed_iff (i : FlowShop.FlowShopInstance) :
    WellFormed (embed i) ↔ FlowShop.WellFormed i ∧ 0 < i.2 := by
  constructor
  · intro h
    exact ⟨h.1.2.1, h.1.2.2⟩
  · rintro ⟨hw, hd⟩
    refine ⟨⟨?_, hw, hd⟩, rfl, ?_, ?_⟩ <;> dsimp only [embed] <;> decide

private def wrap (x : List Bool) : List Bool :=
  delimit (delimit (bitEncode (3 : ℕ)) ++ x) ++ bitEncode machines

private theorem decode_wrap (x : List Bool) :
    bitDecode (α := MPMFlowShopInstance) (wrap x) =
      (bitDecode (α := FlowShop.FlowShopInstance) x).map embed := by
  unfold wrap
  rw [bitDecode_pair_eq, undelimit_delimit]
  simp only [bitDecode_pair_eq (β := ℕ), undelimit_delimit, bitDecode_bitEncode]
  cases bitDecode (α := FlowShop.FlowShopInstance) x <;> rfl

open Classical in
private theorem wrap_correct (x : List Bool) (h : ¬ ∃ n, x = zenc n) :
    FlowShop.flowShopDec x = mpmFlowShopThreeMachinesDec (wrap x) := by
  unfold FlowShop.flowShopDec mpmFlowShopThreeMachinesDec
  rw [decode_wrap]
  cases hi : bitDecode (α := FlowShop.FlowShopInstance) x with
  | none => rfl
  | some i =>
    simp only [Option.map_some]
    apply Bool.decide_congr
    rw [wellFormed_iff, feasible_iff]
    refine ⟨fun ⟨hwf, hfeas⟩ => ⟨⟨hwf, ?_⟩, hfeas⟩, fun h => ⟨h.1.1, h.2⟩⟩
    by_contra! hz
    have hd : i.2 = 0 := Nat.eq_zero_of_le_zero hz
    rw [bitDecode_pair_eq] at hi
    cases hu : undelimit x with
    | none => simp [hu] at hi
    | some pair =>
      obtain ⟨Jp, E⟩ := pair
      have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      cases hj : bitDecode (α := List (List ℕ)) Jp with
      | none => simp [hu, hj] at hi
      | some jobsL =>
        have he : (jobsL, Computability.decodeNat E) = i := by
          have hn : bitDecode (α := ℕ) E = some (Computability.decodeNat E) := rfl
          simpa [hu, hj, hn] using hi
        subst i
        change Computability.decodeNat E = 0 at hd
        rw [hd] at hfeas
        have hall0 := flowShop_D0_allZero hfeas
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
        exact h ⟨n, by simpa [zenc, (decodeNat_eq_zero_iff E).mp hd] using hx⟩

private theorem zeros_feasible (n D : ℕ) :
    FlowShop.WellFormed (List.replicate n [0, 0, 0], D) ∧
      FlowShop.FlowShopFeasible (List.replicate n [0, 0, 0], D) := by
  constructor
  · simp [FlowShop.WellFormed, List.mem_replicate]
  · apply feasible_of_sched
    have hl : ∀ p j, FlowShopScheduling.len (3, List.replicate n [0, 0, 0], D) p j = 0 := by
      intro p j
      unfold FlowShopScheduling.len
      dsimp only
      rw [List.getD_eq_getElem _ _ j.isLt, List.getElem_replicate]
      fin_cases p <;> rfl
    exact ⟨fun _ _ => 0, by simp [hl], by simp [hl], by simp [hl]⟩

private theorem zero_code (n D : ℕ) :
    zenc n ++ bitEncode D =
      bitEncode (List.replicate n ([0, 0, 0] : List ℕ), D) := by
  let row : List ℕ := [0, 0, 0]
  change zenc n ++ bitEncode D =
    delimit (((List.replicate n row).map bitEncode).map delimit).flatten ++ bitEncode D
  rw [List.map_replicate, List.map_replicate]
  rfl

private def adjust (x : List Bool) : List Bool :=
  x ++ if run 0 x = 14 then [true] else []

open Classical in
private theorem correct (x : List Bool) :
    FlowShop.flowShopDec x = mpmFlowShopThreeMachinesDec (wrap (adjust x)) := by
  by_cases h : run 0 x = 14
  · obtain ⟨n, rfl⟩ := (run_zero_zenc x).mp h
    have h0 := zero_code n 0
    rw [show bitEncode (0 : ℕ) = [] from rfl, List.append_nil] at h0
    have h1 : adjust (zenc n) = bitEncode (List.replicate n ([0, 0, 0] : List ℕ), 1) := by
      rw [adjust, ite_eq_left h]
      exact zero_code n 1
    unfold FlowShop.flowShopDec mpmFlowShopThreeMachinesDec
    rw [h1, decode_wrap, h0, bitDecode_bitEncode, bitDecode_bitEncode]
    simp only [Option.map_some]
    apply Bool.decide_congr
    rw [wellFormed_iff, feasible_iff]
    exact iff_of_true (zeros_feasible n 0)
      ⟨⟨(zeros_feasible n 1).1, Nat.zero_lt_one⟩, (zeros_feasible n 1).2⟩
  · rw [adjust, ite_eq_right h, List.append_nil]
    exact wrap_correct x (mt (run_zero_zenc x).mpr h)

private theorem poly_adjust : ComplexityTheory.IsPolyTime adjust := by
  let step (k : Fin 16) (b : Bool) : Fin 16 × List Bool := (⟨δ k b, δ_lt k b⟩, [b])
  let finish (k : Fin 16) := if k.val = 14 then [true] else []
  have hs : ∀ x k, scan step finish k x = x ++ if run k.val x = 14 then [true] else [] := by
    intro x
    induction x with
    | nil => intro k; rfl
    | cons b x ih =>
      intro k
      rw [scan, ih]
      rfl
  have he : scan step finish 0 = adjust := funext fun x => hs x 0
  exact he ▸ polyScan step finish 0

private theorem poly_fixed (bits : List Bool) :
    ComplexityTheory.IsPolyTime (fun _ : List Bool => bits) := by
  let step (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [])
  have he : scan step (fun _ => bits) () = fun _ => bits := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  exact he ▸ polyScan step (fun _ => bits) ()

end Helpers

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.StreamScan in
/-- **SAT reduces to MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE MACHINES (`FMPM3||C_max`).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey, Johnson and Sethi (1976) (`F3||C_max`, the special
case `μⱼ = {Mⱼ}`); Brucker (2004) (model). -/
public theorem satDec_polyManyOneRed_mpmFlowShopThreeMachines :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmFlowShopThreeMachinesDec
    := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    (FlowShop.flowShop_hard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
  refine ⟨fun x => wrap (adjust x), ?_, correct⟩
  exact polyAppend ((polyAppend (poly_fixed (delimit (bitEncode (3 : ℕ)))) poly_adjust).comp
    polyDelimit) (poly_fixed (bitEncode machines))

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines
