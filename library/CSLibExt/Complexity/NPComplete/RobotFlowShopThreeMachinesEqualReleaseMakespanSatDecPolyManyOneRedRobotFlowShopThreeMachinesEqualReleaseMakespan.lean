/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanDefs
import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedIntervalSchedulingRecurrence
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessingSatDecPolyManyOneRedRobotFlowShopEqualProcessing
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to the three-machine robot flow shop with equal processing times and release dates

Each job visits three machines in order, with common positive processing time `p` and a
job-specific release date and two transport times. One robot handles both transports of every
job, with no time for empty moves. The question is whether all jobs can finish by the given
bound. See `RobotFlowShopThreeMachinesEqualReleaseMakespanDefs` for the model and encoding.

We compose the SAT reduction of `RobotFlowShopEqualProcessing` with a reduction derived here.
The indexing of the three source stages in `two_iff` follows the proving module
`RobotFlowShopEqualProcessingSatDecPolyManyOneRedRobotFlowShopEqualProcessing`.

Add a third machine, with zero second transports and zero release dates. The third machine can
repeat the second machine's schedule one processing time later, so increase the bound by that
processing time. Conversely, deleting the last operation recovers the tighter bound.

The two-machine problem allows zero processing time and forbids a zero-length transport from
falling strictly inside another transport. In the target, such a transport occupies no slots.
So for `n` jobs, first replace each original duration `d` by `B * d + 1`, where `B = 3n + 1`,
and the original bound `K` by `B * K + 3n`. Multiply each start by `B`, then add a distinct
offset from one of three bands of `n` ticks (first machine, robot, second machine), using
midpoint order within each band. Rounding each start down after division by `B` recovers a
schedule of the original durations. The empty shop maps to a fixed yes-instance, and failed
decoding to a malformed instance.

Source:
S. Knust, *Shop-scheduling problems with transportation*, PhD thesis, Universität Osnabrück
(1999) (not available; the result is recorded by Brucker and Knust);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class `f_1ro` (flow-shop problems with
transportation times and a single robot), entry `F3;R1|p_ij=p;t_ik;r_i|C_max` (minimal NP-hard
in the strong sense, citing Knust 1999);
J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with transportation
times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216,
doi:10.1016/S0166-218X(00)00316-4 (the robot model).
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan

open Cslib.Algorithms.Lean.TimeM (IntervalCompatible intervalCompatible_iff_disjoint_Ico)
open RobotFlowShopEqualProcessing (RobotFlowShopEqualProcessingInstance
  RobotFlowShopEqualProcessingFeasible robotFlowShopEqualProcessingDec toFlowShop)
open FlowShopScheduling (len)

-- The first three stages, with the source's endpoint convention even for duration zero.
private def Runs {n : ℕ} (p K : ℕ) (t : Fin n → ℕ) : Prop :=
  ∃ a b c : Fin n → ℕ,
    (∀ i, a i + p ≤ b i ∧ b i + t i ≤ c i ∧ c i + p ≤ K) ∧
    Pairwise (IntervalCompatible a (fun i => a i + p)) ∧
    Pairwise (IntervalCompatible b (fun i => b i + t i)) ∧
    Pairwise (IntervalCompatible c (fun i => c i + p))

private theorem two_iff (p K : ℕ) (ts : List ℕ) {n : ℕ} (hn : n = ts.length) :
    RobotFlowShopEqualProcessingFeasible (p, ts, K) ↔
      Runs p K (fun i : Fin n => ts.get (i.cast hn)) := by
  obtain rfl : (ts.map (fun t => [p, t, p])).length = n := (List.length_map _).trans hn.symm
  let I := toFlowShop (p, ts, K)
  let t (i : Fin I.2.1.length) := ts.get (i.cast hn)
  have lengths (m : Fin 3) (i : Fin I.2.1.length) : len I m i = [p, t i, p].getD m 0 := by
    unfold len
    rw [List.getD_eq_getElem _ _ i.isLt]
    simp [I, toFlowShop, t]
  change FlowShopScheduling.FlowShopSchedulingFeasible I ↔ Runs p K t
  constructor
  · rintro ⟨s, hd, hs, ho⟩
    have row (m : Fin 3) : Pairwise (IntervalCompatible (s m)
        (fun i => s m i + [p, t i, p].getD m 0)) := by
      intro i j hij
      simpa only [lengths, IntervalCompatible] using hs m i j hij
    refine ⟨s (0 : Fin 3), s (1 : Fin 3), s (2 : Fin 3), ?_, row 0, row 1, row 2⟩
    intro i
    have h₁ := ho (0 : Fin 3) (by change 1 < 3; decide) i
    have h₂ := ho (1 : Fin 3) (by change 2 < 3; decide) i
    have h₃ := hd (2 : Fin 3) i
    rw [lengths] at h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨a, b, c, h, ha, hb, hc⟩
    refine ⟨![a, b, c], ?_, ?_, ?_⟩
    · intro m i
      obtain ⟨h₁, h₂, h₃⟩ := h i
      change Fin 3 at m
      rw [lengths]
      change _ ≤ K
      fin_cases m
      · exact h₁.trans ((Nat.le_add_right _ _).trans (h₂.trans ((Nat.le_add_right _ _).trans h₃)))
      · exact h₂.trans ((Nat.le_add_right _ _).trans h₃)
      · exact h₃
    · intro m i j hij
      change Fin 3 at m
      rw [lengths, lengths]
      fin_cases m
      · exact ha hij
      · exact hb hij
      · exact hc hij
    · intro m hm i
      change Fin 3 at m
      rw [lengths]
      fin_cases m
      · exact (h i).1
      · exact (h i).2.1
      · exact absurd hm (by change ¬3 < 3; decide)

-- Zero second transports let the third machine follow the second with a fixed delay.
private theorem three_iff (I : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance)
    (p K : ℕ) (t : Job I → ℕ) (hp : 0 < p) (ht : ∀ i, 0 < t i)
    (hj : ∀ i, I.1.get i = (t i, 0, 0)) (hK : I.2 = (p, K + p)) :
    RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible I ↔ Runs p K t := by
  have row (s d : Job I → ℕ) (hd : ∀ i, 0 < d i) :
      (∀ i j, i ≠ j → Disjoint (Finset.Ico (s i) (s i + d i))
        (Finset.Ico (s j) (s j + d j))) ↔ Pairwise (IntervalCompatible s (fun i => s i + d i)) := by
    have h (i j : Job I) := intervalCompatible_iff_disjoint_Ico (start := s)
      (finish := fun i => s i + d i) (a := i) (b := j)
      (Nat.lt_add_of_pos_right (hd i)) (Nat.lt_add_of_pos_right (hd j))
    simp only [← Finset.disjoint_coe, Finset.coe_Ico, Pairwise, h]
  unfold RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible IsEqualRobotSchedule
  simp only [firstTransport, secondTransport, releaseDate, hj, hK, Nat.add_zero,
    Finset.Ico_self, Finset.disjoint_empty_right, implies_true, and_true, Nat.zero_le,
    true_and, Nat.add_le_add_iff_right]
  constructor
  · rintro ⟨a, b, c, e, f, ⟨ho, ha, hc, _, hb⟩, hf⟩
    refine ⟨a, b, c, ?_, (row a _ (fun _ => hp)).mp ha, (row b _ ht).mp hb,
      (row c _ (fun _ => hp)).mp hc⟩
    intro i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ho i
    exact ⟨h₁, h₂, h₃.trans (h₄.trans (hf i))⟩
  · rintro ⟨a, b, c, ho, ha, hb, hc⟩
    refine ⟨a, b, c, fun i => c i + p, fun i => c i + p, ⟨?_,
      (row a _ (fun _ => hp)).mpr ha, (row c _ (fun _ => hp)).mpr hc, ?_,
      (row b _ ht).mpr hb⟩, fun i => (ho i).2.2⟩
    · exact fun i => ⟨(ho i).1, (ho i).2.1, le_rfl, le_rfl⟩
    · apply (row _ (fun _ => p) (fun _ => hp)).mpr
      intro i j hij
      exact (hc hij).imp (fun h => Nat.add_le_add_right h p) (fun h => Nat.add_le_add_right h p)

-- Sort by twice the midpoint. Even if some durations are zero, an earlier rank always
-- finishes by the next start: equality of midpoints is possible only for two empty steps.
private theorem stretch_row {n : ℕ} (s d : Fin n → ℕ) (B k : ℕ)
    (hs : Pairwise (IntervalCompatible s (fun i => s i + d i))) :
    ∃ u : Fin n → ℕ, (∀ i, B * s i + k ≤ u i ∧ u i < B * s i + k + n) ∧
      Pairwise (IntervalCompatible u (fun i => u i + (B * d i + 1))) := by
  let mid (i) := 2 * s i + d i
  let rank := (Tuple.sort mid).symm
  let u (i) := B * s i + k + (rank i).val
  have ordered (i j) (h : rank i < rank j) : u i + (B * d i + 1) ≤ u j := by
    have hm : mid i ≤ mid j := by
      simpa only [Function.comp_apply, rank, Equiv.apply_symm_apply] using
        Tuple.monotone_sort mid h.le
    have sep : s i + d i ≤ s j := by
      have hne : i ≠ j := fun e => h.ne (congrArg rank e)
      have : s i + d i ≤ s j ∨ s j + d j ≤ s i := hs hne
      unfold mid at hm
      omega
    have := Nat.mul_le_mul_left B sep
    rw [Nat.mul_add] at this
    unfold u
    omega
  refine ⟨u, fun i => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (rank i).isLt _⟩, ?_⟩
  intro i j hij
  exact (lt_or_gt_of_ne (rank.injective.ne hij)).imp (ordered i j) (ordered j i)

private theorem stretch_iff {n : ℕ} (p K : ℕ) (t : Fin n → ℕ) (B : ℕ) (hB : B = 3 * n + 1) :
    Runs p K t ↔ Runs (B * p + 1) (B * K + 3 * n) (fun i => B * t i + 1) := by
  constructor
  · rintro ⟨a, b, c, h, ha, hb, hc⟩
    obtain ⟨x, hx, sx⟩ := stretch_row a (fun _ => p) B 0 ha
    obtain ⟨y, hy, sy⟩ := stretch_row b t B n hb
    obtain ⟨z, hz, sz⟩ := stretch_row c (fun _ => p) B (2 * n) hc
    refine ⟨x, y, z, ?_, sx, sy, sz⟩
    intro i
    obtain ⟨h₁, h₂, h₃⟩ := h i
    have edge {s d r : ℕ} (he : s + d ≤ r) : B * s + B * d ≤ B * r := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ he
    have := edge h₁
    have := edge h₂
    have := edge h₃
    specialize hx i
    specialize hy i
    specialize hz i
    dsimp only
    omega
  · rintro ⟨x, y, z, h, hx, hy, hz⟩
    have pos : 0 < B := by omega
    have edge {s d r : ℕ} (he : s + (B * d + 1) ≤ r) : s / B + d ≤ r / B := by
      rw [← Nat.add_mul_div_left _ _ pos]
      exact Nat.div_le_div_right (by omega)
    refine ⟨fun i => x i / B, fun i => y i / B, fun i => z i / B, ?_,
      fun _ _ hij => (hx hij).imp edge edge, fun _ _ hij => (hy hij).imp edge edge,
      fun _ _ hij => (hz hij).imp edge edge⟩
    intro i
    obtain ⟨h₁, h₂, h₃⟩ := h i
    refine ⟨edge h₁, edge h₂, ?_⟩
    simpa only [Nat.mul_add_div pos, Nat.div_eq_of_lt (show 3 * n < B by omega),
      Nat.add_zero] using edge h₃

private def extend (I : RobotFlowShopEqualProcessingInstance) :
    RobotFlowShopThreeMachinesEqualReleaseMakespanInstance :=
  let n := I.2.1.length
  let B := 3 * n + 1
  let p := B * I.1 + 1
  if decide (n = 0) then ([(0, 0, 0)], 1, 3)
  else (I.2.1.map (fun t => (B * t + 1, 0, 0)), p, B * I.2.2 + 3 * n + p)

private theorem extend_correct (I : RobotFlowShopEqualProcessingInstance) :
    RobotFlowShopEqualProcessingFeasible I ↔
      WellFormed (extend I) ∧
        RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible (extend I) := by
  obtain ⟨p, ts, K⟩ := I
  by_cases h : ts.length = 0
  · have ht := List.eq_nil_of_length_eq_zero h
    subst ts
    rw [show extend (p, [], K) = ([(0, 0, 0)], 1, 3) from rfl]
    constructor
    · intro _
      exact ⟨by simp [WellFormed], fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 2, fun _ => 2,
        by unfold IsEqualRobotSchedule; decide, by decide, by decide⟩
    · intro _
      exact ⟨fun _ _ => 0, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i,
        fun _ _ i => Fin.elim0 i⟩
  let B := 3 * ts.length + 1
  let J := extend (p, ts, K)
  have jobs : J.1 = ts.map (fun t => (B * t + 1, 0, 0)) := by simp [J, extend, h, B]
  have bounds : J.2 = (B * p + 1, B * K + 3 * ts.length + (B * p + 1)) := by
    simp [J, extend, h, B]
  have hw : WellFormed J := by
    simp [WellFormed, jobs, bounds, List.ne_nil_of_length_pos (Nat.pos_of_ne_zero h)]
  have hn : J.1.length = ts.length := by simp [jobs]
  let t (i : Job J) := ts.get (i.cast hn)
  have fields (i : Job J) : J.1.get i = (B * t i + 1, 0, 0) := by
    simp [t, List.get_eq_getElem, jobs]
  change _ ↔ WellFormed J ∧ RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible J
  rw [and_iff_right hw, three_iff J (B * p + 1) (B * K + 3 * ts.length)
    (fun i => B * t i + 1) (by omega) (fun _ => Nat.succ_pos _) fields bounds,
    two_iff p K ts hn]
  simpa only [hn] using stretch_iff p K t B (by rw [hn])

open Cslib.Complexity.PolynomialEncoding FrameLoop
open BitstringEncoding

private theorem poly_extend : PolyRaw extend := by
  have ts : PolyRaw (fun I : RobotFlowShopEqualProcessingInstance => I.2.1) := PolyRaw.snd_fst
  have n := ts.comp PolyRaw.length
  have k := (PolyRaw.const 3).natMul n
  have B := k.comp PolyRaw.succ
  have p := (B.natMul PolyRaw.fst).comp PolyRaw.succ
  have jobs := PolyRaw.listMap (f := fun I t => ((3 * I.2.1.length + 1) * t + 1, 0, 0)) ts
    ((((PolyRaw.fst.comp B).natMul PolyRaw.snd).comp PolyRaw.succ).pair (PolyRaw.const (0, 0)))
  exact PolyRaw.ite ((n.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
    (PolyRaw.const ([(0, 0, 0)], 1, 3))
    (jobs.pair (p.pair (((B.natMul PolyRaw.snd_snd).natAdd k).natAdd p)))

/-- **SAT reduces to ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAKESPAN WITH RELEASE DATES
`F3;R1|p_ij=p;t_ik;r_i|C_max`.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem satDec_polyManyOneRed_robotFlowShopThreeMachinesEqualReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesEqualReleaseMakespanDec
    := by
  classical
  apply RobotFlowShopEqualProcessing.satDec_polyManyOneRed_robotFlowShopEqualProcessing.trans
  have raw := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
    poly_extend ([], 0, 0)
  refine ⟨_, raw.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  cases h : bitDecode (α := RobotFlowShopEqualProcessingInstance) x with
  | none =>
    simp [robotFlowShopEqualProcessingDec, robotFlowShopThreeMachinesEqualReleaseMakespanDec,
      h, bitDecode_bitEncode, WellFormed]
  | some I =>
    rw [Bool.eq_iff_iff]
    simp only [robotFlowShopEqualProcessingDec, robotFlowShopThreeMachinesEqualReleaseMakespanDec,
      Function.comp_apply, h, Option.elim_some, bitDecode_bitEncode, decide_eq_true_eq,
      RobotFlowShopEqualProcessing.WellFormed, true_and]
    exact extend_correct I

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan
