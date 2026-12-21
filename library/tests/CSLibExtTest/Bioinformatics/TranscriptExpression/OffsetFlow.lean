/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.TranscriptExpression.OffsetFlow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MathlibExt.Combinatorics.Graph.ArcNetwork Cslib.Bioinformatics.OffsetFlow
open Cslib.Bioinformatics.OffsetFlow.Slot

namespace OffsetFlowTest

private def t (_ : Unit) : Fin 3 := 0
private def h (_ : Unit) : Fin 3 := 1
private def c (_ : Unit) : ℝ := 1
private def exampleOffset (a : Arc t h c) : ℝ := match a.val with
  | back => 2
  | _ => 1

private theorem net_c (v : Fin 3) : net t h c v = if v = 0 then -1 else if v = 1 then 1 else 0 :=
  by fin_cases v <;> norm_num [net, incidence_mulVec, Finset.sum_filter, h, t, c]

private theorem amount_example (a : Slot (Fin 3) Unit) : amount exampleOffset a =
    match a with
    | forward _ | backward _ => 1
    | enter v => if v = 1 then 0 else 1
    | leave v => if v = 0 then 0 else 1
    | supply v => if v = 1 then 1 else 0
    | drain v => if v = 0 then 1 else 0
    | back => 2 := by
  classical
  rcases a with e | e | v | v | v | v | u
  all_goals try fin_cases v
  all_goals norm_num [amount, Present, exampleOffset, h, t, net_c]

/-- A flat penalty allows forward and backward amounts both equal to one at an optimum.
The isolated third vertex carries a free unit around the return circuit, so the return is
two even though the original source emits only one unit. -/
private theorem flat_isolate : IsOptimal t h c (fun _ _ => 0) exampleOffset ∧
    amount exampleOffset (forward ()) = 1 ∧ amount exampleOffset (backward ()) = 1 ∧
    project c exampleOffset () = 1 ∧ amount exampleOffset back = 2 := by
  classical
  have hfeas : Feasible t h c exampleOffset := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, _⟩
      rcases a with e | e | v | v | v | v | ⟨⟩ <;> norm_num [exampleOffset]
    · intro e
      norm_num [amount_example, c]
    · intro v
      fin_cases v <;> norm_num [amount_example, net_c]
    · intro v
      fin_cases v <;> norm_num [amount_example, net_c]
    · funext v
      rw [net_extend]
      rcases v with v | i <;> first | fin_cases v | fin_cases i
      all_goals norm_num [net, Matrix.mulVec, dotProduct, incidenceMatrix, Slot,
        Fintype.sum_sum_type, Fin.sum_univ_succ, amount_example, arcTail, arcHead, required,
        net_c, h, t, c]
      all_goals
        have hc₁ : ({i : Fin 2 | i.succ = 1} : Finset _).card = 1 := by decide
        have hc₂ : ({i : Fin 2 | i.succ = 2} : Finset _).card = 1 := by decide
        norm_num [hc₁, hc₂]
  refine ⟨⟨hfeas, fun y _ => by simp [offsetCost]⟩, ?_⟩
  norm_num [project, Pi.add_apply, Pi.sub_apply, Function.comp_def, amount_example, c]

private def unitRoute : TerminalPath t h where
  origin := 0
  dest := 1
  edges := [()]
  source := fun _ => by decide +revert
  sink := fun _ => by decide +revert
  walk := walk_singleton rfl rfl
  nodup := List.nodup_singleton _

/-- For one arc of unit coverage and penalty `1 + error`, the attained nonnegative
terminal family has fit one and its optimal canonical offset costs two. -/
private theorem attained_unit_costs :
    ∃ (k : ℕ) (p : Fin k → TerminalPath t h) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧
      let z := lift t h c (edgeVolume (fun i => (p i).edges) w)
      IsOptimal t h c (fun _ x => 1 + x) z ∧
      pathFit c (fun _ x => 1 + x) p w = 1 ∧ offsetCost (fun _ x => 1 + x) z = 2 := by
  let f := fun (_ : Unit) (x : ℝ) => 1 + x
  have hm (e : Unit) : MonotoneOn (f e) (Set.Ici 0) := fun _ _ _ _ hxy => add_le_add le_rfl hxy
  obtain ⟨k, p, w, hw, ho, hcost, hmin⟩ := exists_optimal_offset (tail := t) (head := h)
    Fin.val (fun _ => Nat.zero_lt_one) c (fun _ => zero_le_one) f hm
    (fun _ => (continuous_const.add continuous_id).continuousOn)
  have up := hmin 1 (fun _ => unitRoute) (fun _ => 1) (fun _ => zero_le_one)
  have exactFit : pathFit c f (fun _ : Fin 1 => unitRoute) (fun _ => 1) = 1 := by
    norm_num [pathFit, junctionFit, edgeVolume, unitRoute, c, f]
  rw [exactFit] at up
  have low : 1 ≤ pathFit c f p w := by
    simp [pathFit, junctionFit, f, abs_nonneg]
  have he := le_antisymm up low
  refine ⟨k, p, w, hw, ho, he, ?_⟩
  rw [hcost, he]
  norm_num [f]

/-- For the feasible flat-cost example with an isolated vertex, the junction theorem
balances original source and sink throughput, even though the free return carries two.
The unit-route decomposition attains fit no larger than any nonnegative competitor. -/
private theorem flat_junction_client :
    IsTerminalFlow t h (project c exampleOffset) ∧
      (∑ v, if ∀ a, h a ≠ v then ∑ e, if t e = v then project c exampleOffset e else 0 else 0) =
      (∑ v, if ∀ a, t a ≠ v then ∑ e, if h e = v then project c exampleOffset e else 0 else 0) ∧
      ∀ (n : ℕ) (q : Fin n → TerminalPath t h) (u : Fin n → ℝ), (∀ i, 0 ≤ u i) →
        pathFit c (fun _ _ => 0) (fun _ : Fin 1 => unitRoute) (fun _ => 1) ≤
          pathFit c (fun _ _ => 0) q u := by
  have hh := junctions_of_optimal_offset (c := c) (fun _ => zero_le_one) (fun _ _ _ _ _ _ => le_rfl)
    flat_isolate.1
  refine ⟨hh.1, hh.2.1, hh.2.2 1 _ _ ?_⟩
  funext e
  cases e
  simpa [edgeVolume, unitRoute] using flat_isolate.2.2.2.1.symm

private def src (e : Bool) : Fin 3 := if e then 1 else 0
private def dst (e : Bool) : Fin 3 := if e then 2 else 1
private def cov (e : Bool) : ℝ := if e then 1 else 0

private def chain : TerminalPath src dst where
  origin := 0
  dest := 2
  edges := [false, true]
  source := by intro e; cases e <;> decide
  sink := by intro e; cases e <;> decide
  walk := walk_cons_mk rfl (walk_singleton rfl rfl)
  nodup := by decide

private theorem chain_fit (a : ℝ) :
    pathFit cov (fun _ z => z ^ 2) (fun _ : Unit => chain) (fun _ => a) = a ^ 2 + (a-1)^2 := by
  simp [pathFit, junctionFit, edgeVolume, chain, cov, sq_abs, add_comm]

/-- The actual two-junction chain with coverages zero and one has square fit one half
at weight one half. Every nonnegative integral common load has square fit at least one. -/
private theorem half_vs_integral :
    pathFit cov (fun _ z => z ^ 2) (fun _ : Unit => chain) (fun _ => 1/2) = 1/2 ∧
    (∀ a : ℝ, 1/2 ≤ pathFit cov (fun _ z => z ^ 2) (fun _ : Unit => chain) (fun _ => a)) ∧
    ∀ n : ℕ, 1 ≤ pathFit cov (fun _ z => z ^ 2) (fun _ : Unit => chain) (fun _ => n) := by
  simp only [chain_fit]
  refine ⟨by norm_num, fun a => by nlinarith [sq_nonneg (a - 1/2)], ?_⟩
  rintro (_ | n)
  · norm_num
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]

/-- Both directions charge their constant term on each of two labeled junctions:
the canonical offset for the half-weight chain costs two more than its path fit. -/
private theorem shifted_cost :
    let p := fun _ : Unit => chain
    let w := fun _ : Unit => (1/2 : ℝ)
    let f := fun (_ : Bool) (z : ℝ) => 1 + z^2
    offsetCost f (lift src dst cov (edgeVolume (fun i => (p i).edges) w)) = pathFit cov f p w + 2 :=
  by
    dsimp only
    rw [cost_lift (terminalFlow_edgeVolume (fun _ : Unit => chain) (fun _ => by norm_num))]
    norm_num [pathFit]

/-- The length-zero path at an isolated vertex makes zero junction contribution whatever
its real weight. This covers the convention that a vertex can be both source and sink. -/
private theorem isolated_empty (r : ℝ) :
    ∃ p : TerminalPath (fun _ : Empty => ()) (fun _ => ()), p.edges = [] ∧
      pathFit (fun _ => 0) (fun _ z => z) (fun _ : Unit => p) (fun _ => r) = 0 := by
  exact ⟨⟨(), (), [], (fun e => nomatch e), (fun e => nomatch e), walk_nil, .nil⟩,
    rfl, by simp [pathFit, junctionFit]⟩

private def pt (_ : Bool) : Bool := false
private def ph (_ : Bool) : Bool := true
private def pc (_ : Bool) : ℝ := 1

private def excessive (a : Arc pt ph pc) : ℝ := match a.val with
  | forward e => if e then 2 else 0
  | backward e => if e then 0 else 2
  | _ => 2

private theorem pnet (v : Bool) : net pt ph pc v = if v then 2 else -2 := by
  cases v <;> norm_num [net, incidence_mulVec, Finset.sum_filter, pt, ph, pc]

private theorem pamount (a : Slot Bool Bool) : amount excessive a =
    match a with
    | forward e => if e then 2 else 0
    | backward e => if e then 0 else 2
    | enter v | drain v => if v then 0 else 2
    | leave v | supply v => if v then 2 else 0
    | back => 2 := by
  classical
  rcases a with e | e | v | v | v | v | u
  all_goals try cases v
  all_goals norm_num [amount, Present, excessive, pnet, pt, ph]

open scoped Classical in
/-- With two parallel arcs of coverage one, reversing two units on one and forwarding two
on the other satisfies the physical balance equations and saturates both demands. It still
has a negative projected load, and the actual backward capacity rejects the assignment. -/
private theorem reverse_cap_essential :
    (net (fun a : Arc pt ph pc => arcTail pt ph a.val) (fun a => arcHead pt ph a.val)
      excessive = required pt ph pc) ∧
    (∀ a, 0 ≤ excessive a) ∧ amount excessive (supply true) = 2 ∧
    amount excessive (drain false) = 2 ∧ project pc excessive false = -1 ∧
    ¬Feasible pt ph pc excessive := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext v
    rw [net_extend]
    rcases v with v | i
    · cases v <;> norm_num [net, Matrix.mulVec, dotProduct, incidenceMatrix, Slot,
        Fintype.sum_sum_type, pamount, arcTail, arcHead, required, pt, ph, pc]
    · fin_cases i <;> norm_num [net, Matrix.mulVec, dotProduct, incidenceMatrix, Slot,
        Fintype.sum_sum_type, pamount, arcTail, arcHead, required, pt, ph, pc]
  · rintro ⟨a, _⟩
    rcases a with e | e | v | v | v | v | u <;> simp [excessive] <;> split <;> norm_num
  · norm_num [pamount]
  · norm_num [pamount]
  · norm_num [project, Function.comp_def, pamount, pc]
  · intro hf
    have h := hf.2.1 false
    norm_num [pamount, pc] at h

/-- On the two-edge chain, lifting the half-unit path gives actual nonzero forward and
backward adjustments on different junctions, a half-unit return, and the required supply
is negative under the incoming-minus-outgoing convention. -/
private theorem chain_lift_values :
    let z := lift src dst cov (edgeVolume (fun _ : Unit => chain.edges) (fun _ => 1/2))
    amount z (forward false) = 1/2 ∧ amount z (backward true) = 1/2 ∧
      amount z back = 1/2 ∧ required src dst cov (.inr 2) = -1 := by
  dsimp only
  norm_num [amount, Present, lift, liftValue, edgeVolume, chain, src, dst, cov, required,
    net, Matrix.mulVec, incidenceMatrix, dotProduct, Fin.sum_univ_succ]

private def middleTail : Bool ⊕ Bool → Fin 3 := Sum.elim (fun _ => 0) (fun _ => 1)
private def middleHead : Bool ⊕ Bool → Fin 3 := Sum.elim (fun _ => 1) (fun _ => 2)
private def through (a b : Bool) : TerminalPath middleTail middleHead where
  origin := 0
  dest := 2
  edges := [.inl a, .inr b]
  source := by rintro (i | i) <;> decide +revert
  sink := by rintro (i | i) <;> decide +revert
  walk := walk_cons_mk rfl (walk_singleton rfl rfl)
  nodup := by simp

/-- Two distinct ways of pairing parallel entering and leaving arcs at a middle vertex
realize identical unit loads. For unit target coverage both have zero absolute-error fit. -/
private theorem distinct_pairings :
    let p := fun b => through b b
    let q := fun b => through b (!b)
    let w := fun _ : Bool => (1 : ℝ)
    p false ≠ q false ∧ edgeVolume (fun i => (p i).edges) w = (fun _ => 1) ∧
      edgeVolume (fun i => (q i).edges) w = (fun _ => 1) ∧
      pathFit (fun _ => 1) (fun _ y => y) p w = 0 ∧
      pathFit (fun _ => 1) (fun _ y => y) q w = 0 := by
  dsimp only
  have vol (swap : Bool) : edgeVolume (fun i => (through i (if swap then !i else i)).edges)
      (fun _ => 1) = fun _ => 1 := by
    funext e
    rcases e with a | a <;> cases a <;> cases swap <;> norm_num [edgeVolume, through]
  have hp := vol false
  have hq := vol true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hp hq
  refine ⟨?_, hp, hq, ?_, ?_⟩
  · intro eq
    have hh := congrArg TerminalPath.edges eq
    simp [through] at hh
  · simp [pathFit, hp, junctionFit]
  · simp [pathFit, hq, junctionFit]

private def loopTail (e : Fin 3) : Fin 3 := if e = 0 then 0 else 1
private def loopHead (e : Fin 3) : Fin 3 := if e = 2 then 2 else 1
private def loopTrail : TerminalPath loopTail loopHead where
  origin := 0
  dest := 2
  edges := [0, 1, 2]
  source := by intro e; fin_cases e <;> decide
  sink := by intro e; fin_cases e <;> decide
  walk := walk_cons_mk rfl (walk_cons_mk rfl (walk_singleton rfl rfl))
  nodup := by decide

/-- On the graph with arcs `0 → 1`, `1 → 1` and `1 → 2`, the arc-simple terminal walk
using the loop has zero absolute error at unit weight and unit coverage. Any tuple of
terminal walks omitting that loop, in particular any tuple of vertex-simple paths, has
error at least one irrespective of its weights. -/
private theorem loop_trail_gap :
    pathFit (fun _ => 1) (fun _ x => x) (fun _ : Unit => loopTrail) (fun _ => 1) = 0 ∧
    ∀ (n : ℕ) (p : Fin n → TerminalPath loopTail loopHead) (w : Fin n → ℝ),
      (∀ i, 1 ∉ (p i).edges) → 1 ≤ pathFit (fun _ => 1) (fun _ x => x) p w := by
  constructor
  · norm_num [pathFit, junctionFit, edgeVolume, loopTrail, Fin.sum_univ_succ]
  · intro n p w h
    have hv : edgeVolume (fun i => (p i).edges) w 1 = 0 := by
      simp [edgeVolume, fun i => List.count_eq_zero_of_not_mem (h i)]
    unfold pathFit junctionFit
    have one : (1 : ℝ) = |edgeVolume (fun i => (p i).edges) w 1 - 1| := by rw [hv]; norm_num
    exact one.le.trans
      (Finset.single_le_sum (f := fun e => |edgeVolume (fun i => (p i).edges) w e - 1|)
        (fun e _ => abs_nonneg _) (Finset.mem_univ 1))

end OffsetFlowTest
