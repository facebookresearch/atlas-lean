/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.GameTheory.SymmetricNetworkCongestion.Internal.FlowAlgorithm
import CSLibExt.GameTheory.SymmetricNetworkCongestion.Internal.PolyTime
import MathlibExt.Combinatorics.Graph.MinCostFlow
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time pure equilibria in symmetric network congestion games

The players of a symmetric network congestion game choose simple paths between the same two vertices
of a directed multigraph, and the delay of an arc is a nondecreasing function of its load. This
module describes finite inputs for such games and proves that a pure Nash equilibrium, together with
the minimum-cost flow behind it, can be computed in polynomial time.

## Main definitions

* `Input`: an input, with `Input.WellFormed` for the conditions on labels and delay tables.
* `Input.Path` and `Input.game`: the common strategy set and the congestion game.
* `Input.IsExpandedFlow`, `Input.flowCost` and `Input.IsMinimumFlow`: flows of value `k` in the
  graph with `k` unit-capacity copies of every arc, their cost, and minimum-cost flows.
* `Input.encodeSolution`: a flow and a profile of paths as lists of natural numbers.

## Main result

* `exists_polyTime_minimumFlow_pureNash`: one polynomial-time algorithm computes a minimum-cost flow
  and its decomposition into the paths of a pure Nash equilibrium.

## Implementation notes

The algorithm is `Internal.compute`. It sends one unit after the other along a cheapest walk in the
residual network and then peels one simple path per player off the resulting flow. The residual
potential that it maintains certifies the minimum cost, by
`MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow.minimumCost_of_residualPotential`.
`Internal.polyRaw_compute` proves its running time.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SymmetricNetworkCongestion

open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.GameTheory.PotentialGame

/-- A finite network input: inclusive vertex bound, source, sink, unary player list,
and a list of arcs with tail, head and rational delay tables. Each table entry is a
natural numerator and a positive denominator. Arc indices distinguish parallel arcs.
The existing binary natural, product and list encodings encode this tuple. -/
abbrev Input := ℕ × ℕ × ℕ × List Bool × List (ℕ × ℕ × List (ℕ × ℕ))

namespace Input

/-- The number of players, represented explicitly rather than in binary. -/
def playerCount (I : Input) : ℕ := I.2.2.2.1.length

/-- The finite vertex set, including every label up to the inclusive bound. -/
abbrev Vertex (I : Input) := Fin (I.1 + 1)

/-- Arc identities are indices in the input arc list. -/
abbrev Edge (I : Input) := Fin I.2.2.2.2.length

/-- The common source; well-formed inputs ensure that reduction modulo the bound
does not change the supplied label. -/
def source (I : Input) : I.Vertex := Fin.ofNat (I.1 + 1) I.2.1

/-- The common sink: the input's sink label, reduced modulo bound + 1 to a vertex (unchanged
on well-formed inputs). -/
def sink (I : Input) : I.Vertex := Fin.ofNat (I.1 + 1) I.2.2.1

/-- The tail of arc `e`: the first entry of the `e`-th input arc, reduced modulo bound + 1. -/
def tail (I : Input) (e : I.Edge) : I.Vertex :=
  Fin.ofNat (I.1 + 1) (I.2.2.2.2.get e).1

/-- The head of arc `e`: the second entry of the `e`-th input arc, reduced modulo bound + 1. -/
def head (I : Input) (e : I.Edge) : I.Vertex :=
  Fin.ofNat (I.1 + 1) (I.2.2.2.2.get e).2.1

/-- The delay at load `j`, using table index `j - 1`. Loads outside `1, …, k`
are clamped to the first or last entry; these values do not affect player costs. -/
def delay (I : Input) (e : I.Edge) (j : ℕ) : ℚ :=
  let c := (I.2.2.2.2.get e).2.2.getD
    (min (j - 1) (I.playerCount - 1)) (0, 1)
  (c.1 : ℚ) / c.2

/-- Valid labels, distinct terminals, and a nondecreasing table of `k` nonnegative
rational delays on every arc. -/
def WellFormed (I : Input) : Prop :=
  I.2.1 ≤ I.1 ∧ I.2.2.1 ≤ I.1 ∧ I.2.1 ≠ I.2.2.1 ∧
    ∀ e : I.Edge,
      (I.2.2.2.2.get e).1 ≤ I.1 ∧ (I.2.2.2.2.get e).2.1 ≤ I.1 ∧
      (I.2.2.2.2.get e).2.2.length = I.playerCount ∧
      (∀ c ∈ (I.2.2.2.2.get e).2.2, 0 < c.2) ∧ Monotone (I.delay e)

/-- The common strategy set: all directed simple source-to-sink paths. Distinct
arrival vertices, also distinct from the source, exclude repeated arcs and cycles. -/
abbrev Path (I : Input) :=
  {l : List I.Edge // IsArcWalk I.tail I.head I.source I.sink l ∧
    (I.source :: l.map I.head).Nodup}

/-- The symmetric network game, reusing the congestion-game costs and potential.
Simple paths use each original arc at most once. -/
noncomputable def game (I : Input) :
    CongestionGame (Fin I.playerCount) I.Edge (fun _ => I.Path) where
  uses _ p := p.val.toFinset
  delay e j := (I.delay e j : ℝ)

/-- The `k` separately identified parallel copies of each original arc. -/
abbrev ExpandedArc (I : Input) := I.Edge × Fin I.playerCount

/-- A natural-valued flow on the expanded graph, with unit capacities, conservation
at internal vertices and net source outflow exactly `k`. -/
def IsExpandedFlow (I : Input) (f : I.ExpandedArc → ℕ) : Prop :=
  IsArcFeasible (fun a => I.tail a.1) (fun a => I.head a.1)
    (fun _ => 1) I.source I.sink (fun a => (f a : ℝ)) ∧
    -((incidenceMatrix (fun a => I.tail a.1) (fun a => I.head a.1)).mulVec
      (fun a => (f a : ℝ)) I.source) = (I.playerCount : ℝ)

/-- Expanded-flow cost: copy `j` has cost `dₑ(j + 1)`, the corresponding marginal
increment of Rosenthal's potential. -/
def flowCost (I : Input) (f : I.ExpandedArc → ℕ) : ℚ :=
  ∑ a, I.delay a.1 (a.2.val + 1) * (f a : ℚ)

/-- Integral minimum-cost flow among all unit-capacity flows of value `k`. -/
def IsMinimumFlow (I : Input) (f : I.ExpandedArc → ℕ) : Prop :=
  I.IsExpandedFlow f ∧ ∀ g, I.IsExpandedFlow g → I.flowCost f ≤ I.flowCost g

/-- The finite output lists: flow values in arc-major, copy-minor order, followed
by the original-arc indices of the `k` player paths. -/
def encodeSolution (I : Input) (f : I.ExpandedArc → ℕ)
    (p : Fin I.playerCount → I.Path) : List ℕ × List (List ℕ) :=
  ((List.ofFn fun e : I.Edge =>
      List.ofFn fun j : Fin I.playerCount => f (e, j)).flatten,
    List.ofFn fun i => (p i).val.map Fin.val)

end Input

namespace Input

open Finset Internal

variable {I : Input}

/-! ### The network of an input -/

private abbrev network (I : Input) : Network := networkOf I.2.1 I.2.2.1 I.playerCount I.2.2.2.2

private theorem getD_edge (e : I.Edge) :
    I.2.2.2.2.getD e.val (0, 0, []) = I.2.2.2.2.get e := List.getD_eq_getElem _ _ e.isLt

private theorem val_source (hI : I.WellFormed) : I.source.val = I.network.source :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le hI.1)

private theorem val_sink (hI : I.WellFormed) : I.sink.val = I.network.sink :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le hI.2.1)

private theorem source_ne_sink (hI : I.WellFormed) : I.source ≠ I.sink := fun h =>
  hI.2.2.1 (by have := congrArg Fin.val h; rwa [val_source hI, val_sink hI] at this)

private theorem val_tail (hI : I.WellFormed) (e : I.Edge) : (I.tail e).val = I.network.tail e := by
  change _ = (I.2.2.2.2.getD e.val (0, 0, [])).1
  rw [getD_edge]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hI.2.2.2 e).1)

private theorem val_head (hI : I.WellFormed) (e : I.Edge) : (I.head e).val = I.network.head e := by
  change _ = (I.2.2.2.2.getD e.val (0, 0, [])).2.1
  rw [getD_edge]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hI.2.2.2 e).2.1)

private theorem monotone_delay (hI : I.WellFormed) (e : I.Edge) : Monotone (I.delay e) :=
  (hI.2.2.2 e).2.2.2.2

-- The integer costs are the delays times the common denominator.
private theorem cost_eq (hI : I.WellFormed) (e : I.Edge) {j : ℕ} (hj : j < I.playerCount) :
    (I.network.cost e j : ℚ) = commonDenominator I.2.2.2.2 * I.delay e (j + 1) := by
  obtain ⟨-, -, hlen, hpos, -⟩ := hI.2.2.2 e
  have hcost : I.network.cost e j = ((I.2.2.2.2.get e).2.2.getD j (0, 1)).1 *
      (commonDenominator I.2.2.2.2 / ((I.2.2.2.2.get e).2.2.getD j (0, 1)).2) := by
    rw [← getD_edge]
    rfl
  have hdelay : I.delay e (j + 1) = (((I.2.2.2.2.get e).2.2.getD j (0, 1)).1 : ℚ) /
      ((I.2.2.2.2.get e).2.2.getD j (0, 1)).2 := by
    rw [delay, Nat.add_sub_cancel, min_eq_left (by omega)]
  have hmem : (I.2.2.2.2.get e).2.2.getD j (0, 1) ∈ (I.2.2.2.2.get e).2.2 := by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hj)]
    exact List.getElem_mem _
  rw [hcost, hdelay, Nat.cast_mul, Nat.cast_div (dvd_commonDenominator (List.get_mem _ e) hmem)
    (Nat.cast_ne_zero.2 (hpos _ hmem).ne')]
  ring

private theorem commonDenominator_pos (hI : I.WellFormed) : 0 < commonDenominator I.2.2.2.2 :=
  Internal.commonDenominator_pos fun a ha => by
    obtain ⟨e, rfl⟩ := List.get_of_mem ha
    exact (hI.2.2.2 e).2.2.2.1

private theorem network_isValid (hI : I.WellFormed) (hpath : Nonempty I.Path) :
    I.network.IsValid := by
  refine ⟨fun e he i j hij hj => ?_, Nat.lt_succ_self _, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (monotone_delay hI ⟨e, he⟩ (Nat.succ_le_succ hij))
      (Nat.cast_nonneg (commonDenominator I.2.2.2.2) : (0 : ℚ) ≤ _)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← cost_eq hI ⟨e, he⟩ (hij.trans_lt hj),
      ← cost_eq hI ⟨e, he⟩ hj] at h
    exact_mod_cast h
  · obtain ⟨q⟩ := hpath
    refine ⟨q.val.map Fin.val, fun e he => ?_, ?_⟩
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 he
      exact e.isLt
    · rw [← val_source hI, ← val_sink hI]
      exact walk_map Fin.val Fin.val (fun e _ => (val_tail hI e).symm)
        (fun e _ => (val_head hI e).symm) q.property.1

private theorem exists_path (hI : I.WellFormed) {P : List ℕ} (hP : I.network.IsPath P) :
    ∃ q : I.Path, q.val.map Fin.val = P := by
  obtain ⟨hlt, hw, hs⟩ := hP
  change ∀ e ∈ P, e < I.2.2.2.2.length at hlt
  have hl : (P.pmap Fin.mk hlt : List I.Edge).map Fin.val = P := by simp [List.map_pmap]
  generalize (P.pmap Fin.mk hlt : List I.Edge) = l at hl
  subst hl
  refine ⟨⟨l, ?_, ?_⟩, rfl⟩
  · have h := walk_map (tail := I.tail) (head := I.head) id (Fin.ofNat (I.1 + 1))
      (fun e _ => ?_) (fun e _ => ?_) (walk_of_map Fin.val hw)
    · rwa [List.map_id] at h
    · ext
      rw [id_eq, Function.comp_apply, ← val_tail hI]
      exact (Nat.mod_eq_of_lt (I.tail e).isLt).symm
    · ext
      rw [id_eq, Function.comp_apply, ← val_head hI]
      exact (Nat.mod_eq_of_lt (I.head e).isLt).symm
  · refine List.Nodup.of_map Fin.val ?_
    rw [List.map_map] at hs
    rwa [List.map_cons, val_source hI, List.map_map,
      show Fin.val ∘ I.head = I.network.head ∘ Fin.val from funext (val_head hI)]

/-! ### Flows that fill the copies of each arc in order -/

-- The expanded flow on the first `x e` copies of every arc `e`.
private def initialFlow (I : Input) (x : I.Edge → ℕ) (a : I.ExpandedArc) : ℕ :=
  if a.2.val < x a.1 then 1 else 0

private theorem initialFlow_le_one (x : I.Edge → ℕ) (a : I.ExpandedArc) :
    (I.initialFlow x a : ℝ) ≤ 1 := by
  simp only [initialFlow]
  split_ifs <;> simp

-- The net inflow of a flow of value `k` from the source to the sink.
private def netInflow (I : Input) (v : I.Vertex) : ℝ :=
  I.playerCount * ((if I.sink = v then 1 else 0) - (if I.source = v then 1 else 0))

private theorem mulVec_initialFlow {x : I.Edge → ℕ} (hx : ∀ e, x e ≤ I.playerCount)
    (v : I.Vertex) : (incidenceMatrix (fun a : I.ExpandedArc => I.tail a.1)
      (fun a => I.head a.1)).mulVec (fun a => (I.initialFlow x a : ℝ)) v =
        (incidenceMatrix I.tail I.head).mulVec (fun e => (x e : ℝ)) v := by
  have h : ∀ e, ∑ j, (I.initialFlow x (e, j) : ℝ) = x e := fun e => by
    simp only [initialFlow, ← Nat.cast_sum, ← card_filter]
    rw [Fin.card_filter_val_lt, min_eq_right (hx e)]
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix, Fintype.sum_prod_type]
  exact sum_congr rfl fun e _ => by rw [← h, mul_sum]

private theorem isExpandedFlow_initialFlow (hI : I.WellFormed) {x : I.Edge → ℕ}
    (hx : ∀ e, x e ≤ I.playerCount)
    (hbal : ∀ v, (incidenceMatrix I.tail I.head).mulVec (fun e => (x e : ℝ)) v = I.netInflow v) :
    I.IsExpandedFlow (I.initialFlow x) := by
  refine ⟨⟨fun a => Nat.cast_nonneg _, initialFlow_le_one x, fun v h₁ h₂ => ?_⟩, ?_⟩
  · rw [mulVec_initialFlow hx, hbal, netInflow]
    simp [h₁.symm, h₂.symm]
  · rw [mulVec_initialFlow hx, hbal, netInflow]
    simp [(source_ne_sink hI).symm]

private theorem mulVec_of_isExpandedFlow (hI : I.WellFormed) {g : I.ExpandedArc → ℕ}
    (hg : I.IsExpandedFlow g) (v : I.Vertex) :
    (incidenceMatrix (fun a : I.ExpandedArc => I.tail a.1) (fun a => I.head a.1)).mulVec
      (fun a => (g a : ℝ)) v = I.netInflow v := by
  have hne := source_ne_sink hI
  obtain ⟨⟨-, -, h₁⟩, h₂⟩ := hg
  have h₃ := sum_incidenceMatrix_mulVec_eq_zero (fun a : I.ExpandedArc => I.tail a.1)
    (fun a => I.head a.1) fun a => (g a : ℝ)
  rw [Fintype.sum_eq_add _ _ hne fun v hv => h₁ v hv.1 hv.2] at h₃
  rw [netInflow]
  rcases eq_or_ne v I.source with rfl | hs
  · simp only [hne.symm, ↓reduceIte]
    linarith
  · rcases eq_or_ne v I.sink with rfl | ht
    · simp only [hne, ↓reduceIte]
      linarith
    · simp [h₁ v hs ht, hs.symm, ht.symm]

private theorem mulVec_of_hasValue (hI : I.WellFormed) {x : ℕ → ℕ}
    (hx : I.network.HasValue x I.playerCount) (v : I.Vertex) :
    (incidenceMatrix I.tail I.head).mulVec (fun e => (x e : ℝ)) v = I.netInflow v := by
  have h := hx fun w => if w = v.val then 1 else 0
  rw [← Fin.sum_univ_eq_sum_range (fun e => (x e : ℤ) *
    ((if I.network.head e = v.val then 1 else 0) - (if I.network.tail e = v.val then 1 else 0)))
      I.network.arcs] at h
  have h' : ((∑ e : I.Edge, (x e : ℤ) * ((if I.head e = v then 1 else 0) -
      (if I.tail e = v then 1 else 0)) : ℤ) : ℝ) = I.netInflow v := by
    simp only [← Fin.val_inj, val_head hI, val_tail hI, netInflow, val_source hI, val_sink hI]
    exact_mod_cast h
  rw [← h']
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix]
  push_cast
  exact sum_congr rfl fun e _ => mul_comm _ _

-- Loads with a residual potential give a minimum-cost flow, by the reduced-cost certificate.
private theorem flowCost_initialFlow_le (hI : I.WellFormed) {x : ℕ → ℕ}
    (hx : I.network.IsMinCost x I.playerCount) {g : I.ExpandedArc → ℕ} (hg : I.IsExpandedFlow g) :
    I.flowCost (I.initialFlow fun e => x e) ≤ I.flowCost g := by
  obtain ⟨hle, hval, π, hπ⟩ := hx
  have hD : (0 : ℝ) < commonDenominator I.2.2.2.2 := Nat.cast_pos.2 (commonDenominator_pos hI)
  have hcost : ∀ (e : I.Edge) {j : ℕ}, j < I.playerCount → (I.network.cost e j : ℝ) =
      commonDenominator I.2.2.2.2 * I.delay e (j + 1) := fun e j hj => by
    exact_mod_cast congrArg (Rat.cast (K := ℝ)) (cost_eq hI e hj)
  have hmono : ∀ (e : I.Edge) {i j : ℕ}, i ≤ j → (I.delay e i : ℝ) ≤ I.delay e j :=
    fun e i j hij => Rat.cast_le.2 (monotone_delay hI e hij)
  have h := MinCostFlow.minimumCost_of_residualPotential (l := 0) (u := 1)
    (tail := fun a : I.ExpandedArc => I.tail a.1) (head := fun a => I.head a.1) (b := I.netInflow)
    (f := fun a => (I.initialFlow (fun e => x e) a : ℝ))
    (c := fun a => (I.delay a.1 (a.2.val + 1) : ℝ))
    (π := fun v => (π v.val : ℝ) / commonDenominator I.2.2.2.2)
    ⟨fun a => Nat.cast_nonneg _, initialFlow_le_one _, funext fun v =>
      (mulVec_initialFlow (fun e => hle e e.isLt) v).trans (mulVec_of_hasValue hI hval v)⟩ ?_
    (fun a => (g a : ℝ))
    ⟨hg.1.1, hg.1.2.1, funext (mulVec_of_isExpandedFlow hI hg)⟩
  · have h' : (I.flowCost (I.initialFlow fun e => x e) : ℝ) ≤ I.flowCost g := by
      simpa [flowCost, dotProduct] using h
    exact_mod_cast h'
  · rintro ⟨⟨e, j⟩ | ⟨e, j⟩, ha⟩
    · -- An unused copy costs at least the next unit on its arc.
      have hj : x e ≤ j := by
        rw [MinCostFlow.forward_capacity_pos] at ha
        by_contra hj
        simp [initialFlow, not_le.1 hj] at ha
      have h₁ : (π (I.network.head e) : ℝ) ≤ π (I.network.tail e) + I.network.cost e (x e) := by
        exact_mod_cast (hπ e e.isLt).1 (hj.trans_lt j.isLt)
      rw [hcost e (hj.trans_lt j.isLt)] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (hmono e (Nat.succ_le_succ hj)) hD.le
      change 0 ≤ (I.delay e (j.val + 1) : ℝ) + (π (I.tail e).val : ℝ) / _ -
        (π (I.head e).val : ℝ) / _
      rw [val_tail hI, val_head hI]
      have h₃ := (div_le_iff₀' hD).2 (sub_le_iff_le_add'.2 (h₁.trans (add_le_add_right h₂ _)))
      rw [sub_div] at h₃
      linarith
    · -- A used copy costs at most the last unit on its arc.
      have hj : j < x e := by
        rw [MinCostFlow.reverse_capacity_pos] at ha
        by_contra hj
        simp [initialFlow, hj] at ha
      have h₁ : (π (I.network.tail e) : ℝ) + I.network.cost e (x e - 1) ≤
          π (I.network.head e) := by
        exact_mod_cast (hπ e e.isLt).2 (Nat.zero_lt_of_lt hj)
      have h₃ := hle e e.isLt
      rw [hcost e (by omega), Nat.sub_add_cancel (by omega)] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (hmono e (show j.val + 1 ≤ x e from hj)) hD.le
      change 0 ≤ -(I.delay e (j.val + 1) : ℝ) + (π (I.head e).val : ℝ) / _ -
        (π (I.tail e).val : ℝ) / _
      rw [val_tail hI, val_head hI]
      have h₄ := (le_div_iff₀' hD).2 (le_sub_iff_add_le'.2 ((add_le_add_right h₂ _).trans h₁))
      rw [sub_div] at h₄
      linarith

/-! ### Profiles -/

private theorem load_le (p : Fin I.playerCount → I.Path) (e : I.Edge) :
    I.game.load p e ≤ I.playerCount := by
  simpa [CongestionGame.load] using card_filter_le univ fun i => e ∈ I.game.uses i (p i)

private theorem nodup_path (q : I.Path) : q.val.Nodup :=
  List.Nodup.of_map I.head (List.nodup_cons.1 q.property.2).2

private theorem isExpandedFlow_profile (hI : I.WellFormed) (p : Fin I.playerCount → I.Path) :
    I.IsExpandedFlow (I.initialFlow (I.game.load p)) := by
  refine isExpandedFlow_initialFlow hI (load_le p) fun v => ?_
  have h : (fun e => (I.game.load p e : ℝ)) = edgeVolume (fun i => (p i).val) fun _ => 1 := by
    funext e
    rw [edgeVolume, CongestionGame.load, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [(nodup_path (p i)).count]
    simp [game]
  rw [h, incidenceMatrix_mulVec_edgeVolume (orig := fun _ => I.source) (dest := fun _ => I.sink)
    fun i => (p i).property.1]
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, netInflow]

private theorem flowCost_profile (p : Fin I.playerCount → I.Path) :
    (I.flowCost (I.initialFlow (I.game.load p)) : ℝ) = I.game.potential p := by
  rw [flowCost, Fintype.sum_prod_type, CongestionGame.potential]
  push_cast
  refine sum_congr rfl fun e _ => ?_
  simp only [initialFlow]
  rw [Fin.sum_univ_eq_sum_range (fun j => (I.delay e (j + 1) : ℝ) *
    ((if j < I.game.load p e then 1 else 0 : ℕ) : ℝ)) I.playerCount,
    ← sum_subset (range_mono (load_le p e))]
  · refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_range.1 hj), Nat.cast_one, mul_one]
    rfl
  · intro j _ hj
    simp [mem_range.not.1 hj]

-- Number the users of each arc, and let each of them take the copy with its number.
private theorem exists_lift (p : Fin I.playerCount → I.Path) :
    ∃ lifted : Fin I.playerCount → List I.ExpandedArc,
      (∀ i, (lifted i).map Prod.fst = (p i).val) ∧
        ∀ a, I.initialFlow (I.game.load p) a = ∑ i, (lifted i).count a := by
  classical
  let U (e : I.Edge) : Finset (Fin I.playerCount) := {i | e ∈ I.game.uses i (p i)}
  have hU : ∀ e i, i ∈ U e ↔ e ∈ (p i).val := fun e i => by simp [U, game]
  let copy (i : Fin I.playerCount) (e : I.Edge) : Fin I.playerCount := if h : i ∈ U e then
    ⟨(U e).equivFin ⟨i, h⟩, ((U e).equivFin ⟨i, h⟩).isLt.trans_le (load_le p e)⟩ else i
  refine ⟨fun i => (p i).val.map fun e => (e, copy i e), fun i => by simp [Function.comp_def],
    fun ⟨e, j⟩ => ?_⟩
  have hcount : ∀ i, ((p i).val.map fun e => (e, copy i e)).count (e, j) =
      if i ∈ U e ∧ copy i e = j then 1 else 0 := fun i => by
    rw [((nodup_path (p i)).map fun a b h => (Prod.mk.inj h).1).count]
    refine if_congr ?_ rfl rfl
    simp only [List.mem_map, Prod.mk.injEq, hU]
    constructor
    · rintro ⟨a, ha, rfl, h⟩
      exact ⟨ha, h⟩
    · rintro ⟨ha, h⟩
      exact ⟨e, ha, rfl, h⟩
  simp only [hcount, ← card_filter]
  change (if j.val < (U e).card then 1 else 0) = _
  split_ifs with h
  · refine (card_eq_one.2 ⟨((U e).equivFin.symm ⟨j, h⟩).val, ?_⟩).symm
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hi, hij⟩
      have h' : (U e).equivFin ⟨i, hi⟩ = ⟨j, h⟩ :=
        Fin.ext (by simpa [copy, hi] using congrArg Fin.val hij)
      rw [← h', Equiv.symm_apply_apply]
    · rintro rfl
      exact ⟨Subtype.property _, Fin.ext (by simp [copy])⟩
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 ?_)).symm
    rintro i - ⟨hi, rfl⟩
    simp only [copy, hi, ↓reduceDIte] at h
    exact h ((U e).equivFin ⟨i, hi⟩).isLt

-- The computed paths form a profile whose expanded flow has minimum cost.
private theorem exists_solution (hI : I.WellFormed) (hpath : Nonempty I.Path) :
    ∃ p : Fin I.playerCount → I.Path,
      compute I.2.1 I.2.2.1 I.2.2.2.1 I.2.2.2.2 =
        I.encodeSolution (I.initialFlow (I.game.load p)) p ∧
      I.IsMinimumFlow (I.initialFlow (I.game.load p)) := by
  obtain ⟨hlen, hP, x, hx, hle⟩ :=
    Network.playerPaths_spec (network_isValid hI hpath) (K := I.2.2.2.1) rfl
  have hstart : initialStates I.2.2.2.2 = I.network.states fun _ => 0 :=
    initialStates_eq _ _ _ fun a ha => by
      obtain ⟨e, rfl⟩ := List.get_of_mem ha
      exact (hI.2.2.2 e).2.2.1
  simp only [compute, hstart]
  change (playerPaths I.2.1 I.2.2.1 I.2.2.2.1 (I.network.states fun _ => 0)).length =
    I.playerCount at hlen
  change ∀ P ∈ playerPaths I.2.1 I.2.2.1 I.2.2.2.1 (I.network.states fun _ => 0), _ at hP
  change ∀ e < I.network.arcs, (playerPaths I.2.1 I.2.2.1 I.2.2.2.1
    (I.network.states fun _ => 0)).countP (fun P => decide (e ∈ P)) ≤ x e at hle
  generalize playerPaths I.2.1 I.2.2.1 I.2.2.2.1 (I.network.states fun _ => 0) = Ps at *
  choose p hp using fun i : Fin I.playerCount =>
    exists_path hI (hP (Ps[i.val]'(i.isLt.trans_eq hlen.symm)) (List.getElem_mem _))
  have hofFn : (List.ofFn fun i => (p i).val.map Fin.val) = Ps :=
    List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [hp]
  have hload : ∀ e : I.Edge, Ps.countP (fun P => decide (e.val ∈ P)) = I.game.load p e := by
    intro e
    rw [← hofFn, List.countP_ofFn, CongestionGame.load]
    congr 1
    ext i
    simp [game, Fin.val_inj]
  refine ⟨p, ?_, isExpandedFlow_profile hI p, fun g hg => ?_⟩
  · rw [encodeSolution, hofFn, flowValues_eq hlen]
    simp only [hload, initialFlow]
  · refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) ?_)
      (flowCost_initialFlow_le hI hx hg)
    · have h := hle a.1 a.1.isLt
      rw [hload] at h
      simp only [initialFlow]
      split_ifs <;> omega
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Input

/-! ### The main theorem -/

-- The statement names `hI` and `hpath` but does not mention them again.
set_option linter.unusedVariables false in
/-- **Polynomial-time pure equilibria in symmetric network congestion games.**
There is one polynomial-time algorithm, under the existing bitstring encodings,
which on every well-formed feasible input computes a minimum-cost integral flow
of value `k` in the graph with `k` parallel unit-capacity copies of each arc, of
costs `dₑ(1), …, dₑ(k)`, and its decomposition into `k` simple player paths.
The copies used on each arc form an initial segment, their cost equals the
profile's Rosenthal potential, and the profile globally minimizes that potential
and is a pure Nash equilibrium. The last implication is Rosenthal's exact-potential
theorem `CongestionGame.isExactPotential_potential`.

This is the finite-input version: nonnegative rational delay tables are supplied
explicitly, and the player count is unary so that constructing and returning `k`
paths has polynomial output size. Rational costs reduce to the source's integer
cost model by positive scaling. Nonnegativity permits removal of circulations
without increasing flow cost; the algorithm selects a minimum flow consisting
entirely of the returned paths, including when zero-cost circulations exist.
Feasibility means that a common source-to-sink path exists. The source states its delays as
integers with no sign condition (Section 2); its min-cost-flow step needs nonnegative costs.

Source: A. Fabrikant, C. Papadimitriou and K. Talwar, "The Complexity of Pure Nash
Equilibria", Proceedings of STOC (2004), Theorem 2. -/
theorem exists_polyTime_minimumFlow_pureNash :
    ∃ solve : Input → List ℕ × List (List ℕ),
      MetaMathlibExt.ComplexityTheory.IsPolyTime solve ∧
      ∀ (I : Input) (hI : I.WellFormed) (hpath : Nonempty I.Path),
        ∃ (f : I.ExpandedArc → ℕ) (p : Fin I.playerCount → I.Path),
          solve I = I.encodeSolution f p ∧
          I.IsMinimumFlow f ∧
          (∀ a, f a = if a.2.val < I.game.load p a.1 then 1 else 0) ∧
          (∃ lifted : Fin I.playerCount → List I.ExpandedArc,
            (∀ i, (lifted i).map Prod.fst = (p i).val) ∧
            ∀ a, f a = ∑ i, (lifted i).count a) ∧
          (I.flowCost f : ℝ) = I.game.potential p ∧
          (∀ q, I.game.potential p ≤ I.game.potential q) ∧
          IsPureNash I.game.cost p := by
  refine ⟨fun I => Internal.compute I.2.1 I.2.2.1 I.2.2.2.1 I.2.2.2.2, ?_, fun I hI hpath => ?_⟩
  · have h : Cslib.Complexity.PolynomialEncoding.PolyRaw fun I : Input => I.2.2 :=
      Internal.polyRaw_snd (Internal.polyRaw_snd .id)
    exact (Internal.polyRaw_compute (Internal.polyRaw_fst (Internal.polyRaw_snd .id))
      (Internal.polyRaw_fst h) (Internal.polyRaw_fst (Internal.polyRaw_snd h))
      (Internal.polyRaw_snd (Internal.polyRaw_snd h))).isPolyTime
  · obtain ⟨p, hsolve, hmin⟩ := Input.exists_solution hI hpath
    have hpot : ∀ q, I.game.potential p ≤ I.game.potential q := fun q => by
      rw [← Input.flowCost_profile, ← Input.flowCost_profile]
      exact_mod_cast hmin.2 _ (Input.isExpandedFlow_profile hI q)
    exact ⟨_, p, hsolve, hmin, fun _ => rfl, Input.exists_lift p, Input.flowCost_profile p, hpot,
      I.game.isExactPotential_potential.isPureNash_of_forall_le hpot⟩

end MathlibExt.GameTheory.SymmetricNetworkCongestion
