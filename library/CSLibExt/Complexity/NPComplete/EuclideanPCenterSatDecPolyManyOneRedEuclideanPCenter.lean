/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EuclideanPCenterDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to Euclidean p-center

The reduction lays out variable and clause gadgets using the logical wiring of the
partial-grid dominating-set reduction. It uses disks of radius 100. Separated anchor
points reserve one disk per switch. A finite check of the possible sets of covered
ports rounds each disk to a switch state. The switch states encode a truth assignment
and the propagation of a satisfied literal along each clause row.

The Euclidean p-center hardness result is due to N. Megiddo and K. J. Supowit,
"On the complexity of some common geometric location problems",
SIAM Journal on Computing 13 (1984), 182–196.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EuclideanPCenter

open GeometricTravelingSalesman (point toInt)
open BitstringEncoding ComplexityTheory

private abbrev Coord := ℕ × ℕ
private abbrev Offset := ℤ × ℤ

/-- A switch state that can cover a port. The offset points from the port's block
to the switch's block, in units of the tile width and height. -/
private structure Rule where
  offset : Offset
  isVar : Bool
  anchor : ℕ
  state : ℕ
  deriving DecidableEq

private structure Port where
  pos : Coord
  rules : List Rule
  deriving DecidableEq

private structure Anchor where
  pos : Coord
  centers : List Coord
  deriving DecidableEq

/-! The tables give the anchor points, candidate centers, and ports of one block.
The selected center index of a two-state anchor is its Boolean state. The first
tile anchor has four states, one for each pair of consecutive arms at the crossing. -/

private def variableAnchors : List Anchor := [
  ⟨(1318, 934), [(1337, 1026), (1224, 930)]⟩,
  ⟨(942, 934), [(1036, 930), (923, 1026)]⟩,
  ⟨(641, 1027), [(735, 1030), (627, 934)]⟩,
  ⟨(430, 1037), [(523, 1027), (430, 1131)]⟩,
  ⟨(1602, 1032), [(1525, 1030), (1625, 941)]⟩,
  ⟨(1764, 898), [(1726, 833), (1832, 930)]⟩,
  ⟨(1933, 1122), [(1930, 1029), (2027, 1132)]⟩]

private def variablePorts : List Port := [
  ⟨(1130, 930), [⟨(0, 0), true, 0, 1⟩, ⟨(0, 0), true, 1, 0⟩]⟩,
  ⟨(829, 1030), [⟨(0, 0), true, 1, 1⟩, ⟨(0, 0), true, 2, 0⟩]⟩,
  ⟨(533, 933), [⟨(0, 0), true, 2, 1⟩, ⟨(0, 0), true, 3, 0⟩]⟩,
  ⟨(1431, 1030), [⟨(0, 0), true, 0, 0⟩, ⟨(0, 0), true, 4, 0⟩]⟩,
  ⟨(1633, 847), [⟨(0, 0), true, 4, 1⟩, ⟨(0, 0), true, 5, 0⟩]⟩,
  ⟨(1926, 935), [⟨(0, 0), true, 5, 1⟩, ⟨(0, 0), true, 6, 0⟩]⟩]

private def tileAnchors : List Anchor := [
  ⟨(630, 830), [(632, 737), (724, 832), (637, 924), (536, 833)]⟩,
  ⟨(434, 1037), [(527, 1019), (430, 1131)]⟩,
  ⟨(103, 587), [(35, 525), (139, 630)]⟩,
  ⟨(421, 636), [(327, 630), (445, 727)]⟩,
  ⟨(919, 934), [(825, 930), (933, 1027)]⟩,
  ⟨(1133, 924), [(1039, 933), (1131, 830)]⟩,
  ⟨(1325, 724), [(1231, 730), (1330, 630)]⟩,
  ⟨(1504, 521), [(1428, 530), (1543, 435)]⟩,
  ⟨(334, 137), [(426, 118), (327, 230)]⟩,
  ⟨(222, 414), [(228, 332), (131, 427)]⟩,
  ⟨(440, 425), [(427, 333), (534, 430)]⟩,
  ⟨(736, 525), [(722, 432), (830, 530)]⟩,
  ⟨(914, 723), [(929, 630), (820, 731)]⟩]

private def horizontalInput (isOr : Bool) : Port :=
  if isOr then
    ⟨(37, 431), [⟨(0, 0), false, 2, 0⟩, ⟨(0, 0), false, 9, 1⟩, ⟨(-1, 0), false, 7, 1⟩]⟩
  else
    ⟨(11, 434), [⟨(0, 0), false, 2, 0⟩, ⟨(-1, 0), false, 7, 1⟩]⟩

private def horizontalCore (hasRight : Bool) : Port :=
  if hasRight then
    ⟨(731, 926), [⟨(0, 0), false, 0, 1⟩, ⟨(0, 0), false, 0, 2⟩, ⟨(0, 0), false, 4, 0⟩]⟩
  else
    ⟨(710, 925), [⟨(0, 0), false, 0, 1⟩, ⟨(0, 0), false, 0, 2⟩]⟩

private def tilePorts (isOr hasRight : Bool) : List Port := [
  ⟨(430, 25),
    [⟨(0, 0), false, 8, 0⟩, ⟨(0, -1), false, 1, 1⟩,
      ⟨(0, -1), true, 3, 1⟩, ⟨(-1, -1), true, 6, 1⟩]⟩,
  ⟨(233, 238), [⟨(0, 0), false, 8, 1⟩, ⟨(0, 0), false, 9, 0⟩]⟩,
  ⟨(385, 282), [⟨(0, 0), false, 8, 1⟩, ⟨(0, 0), false, 10, 0⟩]⟩,
  ⟨(628, 430), [⟨(0, 0), false, 10, 1⟩, ⟨(0, 0), false, 11, 0⟩]⟩,
  ⟨(924, 536), [⟨(0, 0), false, 11, 1⟩, ⟨(0, 0), false, 12, 0⟩]⟩,
  ⟨(726, 738), [⟨(0, 0), false, 0, 0⟩, ⟨(0, 0), false, 0, 1⟩, ⟨(0, 0), false, 12, 1⟩]⟩,
  ⟨(544, 927), [⟨(0, 0), false, 0, 2⟩, ⟨(0, 0), false, 0, 3⟩, ⟨(0, 0), false, 1, 0⟩]⟩,
  horizontalInput isOr,
  ⟨(233, 630), [⟨(0, 0), false, 2, 1⟩, ⟨(0, 0), false, 3, 0⟩]⟩,
  ⟨(538, 739), [⟨(0, 0), false, 0, 0⟩, ⟨(0, 0), false, 0, 3⟩, ⟨(0, 0), false, 3, 1⟩]⟩,
  horizontalCore hasRight,
  ⟨(1027, 1026), [⟨(0, 0), false, 4, 1⟩, ⟨(0, 0), false, 5, 0⟩]⟩,
  ⟨(1138, 736), [⟨(0, 0), false, 5, 1⟩, ⟨(0, 0), false, 6, 0⟩]⟩,
  ⟨(1334, 536), [⟨(0, 0), false, 6, 1⟩, ⟨(0, 0), false, 7, 0⟩]⟩]


private def anchors (isVar : Bool) : List Anchor :=
  if isVar then variableAnchors else tileAnchors

private def allPorts (isVar : Bool) : List Port :=
  if isVar then variablePorts
  else tilePorts true true ++ [horizontalInput false, horizontalCore false]

private def place (offset : Offset) (p : Coord) : Offset :=
  (1600 * offset.1 + p.1, 1200 * offset.2 + p.2)

private def normSq (p q : Offset) : ℤ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private def offsets (a b : Bool) : List Offset :=
  if a && b then [(-2, 0), (0, 0), (2, 0)]
  else
    [-2, -1, 0, 1, 2].flatMap fun x =>
      (if a then [-1] else if b then [1] else [-1, 0, 1]).map fun y => (x, y)

private abbrev Observation := Offset × Bool × Port

/-- All ports that can be served by an anchor, expressed in its local coordinates. -/
private def observations (a : Bool) (i : ℕ) : List Observation :=
  [false, true].flatMap fun b =>
    (offsets a b).flatMap fun off =>
      ((allPorts b).filter fun p => decide (∃ r ∈ p.rules,
        r.isVar = a ∧ r.offset = off ∧ r.anchor = i)).map fun p => (off, b, p)

private def seenWith (a : Bool) (i j : ℕ) (o : Observation) : Prop :=
  ⟨o.1, a, i, j⟩ ∈ o.2.2.rules

private instance instDecidableSeenWith (a : Bool) (i j : ℕ) (o : Observation) :
    Decidable (seenWith a i j o) :=
  inferInstanceAs (Decidable (⟨o.1, a, i, j⟩ ∈ o.2.2.rules))

private def observationPos (o : Observation) : Offset :=
  place (-o.1.1, -o.1.2) o.2.2.pos

private theorem port_in_allPorts (b r : Bool) (p : Port) (hp : p ∈ tilePorts b r) :
    p ∈ allPorts false := by
  cases b <;> cases r <;>
    simp [tilePorts, allPorts, horizontalInput, horizontalCore] at hp ⊢ <;> tauto

private theorem anchor_bounds (b : Bool) (a : Anchor) (ha : a ∈ anchors b) :
    a.pos.1 < (if b then 3200 else 1600) ∧ a.pos.2 < 1200 := by
  have h : ∀ a ∈ anchors b, a.pos.1 < (if b then 3200 else 1600) ∧ a.pos.2 < 1200 := by
    cases b <;> decide +kernel
  exact h _ ha

private theorem port_bounds (b : Bool) (p : Port) (hp : p ∈ allPorts b) :
    p.pos.1 < (if b then 3200 else 1600) ∧ p.pos.2 < 1200 := by
  have h : ∀ p ∈ allPorts b, p.pos.1 < (if b then 3200 else 1600) ∧ p.pos.2 < 1200 := by
    cases b <;> decide +kernel
  exact h _ hp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Check all nearby translations and states of the constant-size gadgets.
private theorem anchors_separate (a b : Bool) :
    ∀ off ∈ offsets a b, ∀ p ∈ anchors a, ∀ q ∈ anchors b,
      (a ≠ b ∨ off ≠ (0, 0) ∨ p ≠ q) →
      40000 < normSq (place off p.pos) (place (0, 0) q.pos) := by
  cases a <;> cases b <;> decide +kernel

private def anchorIds (b : Bool) : List ℕ := List.range (anchors b).length

private def anchor (b : Bool) (i : ℕ) : Anchor := (anchors b)[i]?.getD ⟨(0, 0), []⟩

private theorem anchor_mem (b : Bool) (i : ℕ) (hi : i ∈ anchorIds b) :
    anchor b i ∈ anchors b := by
  rw [anchorIds, List.mem_range] at hi
  simp [anchor, List.getElem?_eq_getElem hi, List.getElem_mem]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Check all nearby translations and states of the constant-size gadgets.
private theorem ports_reachable (a b : Bool) :
    ∀ off ∈ offsets a b, ∀ i ∈ anchorIds a, ∀ p ∈ allPorts b,
      normSq (place off (anchor a i).pos) (place (0, 0) p.pos) ≤ 40000 →
      (off, b, p) ∈ observations a i := by
  have h : ∀ off ∈ offsets a b, ∀ i ∈ anchorIds a, ∀ p ∈ allPorts b,
      normSq (place off (anchor a i).pos) (place (0, 0) p.pos) ≤ 40000 →
      ∃ r ∈ p.rules, r.isVar = a ∧ r.offset = off ∧ r.anchor = i := by
    cases a <;> cases b <;> decide +kernel
  intro off hoff i hi p hp hd
  simp only [observations, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨b, by cases b <;> simp, off, hoff, p, ⟨hp, h off hoff i hi p hp hd⟩, rfl⟩

private def stateIds (b : Bool) (i : ℕ) : List ℕ :=
  List.range (anchor b i).centers.length

private def center (b : Bool) (i j : ℕ) : Coord :=
  (anchor b i).centers[j]?.getD (0, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Check all nearby translations and states of the constant-size gadgets.
private theorem roundingTable (a : Bool) :
    ∀ i ∈ anchorIds a, ∀ os ∈ (observations a i).sublists,
      (∀ p ∈ os, ∀ q ∈ os, normSq (observationPos p) (observationPos q) ≤ 40000) →
        ∃ j ∈ stateIds a i, ∀ o ∈ os, seenWith a i j o := by
  cases a <;> decide +kernel

private theorem roundObservations (a : Bool) (i : ℕ) (hi : i ∈ anchorIds a)
    (covered : Observation → Prop)
    (hd : ∀ p ∈ observations a i, ∀ q ∈ observations a i,
      covered p → covered q → normSq (observationPos p) (observationPos q) ≤ 40000) :
    ∃ j ∈ stateIds a i, ∀ o ∈ observations a i, covered o → seenWith a i j o := by
  classical
  let selected := (observations a i).filter fun o => decide (covered o)
  have memSelected (o : Observation) :
      o ∈ selected ↔ o ∈ observations a i ∧ covered o := by simp [selected]
  obtain ⟨j, hj, hs⟩ := roundingTable a i hi selected
    (List.mem_sublists.mpr List.filter_sublist) (fun p hp q hq =>
      hd p ((memSelected p).mp hp).1 q ((memSelected q).mp hq).1
        ((memSelected p).mp hp).2 ((memSelected q).mp hq).2)
  exact ⟨j, hj, fun o ho hc => hs o ((memSelected o).mpr ⟨ho, hc⟩)⟩

private theorem anchor_covered (a : Bool) :
    ∀ i ∈ anchorIds a, ∀ j ∈ stateIds a i,
      normSq (place (0, 0) (anchor a i).pos) (place (0, 0) (center a i j)) ≤ 10000 := by
  cases a <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem port_covered (b : Bool) :
    ∀ p ∈ allPorts b, ∀ r ∈ p.rules,
      r.anchor ∈ anchorIds r.isVar ∧ r.state ∈ stateIds r.isVar r.anchor ∧
      normSq (place (0, 0) p.pos) (place r.offset (center r.isVar r.anchor r.state)) ≤ 10000 := by
  cases b <;> decide +kernel


private abbrev Site := ℕ × ℕ

private def sites (m n : ℕ) : List Site :=
  ((List.range n).map fun j => (2 * j, 0)) ++
    (List.range m).flatMap fun i => (List.range (2 * n)).map fun j => (j, i + 1)

private def isVariable (s : Site) : Bool := s.2 == 0

private def indicator (n : ℕ) (bits : List Bool) (s : Site) : Bool :=
  bits.getD ((s.2 - 1) * (2 * n) + s.1) false

private def portsAt (n : ℕ) (bits : List Bool) (s : Site) : List Port :=
  if isVariable s then variablePorts
  else tilePorts (indicator n bits s) (decide (s.1 + 1 < 2 * n))

private theorem portAt_mem {n : ℕ} {bits : List Bool} {s : Site} {p : Port}
    (hp : p ∈ portsAt n bits s) : p ∈ allPorts (isVariable s) := by
  unfold portsAt at hp
  split at hp
  · simp_all [allPorts]
  · rw [show isVariable s = false by simpa using ‹¬isVariable s = true›]
    exact port_in_allPorts _ _ _ hp

private theorem mem_sites {m n : ℕ} {s : Site} :
    s ∈ sites m n ↔
      (s.2 = 0 ∧ s.1 % 2 = 0 ∧ s.1 / 2 < n) ∨
        (0 < s.2 ∧ s.2 ≤ m ∧ s.1 < 2 * n) := by
  simp only [sites, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, Prod.ext_iff]
  constructor
  · rintro (⟨j, hj, hx, hy⟩ | ⟨i, hi, j, hj, hx, hy⟩) <;> omega
  · rintro (⟨hy, hmod, hj⟩ | ⟨hy, hm, hj⟩)
    · exact Or.inl ⟨s.1 / 2, hj, by omega, hy.symm⟩
    · exact Or.inr ⟨s.2 - 1, by omega, s.1, hj, rfl, by omega⟩

private theorem sites_nodup (m n : ℕ) : (sites m n).Nodup := by
  rw [sites, List.nodup_append, List.nodup_flatMap]
  refine ⟨List.nodup_range.map (fun a b h => by
    have := congrArg Prod.fst h
    dsimp at this
    omega), ⟨?_, ?_⟩, ?_⟩
  · intro i _
    exact List.nodup_range.map fun a b h => congrArg Prod.fst h
  · apply List.nodup_range.imp
    intro i j hij x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hbx⟩ := hy
    apply hij
    have := congrArg Prod.snd (hax.trans hbx.symm)
    dsimp at this
    omega
  · intro x hx y hy hxy
    simp only [List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨i, hi, b, hb, rfl⟩ := hy
    have := congrArg Prod.snd hxy
    dsimp at this
    omega

private def origin (s : Site) : Offset := (s.1, s.2)

private def delta (s t : Site) : Offset := ((s.1 : ℤ) - t.1, (s.2 : ℤ) - t.2)

private theorem normSq_place (s t : Site) (p q : Coord) :
    normSq (place (origin s) p) (place (origin t) q) =
      normSq (place (delta s t) p) (place (0, 0) q) := by
  unfold normSq place origin delta
  dsimp
  ring

private theorem delta_local {m n : ℕ} {s t : Site} {p q : Coord}
    (hs : s ∈ sites m n) (ht : t ∈ sites m n)
    (hp : p.1 < 3200 ∧ p.2 < 1200) (hq : q.1 < 3200 ∧ q.2 < 1200)
    (h : normSq (place (origin s) p) (place (origin t) q) ≤ 40000) :
    delta s t ∈ offsets (isVariable s) (isVariable t) := by
  change
    (1600 * (s.1 : ℤ) + p.1 - (1600 * (t.1 : ℤ) + q.1)) ^ 2 +
      (1200 * (s.2 : ℤ) + p.2 - (1200 * (t.2 : ℤ) + q.2)) ^ 2 ≤ 40000 at h
  let x : ℤ := 1600 * s.1 + p.1 - (1600 * t.1 + q.1)
  let y : ℤ := 1200 * s.2 + p.2 - (1200 * t.2 + q.2)
  change x ^ 2 + y ^ 2 ≤ 40000 at h
  have hX : |x| ≤ 200 := abs_le_of_sq_le_sq
    (by nlinarith only [h, sq_nonneg y]) (by norm_num)
  have hY : |y| ≤ 200 := abs_le_of_sq_le_sq
    (by nlinarith only [h, sq_nonneg x]) (by norm_num)
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hX
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hY
  dsimp [x, y] at hx₁ hx₂ hy₁ hy₂
  have hx : -2 ≤ (delta s t).1 ∧ (delta s t).1 ≤ 2 := by dsimp [delta]; omega
  have hy : -1 ≤ (delta s t).2 ∧ (delta s t).2 ≤ 1 := by dsimp [delta]; omega
  have hxs : (delta s t).1 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hys : (delta s t).2 ∈ ([-1, 0, 1] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [mem_sites] at hs ht
  by_cases hsr : s.2 = 0 <;> by_cases htr : t.2 = 0
  · have h₁ : (delta s t).1 = -2 ∨ (delta s t).1 = 0 ∨ (delta s t).1 = 2 := by
      dsimp [delta] at hx ⊢
      omega
    have h₂ : (delta s t).2 = 0 := by simp [delta, hsr, htr]
    change ((delta s t).1, (delta s t).2) ∈ offsets (isVariable s) (isVariable t)
    rcases h₁ with h₁ | h₁ | h₁ <;> simp [offsets, isVariable, hsr, htr, h₁, h₂]
  · have h₂ : (delta s t).2 = -1 := by dsimp [delta] at hy ⊢; omega
    have hy' : (delta s t).2 ∈ ([-1] : List ℤ) := by simp [h₂]
    have hv₁ : isVariable s = true := by simp [isVariable, hsr]
    have hv₂ : isVariable t = false := by simp [isVariable, htr]
    rw [hv₁, hv₂]
    change delta s t ∈ ([-2, -1, 0, 1, 2] : List ℤ).flatMap (fun x =>
      ([-1] : List ℤ).map fun y => (x, y))
    exact List.mem_flatMap.mpr ⟨_, hxs, List.mem_map.mpr ⟨_, hy', rfl⟩⟩
  · have h₂ : (delta s t).2 = 1 := by dsimp [delta] at hy ⊢; omega
    have hy' : (delta s t).2 ∈ ([1] : List ℤ) := by simp [h₂]
    have hv₁ : isVariable s = false := by simp [isVariable, hsr]
    have hv₂ : isVariable t = true := by simp [isVariable, htr]
    rw [hv₁, hv₂]
    change delta s t ∈ ([-2, -1, 0, 1, 2] : List ℤ).flatMap (fun x =>
      ([1] : List ℤ).map fun y => (x, y))
    exact List.mem_flatMap.mpr ⟨_, hxs, List.mem_map.mpr ⟨_, hy', rfl⟩⟩
  · have hv₁ : isVariable s = false := by simp [isVariable, hsr]
    have hv₂ : isVariable t = false := by simp [isVariable, htr]
    simp only [hv₁, hv₂, offsets, Bool.false_and, Bool.false_eq_true, ite_false]
    exact List.mem_flatMap.mpr ⟨_, hxs, List.mem_map.mpr ⟨_, hys, rfl⟩⟩

private theorem liftBounds (b : Bool) {p : Coord}
    (h : p.1 < (if b then 3200 else 1600) ∧ p.2 < 1200) : p.1 < 3200 ∧ p.2 < 1200 := by
  cases b
  · exact ⟨h.1.trans_le (by decide : 1600 ≤ 3200), h.2⟩
  · exact h

private def allAnchors (m n : ℕ) : List (Site × ℕ) :=
  (sites m n).flatMap fun s => (anchorIds (isVariable s)).map fun i => (s, i)

private theorem mem_allAnchors {m n : ℕ} {a : Site × ℕ} :
    a ∈ allAnchors m n ↔ a.1 ∈ sites m n ∧ a.2 ∈ anchorIds (isVariable a.1) := by
  rcases a with ⟨s, i⟩
  simp [allAnchors]

private theorem allAnchors_nodup (m n : ℕ) : (allAnchors m n).Nodup := by
  rw [allAnchors, List.nodup_flatMap]
  refine ⟨fun s _ => List.nodup_range.map fun a b h => congrArg Prod.snd h, ?_⟩
  apply (sites_nodup m n).imp
  intro s t hst a ha hb
  simp only [List.mem_map] at ha hb
  obtain ⟨i, hi, hia⟩ := ha
  obtain ⟨j, hj, hja⟩ := hb
  exact hst (congrArg Prod.fst (hia.trans hja.symm))

private theorem anchor_injective (b : Bool) :
    ∀ i ∈ anchorIds b, ∀ j ∈ anchorIds b, anchor b i = anchor b j → i = j := by
  cases b <;> decide +kernel

private def anchorPos (a : Site × ℕ) : Offset :=
  place (origin a.1) (anchor (isVariable a.1) a.2).pos

private theorem near_anchors_eq {m n : ℕ} {a b : Site × ℕ}
    (ha : a ∈ allAnchors m n) (hb : b ∈ allAnchors m n)
    (h : normSq (anchorPos a) (anchorPos b) ≤ 40000) : a = b := by
  rw [mem_allAnchors] at ha hb
  have hp := anchor_mem _ _ ha.2
  have hq := anchor_mem _ _ hb.2
  have hoff := delta_local ha.1 hb.1 (liftBounds _ (anchor_bounds _ _ hp))
    (liftBounds _ (anchor_bounds _ _ hq)) h
  by_contra hne
  have hn : isVariable a.1 ≠ isVariable b.1 ∨ delta a.1 b.1 ≠ (0, 0) ∨
      anchor (isVariable a.1) a.2 ≠ anchor (isVariable b.1) b.2 := by
    by_contra! hc
    obtain ⟨-, hd, hc⟩ := hc
    have hs : a.1 = b.1 := by
      have hx := congrArg Prod.fst hd
      have hy := congrArg Prod.snd hd
      dsimp [delta] at hx hy
      exact Prod.ext (by omega) (by omega)
    apply hne
    refine Prod.ext hs ?_
    rw [hs] at ha hc
    exact anchor_injective _ _ ha.2 _ hb.2 hc
  have hbad := anchors_separate _ _ _ hoff _ hp _ hq hn
  rw [anchorPos, anchorPos, normSq_place] at h
  exact (not_lt_of_ge h) hbad

private def castPoint (p : Offset) : ℝ × ℝ := (p.1, p.2)

private def within (p : Offset) (c : ℝ × ℝ) : Prop :=
  ((p.1 : ℝ) - c.1) ^ 2 + ((p.2 : ℝ) - c.2) ^ 2 ≤ 100 ^ 2

private theorem within_cast (p q : Offset) :
    within p (castPoint q) ↔ normSq p q ≤ 10000 := by
  unfold within castPoint normSq
  norm_num
  exact_mod_cast Iff.rfl

private theorem pair_close {p q : Offset} {c : ℝ × ℝ}
    (hp : within p c) (hq : within q c) : normSq p q ≤ 40000 := by
  have hb : (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) ≤ 40000 := by
    unfold within at hp hq
    nlinarith [sq_nonneg ((p.1 : ℝ) + q.1 - 2 * c.1),
      sq_nonneg ((p.2 : ℝ) + q.2 - 2 * c.2)]
  exact_mod_cast hb

private def encodePoint (s : Site) (p : Coord) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((1600 * s.1 + p.1, 0), (1200 * s.2 + p.2, 0))

private theorem point_encodePoint (s : Site) (p : Coord) :
    point (encodePoint s p) = place (origin s) p := by
  simp [point, toInt, encodePoint, place, origin]

private def localPoints (n : ℕ) (bits : List Bool) (s : Site) : List Coord :=
  (anchors (isVariable s)).map Anchor.pos ++ (portsAt n bits s).map Port.pos

private def instanceFor (m n : ℕ) (bits : List Bool) : EuclideanPCenterInstance :=
  ((sites m n).flatMap fun s => (localPoints n bits s).map (encodePoint s),
    (allAnchors m n).length, (100, 1))

private theorem localPoints_nodup (n : ℕ) (bits : List Bool) (s : Site) :
    (localPoints n bits s).Nodup := by
  have h : ∀ isVar isOr hasRight : Bool,
      ((anchors isVar).map Anchor.pos ++
        (if isVar then variablePorts else tilePorts isOr hasRight).map Port.pos).Nodup := by
    decide +kernel
  exact h _ _ _

private theorem localPoints_bounds {n : ℕ} {bits : List Bool} {s : Site} {p : Coord}
    (hp : p ∈ localPoints n bits s) :
    p.1 < (if isVariable s then 3200 else 1600) ∧ p.2 < 1200 := by
  simp only [localPoints, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩
  · exact anchor_bounds _ _ ha
  · exact port_bounds _ _ (portAt_mem hq)

private theorem local_overlap {m n : ℕ} {bits : List Bool} {s t : Site} {p q : Coord}
    (hs : s ∈ sites m n) (ht : t ∈ sites m n)
    (hp : p ∈ localPoints n bits s) (hq : q ∈ localPoints n bits t)
    (h : place (origin s) p = place (origin t) q) : s = t := by
  have hX := congrArg Prod.fst h
  have hY := congrArg Prod.snd h
  simp only [place, origin] at hX hY
  obtain ⟨hpX, hpY⟩ := localPoints_bounds hp
  obtain ⟨hqX, hqY⟩ := localPoints_bounds hq
  have hy : s.2 = t.2 := by omega
  rw [mem_sites] at hs ht
  refine Prod.ext ?_ hy
  by_cases hy₀ : s.2 = 0 <;> simp [isVariable, hy₀, ← hy] at hpX hqX <;> omega

private theorem anchor_count (m n : ℕ) :
    (allAnchors m n).length = n * 7 + m * (2 * n) * 13 := by
  have h (s : Site) : (anchorIds (isVariable s)).length = if s.2 = 0 then 7 else 13 := by
    by_cases hs : s.2 = 0 <;> simp [anchorIds, isVariable, anchors, hs,
      variableAnchors, tileAnchors]
  simp [allAnchors, sites, List.flatMap_append, List.flatMap_map, List.flatMap_assoc,
    List.length_flatMap, h, Nat.mul_assoc]

private theorem instanceFor_wellFormed (m n : ℕ) (bits : List Bool) (hn : 0 < n) :
    WellFormed (instanceFor m n bits) := by
  refine ⟨?_, by simp [instanceFor, anchor_count]; omega, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
  simp only [instanceFor, List.map_flatMap, List.map_map, Function.comp_def, point_encodePoint]
  rw [List.nodup_flatMap]
  refine ⟨?_, (sites_nodup m n).imp_of_mem ?_⟩
  · intro s _
    apply (localPoints_nodup n bits s).map
    intro x y h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    dsimp [place] at hx hy
    exact Prod.ext (by omega) (by omega)
  · intro s t hs ht hst p hp hq
    simp only [List.mem_map] at hp hq
    obtain ⟨x, hx, hxp⟩ := hp
    obtain ⟨y, hy, hyp⟩ := hq
    exact hst (local_overlap hs ht hx hy (hxp.trans hyp.symm))


private abbrev Selection := Site → ℕ → ℕ

private def ruleHolds (m n : ℕ) (selected : Selection) (s : Site) (r : Rule) : Prop :=
  ∃ t ∈ sites m n, delta t s = r.offset ∧ isVariable t = r.isVar ∧
    selected t r.anchor = r.state

private def coversPorts (m n : ℕ) (bits : List Bool) (selected : Selection) : Prop :=
  ∀ s ∈ sites m n, ∀ p ∈ portsAt n bits s, ∃ r ∈ p.rules, ruleHolds m n selected s r

private def validSelection (m n : ℕ) (selected : Selection) : Prop :=
  ∀ a ∈ allAnchors m n, selected a.1 a.2 ∈ stateIds (isVariable a.1) a.2

private theorem localWithin (s t : Site) (p : Coord) (c : ℝ × ℝ) :
    within (place (origin t) p) c ↔
      within (place (delta t s) p) (c.1 - 1600 * s.1, c.2 - 1200 * s.2) := by
  unfold within place origin delta
  push_cast
  ring_nf

private theorem instanceFor_feasible (m n : ℕ) (bits : List Bool) :
    EuclideanPCenterFeasible (instanceFor m n bits) ↔
      ∃ selected : Selection, validSelection m n selected ∧ coversPorts m n bits selected := by
  classical
  let A := allAnchors m n
  have hz : radius (instanceFor m n bits) = 100 := by norm_num [radius, instanceFor]
  have hcov (s : Site) (p : Coord) (hs : s ∈ sites m n)
      (hp : p ∈ localPoints n bits s) :
      encodePoint s p ∈ (instanceFor m n bits).1 :=
    List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
  have hmem (i : Fin A.length) : A[i.1] ∈ A := List.getElem_mem i.2
  have hindex {a : Site × ℕ} (ha : a ∈ A) : ∃ i : Fin A.length, A[i.1] = a := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i, hi⟩, he⟩
  constructor
  · rintro ⟨c, hc⟩
    simp only [hz] at hc
    have cover (s : Site) (p : Coord) (hs : s ∈ sites m n)
        (hp : p ∈ localPoints n bits s) :
        ∃ j : Fin A.length, within (place (origin s) p) (c j) := by
      obtain ⟨j, hj⟩ := hc _ (hcov s p hs hp)
      refine ⟨j, ?_⟩
      rwa [within, ← point_encodePoint]
    have coverAnchor (i : Fin A.length) : ∃ j : Fin A.length, within (anchorPos A[i.1]) (c j) := by
      have hi := mem_allAnchors.mp (hmem i)
      apply cover _ _ hi.1
      exact List.mem_append_left _ (List.mem_map_of_mem (f := Anchor.pos) (anchor_mem _ _ hi.2))
    let disk (i : Fin A.length) : Fin A.length := Classical.choose (coverAnchor i)
    have hdisk (i : Fin A.length) : within (anchorPos A[i.1]) (c (disk i)) :=
      Classical.choose_spec (coverAnchor i)
    -- The disk budget equals the number of anchors, so every disk serves an anchor.
    have diskInj : Function.Injective disk := by
      intro i j h
      have hi := hdisk i
      rw [h] at hi
      have he := near_anchors_eq (hmem i) (hmem j) (pair_close hi (hdisk j))
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff (allAnchors_nodup m n)).mp he
    have diskSurj := Finite.surjective_of_injective diskInj
    have canRound (a : Site × ℕ) (ha : a ∈ A) :
        ∃ j ∈ stateIds (isVariable a.1) a.2, ∀ i : Fin A.length, A[i.1] = a →
          ∀ s ∈ sites m n, ∀ p ∈ portsAt n bits s,
            within (place (origin s) p.pos) (c (disk i)) →
              ⟨delta a.1 s, isVariable a.1, a.2, j⟩ ∈ p.rules := by
      obtain ⟨i, he⟩ := hindex ha
      obtain ⟨has, hai⟩ := mem_allAnchors.mp ha
      let localCenter : ℝ × ℝ := ( (c (disk i)).1 - 1600 * a.1.1,
        (c (disk i)).2 - 1200 * a.1.2)
      obtain ⟨j, hj, hround⟩ := roundObservations _ _ hai
        (fun o => within (observationPos o) localCenter)
        (fun _ _ _ _ h₁ h₂ => pair_close h₁ h₂)
      refine ⟨j, hj, fun i' he' s hs p hp hnear => ?_⟩
      have hii' : i = i' := Fin.ext
        ((List.Nodup.getElem_inj_iff (allAnchors_nodup m n)).mp (he.trans he'.symm))
      subst i'
      have hpa := portAt_mem hp
      have hclose := pair_close (hdisk i) hnear
      rw [he] at hclose
      have hoff := delta_local has hs
        (liftBounds _ (anchor_bounds _ _ (anchor_mem _ _ hai)))
        (liftBounds _ (port_bounds _ _ hpa)) hclose
      rw [anchorPos, normSq_place] at hclose
      have hob := ports_reachable _ _ _ hoff _ hai _ hpa hclose
      apply hround _ hob
      have hdelta : (-(delta a.1 s).1, -(delta a.1 s).2) = delta s a.1 := by
        apply Prod.ext <;> simp [delta]
      simpa only [observationPos, hdelta] using (localWithin a.1 s p.pos (c (disk i))).mp hnear
    let selected : Selection := fun s k =>
      if h : (s, k) ∈ A then Classical.choose (canRound (s, k) h) else 0
    have selectedSpec {a : Site × ℕ} (ha : a ∈ A) :=
      Classical.choose_spec (canRound a ha)
    refine ⟨selected, fun a ha => ?_, fun s hs p hp => ?_⟩
    · change a ∈ A at ha
      simpa only [selected, dite_eq_left ha] using (selectedSpec ha).1
    · obtain ⟨j, hj⟩ := cover s p.pos hs
        (List.mem_append_right _ (List.mem_map_of_mem (f := Port.pos) hp))
      obtain ⟨i, he⟩ := diskSurj j
      let a := A[i.1]
      have ha : a ∈ A := hmem i
      have hsel := (selectedSpec ha).2 i rfl s hs p hp (he ▸ hj)
      refine ⟨⟨delta a.1 s, isVariable a.1, a.2, selected a.1 a.2⟩, ?_,
        a.1, (mem_allAnchors.mp ha).1, rfl, rfl, rfl⟩
      simpa [selected, ha] using hsel
  · rintro ⟨selected, hvalid, hports⟩
    let c : Fin A.length → ℝ × ℝ := fun i =>
      let a := A[i.1]
      castPoint (place (origin a.1) (center (isVariable a.1) a.2 (selected a.1 a.2)))
    refine ⟨c, ?_⟩
    intro q hq
    simp only [instanceFor, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨s, hs, p, hp, rfl⟩ := hq
    rw [point_encodePoint, hz]
    change ∃ i : Fin A.length, within (place (origin s) p) (c i)
    simp only [localPoints, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨a, ha, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp ha
      have hid : k ∈ anchorIds (isVariable s) := List.mem_range.mpr hk
      have hA : (s, k) ∈ A := mem_allAnchors.mpr ⟨hs, hid⟩
      obtain ⟨i, hi⟩ := hindex hA
      refine ⟨i, (within_cast _ _).mpr ?_⟩
      have haeq : anchor (isVariable s) k = a := by
        simpa [anchor, List.getElem?_eq_getElem hk] using he
      simpa [c, hi, normSq_place, delta, haeq] using
        (anchor_covered _ _ hid _ (hvalid _ hA))
    · obtain ⟨r, hr, t, ht, hoff, hv, he⟩ := hports s hs p hp
      obtain ⟨hi, hj, hdist⟩ := port_covered _ _ (portAt_mem hp) _ hr
      have hA : (t, r.anchor) ∈ A := mem_allAnchors.mpr ⟨ht, by simpa only [hv] using hi⟩
      obtain ⟨i, hindex⟩ := hindex hA
      refine ⟨i, (within_cast _ _).mpr ?_⟩
      have hsym : ∀ x y, normSq x y = normSq y x := by intro x y; unfold normSq; ring
      simp only [hindex, he, hv]
      rw [hsym, normSq_place, hoff, hsym]
      exact hdist


private def verticalInput (u : Selection) (s : Site) : Prop :=
  if s.2 = 1 then
    if s.1 % 2 = 0 then u (s.1, 0) 3 = 1 else u (s.1 - 1, 0) 6 = 1
  else u (s.1, s.2 - 1) 1 = 1

private def leftInput (u : Selection) (s : Site) : Prop :=
  0 < s.1 ∧ u (s.1 - 1, s.2) 7 = 1

private theorem local_rule {m n : ℕ} {s : Site} (hs : s ∈ sites m n)
    (u : Selection) (a b : ℕ) :
    ruleHolds m n u s ⟨(0, 0), isVariable s, a, b⟩ ↔ u s a = b := by
  constructor
  · rintro ⟨t, ht, h, -, hu⟩
    have hst : t = s := by
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      simp only [delta] at hx hy
      exact Prod.ext (by omega) (by omega)
    simpa [hst] using hu
  · intro h
    exact ⟨s, hs, by simp [delta], rfl, h⟩

private theorem left_rule {m n : ℕ} {s : Site} (hs : s ∈ sites m n) (hy : 0 < s.2)
    (u : Selection) : ruleHolds m n u s ⟨(-1, 0), false, 7, 1⟩ ↔ leftInput u s := by
  rw [mem_sites] at hs
  constructor
  · rintro ⟨t, ht, h, -, hu⟩
    have hx := congrArg Prod.fst h
    have hy' := congrArg Prod.snd h
    dsimp [delta] at hx hy'
    have he : t = (s.1 - 1, s.2) := Prod.ext (by omega) (by omega)
    exact ⟨by omega, he ▸ hu⟩
  · rintro ⟨hx, h⟩
    exact ⟨(s.1 - 1, s.2), mem_sites.mpr (Or.inr (by omega)),
      Prod.ext (by dsimp [delta]; omega) (by simp [delta]),
      by simp [isVariable, Nat.ne_of_gt hy], h⟩

private theorem below_rule {m n : ℕ} {s : Site} (hs : s ∈ sites m n) (hy : 0 < s.2)
    (u : Selection) (variant : Bool) :
    ruleHolds m n u s ⟨(0, -1), variant, if variant then 3 else 1, 1⟩ ↔
      (if variant then s.2 = 1 ∧ s.1 % 2 = 0 else 1 < s.2) ∧
        u (s.1, s.2 - 1) (if variant then 3 else 1) = 1 := by
  rw [mem_sites] at hs
  constructor
  · rintro ⟨t, ht, h, hkind, hu⟩
    have hx := congrArg Prod.fst h
    have hy' := congrArg Prod.snd h
    dsimp [delta] at hx hy'
    have he : t = (s.1, s.2 - 1) := Prod.ext (by omega) (by omega)
    subst t
    rw [mem_sites] at ht
    cases variant with
    | false =>
      have hrow : s.2 - 1 ≠ 0 := by simpa [isVariable] using hkind
      refine ⟨?_, hu⟩
      change 1 < s.2
      omega
    | true =>
      have hrow : s.2 - 1 = 0 := by simpa [isVariable] using hkind
      refine ⟨?_, hu⟩
      change s.2 = 1 ∧ s.1 % 2 = 0
      omega
  · rintro ⟨hh, hu⟩
    refine ⟨(s.1, s.2 - 1), ?_, Prod.ext (by simp [delta]) (by dsimp [delta]; omega), ?_, hu⟩
    · rw [mem_sites]
      cases variant with
      | false =>
        change 1 < s.2 at hh
        exact Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      | true =>
        obtain ⟨hr, hc⟩ := hh
        exact Or.inl ⟨by dsimp; omega, hc, by dsimp; omega⟩
    · cases variant with
      | false =>
        change 1 < s.2 at hh
        have hn : s.2 - 1 ≠ 0 := by omega
        simp [isVariable, hn]
      | true =>
        obtain ⟨hr, -⟩ := hh
        simp [isVariable, hr]

private theorem below_odd_rule {m n : ℕ} {s : Site} (hs : s ∈ sites m n)
    (u : Selection) :
    ruleHolds m n u s ⟨(-1, -1), true, 6, 1⟩ ↔
      s.2 = 1 ∧ s.1 % 2 = 1 ∧ u (s.1 - 1, 0) 6 = 1 := by
  rw [mem_sites] at hs
  constructor
  · rintro ⟨t, ht, h, hkind, hu⟩
    have hx := congrArg Prod.fst h
    have hy' := congrArg Prod.snd h
    dsimp [delta] at hx hy'
    rw [mem_sites] at ht
    have hrow : t.2 = 0 := by simpa [isVariable] using hkind
    have he : t = (s.1 - 1, 0) := Prod.ext (by omega) hrow
    exact ⟨by omega, by omega, he ▸ hu⟩
  · rintro ⟨hy₀, hx, hu⟩
    exact ⟨(s.1 - 1, 0), mem_sites.mpr (Or.inl (by dsimp; omega)),
      Prod.ext (by dsimp [delta]; omega) (by simp [delta, hy₀]), rfl, hu⟩

private def variableOK (v : ℕ → ℕ) : Prop :=
  (v 0 = 1 ∨ v 1 = 0) ∧ (v 1 = 1 ∨ v 2 = 0) ∧ (v 2 = 1 ∨ v 3 = 0) ∧
  (v 0 = 0 ∨ v 4 = 0) ∧ (v 4 = 1 ∨ v 5 = 0) ∧ (v 5 = 1 ∨ v 6 = 0)

private structure TileOK (v : ℕ → ℕ) (vin hin : Prop) (bit right : Bool) : Prop where
  vertInput : v 8 = 0 ∨ vin
  branch : v 8 = 1 ∨ v 9 = 0
  vert₁ : v 8 = 1 ∨ v 10 = 0
  vert₂ : v 10 = 1 ∨ v 11 = 0
  vert₃ : v 11 = 1 ∨ v 12 = 0
  vertCoreIn : (v 0 = 0 ∨ v 0 = 1) ∨ v 12 = 1
  vertCoreOut : (v 0 = 2 ∨ v 0 = 3) ∨ v 1 = 0
  horizInput : v 2 = 0 ∨ (bit = true ∧ v 9 = 1) ∨ hin
  horiz₁ : v 2 = 1 ∨ v 3 = 0
  horizCoreIn : (v 0 = 0 ∨ v 0 = 3) ∨ v 3 = 1
  horizCoreOut : (v 0 = 1 ∨ v 0 = 2) ∨ (right = true ∧ v 4 = 0)
  horiz₂ : v 4 = 1 ∨ v 5 = 0
  horiz₃ : v 5 = 1 ∨ v 6 = 0
  horiz₄ : v 6 = 1 ∨ v 7 = 0

private theorem tileOK_iff {v : ℕ → ℕ} {vin hin : Prop} {bit right : Bool} :
    TileOK v vin hin bit right ↔
      (v 8 = 0 ∨ vin) ∧ (v 8 = 1 ∨ v 9 = 0) ∧ (v 8 = 1 ∨ v 10 = 0) ∧
      (v 10 = 1 ∨ v 11 = 0) ∧ (v 11 = 1 ∨ v 12 = 0) ∧
      ((v 0 = 0 ∨ v 0 = 1) ∨ v 12 = 1) ∧ ((v 0 = 2 ∨ v 0 = 3) ∨ v 1 = 0) ∧
      (v 2 = 0 ∨ (bit = true ∧ v 9 = 1) ∨ hin) ∧ (v 2 = 1 ∨ v 3 = 0) ∧
      ((v 0 = 0 ∨ v 0 = 3) ∨ v 3 = 1) ∧
      ((v 0 = 1 ∨ v 0 = 2) ∨ (right = true ∧ v 4 = 0)) ∧
      (v 4 = 1 ∨ v 5 = 0) ∧ (v 5 = 1 ∨ v 6 = 0) ∧ (v 6 = 1 ∨ v 7 = 0) := by
  constructor
  · intro h
    exact ⟨h.vertInput, h.branch, h.vert₁, h.vert₂, h.vert₃, h.vertCoreIn, h.vertCoreOut,
      h.horizInput, h.horiz₁, h.horizCoreIn, h.horizCoreOut, h.horiz₂, h.horiz₃, h.horiz₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩

private theorem ports_variable {m n : ℕ} {s : Site} (hs : s ∈ sites m n) (hy : s.2 = 0)
    (bits : List Bool) (u : Selection) :
    (∀ p ∈ portsAt n bits s, ∃ r ∈ p.rules, ruleHolds m n u s r) ↔ variableOK (u s) := by
  have hv : isVariable s = true := by simp [isVariable, hy]
  have hl (i j : ℕ) :
      ruleHolds m n u s ⟨(0, 0), true, i, j⟩ ↔ u s i = j := by
    simpa only [hv] using local_rule hs u i j
  simp [portsAt, hv, variablePorts, variableOK, hl]

set_option maxHeartbeats 800000 in
-- Expand the clauses for all four tile configurations.
private theorem ports_tile {m n : ℕ} {s : Site} (hs : s ∈ sites m n) (hy : 0 < s.2)
    (bits : List Bool) (u : Selection) :
    (∀ p ∈ portsAt n bits s, ∃ r ∈ p.rules, ruleHolds m n u s r) ↔
      TileOK (u s) (verticalInput u s) (leftInput u s) (indicator n bits s)
        (decide (s.1 + 1 < 2 * n)) := by
  have hv : isVariable s = false := by simp [isVariable, Nat.ne_of_gt hy]
  have hl (i j : ℕ) :
      ruleHolds m n u s ⟨(0, 0), false, i, j⟩ ↔ u s i = j := by
    simpa [hv] using local_rule hs u i j
  have hb₁ := below_rule hs hy u false
  have hb₂ := below_rule hs hy u true
  dsimp at hb₁ hb₂
  have hi (Q : Prop) :
      (Q ∨ (1 < s.2 ∧ u (s.1, s.2 - 1) 1 = 1) ∨
        (s.2 = 1 ∧ s.1 % 2 = 0 ∧ u (s.1, s.2 - 1) 3 = 1) ∨
        (s.2 = 1 ∧ s.1 % 2 = 1 ∧ u (s.1 - 1, 0) 6 = 1)) ↔
      Q ∨ verticalInput u s := by
    by_cases hr : s.2 = 1
    · by_cases hc : s.1 % 2 = 0
      · simp [verticalInput, hr, hc]
      · simp [verticalInput, hr, show s.1 % 2 = 1 by omega]
    · simp [verticalInput, hr, show 1 < s.2 by omega]
  simp only [portsAt, hv, Bool.false_eq_true, ite_false]
  generalize indicator n bits s = bit
  generalize (decide (s.1 + 1 < 2 * n)) = right
  cases bit <;> cases right <;>
    simp [tilePorts, horizontalInput, horizontalCore, hl, hb₁, hb₂, below_odd_rule hs u,
      left_rule hs hy u, hi, tileOK_iff, or_assoc, and_assoc]

private theorem variable_implications {u : ℕ → ℕ} (h : variableOK u) :
    (u 3 = 1 → u 0 = 1) ∧ (u 6 = 1 → u 0 = 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> omega

private theorem tile_vertical {u : ℕ → ℕ} {v h : Prop} {bit right : Bool}
    (hw : TileOK u v h bit right) : u 1 = 1 → v := by
  intro ho
  by_contra hn
  have h1 : u 8 = 0 := hw.vertInput.resolve_right hn
  have h2 : u 10 = 0 := hw.vert₁.resolve_left (by omega)
  have h3 : u 11 = 0 := hw.vert₂.resolve_left (by omega)
  have h4 : u 12 = 0 := hw.vert₃.resolve_left (by omega)
  have h5 := hw.vertCoreIn
  have h6 := hw.vertCoreOut
  omega

private theorem tile_horizontal {u : ℕ → ℕ} {v h : Prop} {bit right : Bool}
    (hw : TileOK u v h bit right) (hout : right = true → u 7 = 1) :
    h ∨ (bit = true ∧ v) := by
  have hc : u 0 = 1 ∨ u 0 = 2 := by
    apply hw.horizCoreOut.resolve_right
    rintro ⟨hr, h4⟩
    have h5 := hw.horiz₂.resolve_left (by omega)
    have h6 := hw.horiz₃.resolve_left (by omega)
    have h7 := hw.horiz₄.resolve_left (by omega)
    specialize hout hr
    omega
  have h3 : u 3 = 1 := hw.horizCoreIn.resolve_left (by omega)
  have h2 : u 2 = 1 := hw.horiz₁.resolve_right (by omega)
  rcases hw.horizInput.resolve_left (by omega) with ⟨hb, h9⟩ | h
  · exact Or.inr ⟨hb, hw.vertInput.resolve_left (by
      have h8 := hw.branch.resolve_right (by omega)
      omega)⟩
  · exact Or.inl h

private def literal (a : ℕ → Bool) (j : ℕ) : Bool :=
  if j % 2 = 0 then a (j / 2) else !(a (j / 2))

private def matrixSat (m n : ℕ) (bits : List Bool) : Prop :=
  ∃ a : ℕ → Bool, ∀ i < m, ∃ j < 2 * n,
    indicator n bits (j, i + 1) = true ∧ literal a j = true

private theorem variable_site {m n j : ℕ} (h : j < n) : (2 * j, 0) ∈ sites m n :=
  mem_sites.mpr (Or.inl (by dsimp; omega))

private theorem tile_site {m n i j : ℕ} (hi : i < m) (hj : j < 2 * n) :
    (j, i + 1) ∈ sites m n :=
  mem_sites.mpr (Or.inr (by dsimp; omega))

private theorem matrixSat_of_coversPorts {m n : ℕ} {bits : List Bool} (hn : 0 < n)
    {u : Selection} (h : coversPorts m n bits u) : matrixSat m n bits := by
  let a (j : ℕ) := decide (u (2 * j, 0) 0 = 1)
  have vOK (j : ℕ) (hj : j < n) : variableOK (u (2 * j, 0)) :=
    (ports_variable (variable_site hj) rfl bits u).mp (h _ (variable_site hj))
  have tOK (i j : ℕ) (hi : i < m) (hj : j < 2 * n) :
      TileOK (u (j, i + 1)) (verticalInput u (j, i + 1)) (leftInput u (j, i + 1))
        (indicator n bits (j, i + 1)) (decide (j + 1 < 2 * n)) :=
    (ports_tile (tile_site hi hj) (Nat.zero_lt_succ _) bits u).mp (h _ (tile_site hi hj))
  -- Trace a vertical signal back to the variable block below its column.
  have vertical (i j : ℕ) (hi : i < m) (hj : j < 2 * n)
      (hin : verticalInput u (j, i + 1)) : literal a j = true := by
    induction i with
    | zero =>
      have hw := variable_implications (vOK (j / 2) (by omega))
      by_cases he : j % 2 = 0
      · have hj' : 2 * (j / 2) = j := by omega
        have hv : u (j, 0) 3 = 1 := by simpa [verticalInput, he] using hin
        rw [hj'] at hw
        simp [literal, he, a, hj', hw.1 hv]
      · have hj' : 2 * (j / 2) = j - 1 := by omega
        have hv : u (j - 1, 0) 6 = 1 := by simpa [verticalInput, he] using hin
        rw [hj'] at hw
        simp [literal, he, a, hj', hw.2 hv]
    | succ i ih =>
      have hu : u (j, i + 1) 1 = 1 := by simpa [verticalInput] using hin
      exact ih (by omega) (tile_vertical (tOK i j (by omega) hj) hu)
  refine ⟨a, fun i hi => ?_⟩
  -- Trace the horizontal signal from the end of the row back to an enabled literal.
  have horizontal (j : ℕ) (hj : j < 2 * n)
      (hneed : decide (j + 1 < 2 * n) = true → u (j, i + 1) 7 = 1) :
      ∃ k < 2 * n, indicator n bits (k, i + 1) = true ∧ literal a k = true := by
    induction j with
    | zero =>
      rcases tile_horizontal (tOK i 0 hi hj) hneed with hl | ⟨hb, hv⟩
      · exact (Nat.lt_irrefl _ hl.1).elim
      · exact ⟨0, hj, hb, vertical i 0 hi hj hv⟩
    | succ j ih =>
      rcases tile_horizontal (tOK i (j + 1) hi hj) hneed with hl | ⟨hb, hv⟩
      · exact ih (by omega) (fun _ => hl.2)
      · exact ⟨j + 1, hj, hb, vertical i (j + 1) hi hj hv⟩
  exact horizontal (2 * n - 1) (by omega) (by simp; omega)

private def stateBit (b : Bool) : ℕ := if b then 1 else 0

private def variableSelection (v : Bool) (k : ℕ) : ℕ :=
  stateBit (if k < 4 then v else !v)

private def tileSelection (v h right : Bool) (k : ℕ) : ℕ :=
  if k = 0 then
    if v then (if h then 2 else 3) else (if h then 1 else 0)
  else if k = 1 ∨ 8 ≤ k then stateBit v
  else if k < 4 then stateBit h
  else stateBit (h && right)

private theorem variableSelection_valid (v : Bool) :
    ∀ k ∈ anchorIds true, variableSelection v k ∈ stateIds true k := by
  cases v <;> decide +kernel

private theorem tileSelection_valid (v h r : Bool) :
    ∀ k ∈ anchorIds false, tileSelection v h r k ∈ stateIds false k := by
  cases v <;> cases h <;> cases r <;> decide +kernel

private theorem variableSelection_ok (v : Bool) : variableOK (variableSelection v) := by
  cases v <;> norm_num [variableOK, variableSelection, stateBit]

private theorem tileSelection_ok (v h bit right : Bool) (left : Prop)
    (hh : h = true → left ∨ (bit = true ∧ v = true))
    (last : right = false → h = true) :
    TileOK (tileSelection v h right) (v = true) left bit right := by
  cases v <;> cases h <;> cases bit <;> cases right <;>
    simp at hh last <;> constructor <;> simp [tileSelection, stateBit, hh]

private theorem instanceFor_matrixSat {m n : ℕ} {bits : List Bool} (hn : 0 < n) :
    EuclideanPCenterFeasible (instanceFor m n bits) ↔ matrixSat m n bits := by
  rw [instanceFor_feasible]
  constructor
  · rintro ⟨u, -, hu⟩
    exact matrixSat_of_coversPorts hn hu
  · rintro ⟨a, ha⟩
    classical
    let getCol (i : ℕ) := if hi : i < m then Classical.choose (ha i hi) else 0
    have hg (i : ℕ) (hi : i < m) :
        getCol i < 2 * n ∧ indicator n bits (getCol i, i + 1) = true ∧
          literal a (getCol i) = true := by
      simpa [getCol, hi] using Classical.choose_spec (ha i hi)
    let u : Selection := fun s =>
      if isVariable s then variableSelection (a (s.1 / 2))
      else tileSelection (literal a s.1) (decide (getCol (s.2 - 1) ≤ s.1))
        (decide (s.1 + 1 < 2 * n))
    have uVar (j : ℕ) : u (j, 0) = variableSelection (a (j / 2)) := rfl
    have uTile (i j : ℕ) : u (j, i + 1) =
        tileSelection (literal a j) (decide (getCol i ≤ j)) (decide (j + 1 < 2 * n)) := by
      simp [u, isVariable]
    have hV (i j : ℕ) : verticalInput u (j, i + 1) ↔ literal a j = true := by
      cases i with
      | zero =>
        by_cases hj : j % 2 = 0
        · simp [verticalInput, uVar, variableSelection, stateBit, literal, hj]
        · have he : (j - 1) / 2 = j / 2 := by omega
          simp [verticalInput, uVar, variableSelection, stateBit, literal, hj, he]
      | succ i => simp [verticalInput, uTile, tileSelection, stateBit]
    have hH (i j : ℕ) (hj : j < 2 * n) :
        leftInput u (j, i + 1) ↔ getCol i < j := by
      by_cases hj₀ : j = 0
      · simp [hj₀, leftInput]
      · have hr : j - 1 + 1 < 2 * n := by omega
        simp [leftInput, uTile, tileSelection, stateBit, hr]
        omega
    refine ⟨u, ?_, ?_⟩
    · intro w hw
      obtain ⟨-, hi⟩ := mem_allAnchors.mp hw
      by_cases hv : isVariable w.1 = true
      · simpa [u, hv] using variableSelection_valid (a (w.1.1 / 2)) w.2
          (by simpa [hv] using hi)
      · have hf : isVariable w.1 = false := by simpa using hv
        simpa [u, hf] using tileSelection_valid (literal a w.1.1)
          (decide (getCol (w.1.2 - 1) ≤ w.1.1)) (decide (w.1.1 + 1 < 2 * n)) w.2
          (by simpa [hf] using hi)
    · intro s hs
      rcases mem_sites.mp hs with ⟨hy, hm, hj⟩ | ⟨hy, hi, hj⟩
      · rw [ports_variable hs hy bits u]
        simp [u, isVariable, hy, variableSelection_ok]
      · let i := s.2 - 1
        have hi' : i < m := by dsimp [i]; omega
        have he : s = (s.1, i + 1) := Prod.ext rfl (by dsimp [i]; omega)
        obtain ⟨j, r⟩ := s
        dsimp at he hj
        rw [ports_tile hs hy bits u, he, hV, hH _ _ hj, uTile]
        apply tileSelection_ok
        · intro hle
          by_cases hlt : getCol i < j
          · exact Or.inl hlt
          · have eq : getCol i = j := by simp at hle; omega
            exact Or.inr (eq ▸ (hg i hi').2)
        · intro hlast
          simp at hlast ⊢
          have := (hg i hi').1
          omega


open Cslib.Complexity.DenseSAT (CNF cnfSat decodeCNF)
open DominatingSetPartialGrid.Construction (paddedBits getD_paddedBits)
open DominatingSetPartialGrid.PadDense
  (padDense isPolyTime_padDense decodeCNF_clause_length_le decodeCNF_nonempty_length)

private theorem matrixSat_padded {n : ℕ} {φ : CNF} (hb : ∀ c ∈ φ, c.length ≤ n) :
    matrixSat φ.length n (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn (fun j : Fin n => a j), ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, hbit, hv⟩ := ha i hi
    let b := decide (j % 2 = 0)
    have hslot := (getD_paddedBits hb hi hj).mp (by simpa [indicator] using hbit)
    have hj' : j / 2 < n := by omega
    refine ⟨j / 2, b, hslot, ?_⟩
    rw [List.getElem?_eq_getElem (by simpa using hj'), List.getElem_ofFn]
    have he : a (j / 2) = b := by
      by_cases h : j % 2 = 0 <;> simpa [literal, h, b] using hv
    simp [he]
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    obtain ⟨j, b, hj, hv⟩ := ha φ[i] (List.getElem_mem hi)
    have hj' : j < n := by
      have hsize := hb φ[i] (List.getElem_mem hi)
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hj
      contradiction
    let k := 2 * j + if b then 0 else 1
    have hk : k < 2 * n := by cases b <;> dsimp [k] <;> omega
    have hdiv : k / 2 = j := by cases b <;> dsimp [k] <;> omega
    have hparity : decide (k % 2 = 0) = b := by cases b <;> simp [k]
    refine ⟨k, hk, ?_, ?_⟩
    · simp only [indicator, Nat.add_sub_cancel]
      exact (getD_paddedBits hb hi hk).mpr (by simpa only [hdiv, hparity] using hj)
    · by_cases he : k % 2 = 0
      · simp [he] at hparity
        simp [literal, he, hdiv, List.getD_eq_getElem?_getD, hv, hparity]
      · simp [he] at hparity
        simp [literal, he, hdiv, List.getD_eq_getElem?_getD, hv, hparity]

open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan)

private def headerStep (field phase : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if b || phase == 2 then (phase, if phase = field then [b] else [])
  else (phase + 1, [])

private def readField (field : Fin 3) : List Bool → List Bool :=
  scan (headerStep field) (fun _ => []) 0

private theorem scan_header_true (field phase : Fin 3) (n : ℕ) (tail : List Bool) :
    scan (headerStep field) (fun _ => []) phase (List.replicate n true ++ tail) =
      (if phase = field then List.replicate n true else []) ++
        scan (headerStep field) (fun _ => []) phase tail := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    by_cases h : phase = field
    · subst field
      simp [headerStep, ih]
    · simp [headerStep, h, ih]

private theorem scan_header_body (field : Fin 3) (tail : List Bool) :
    scan (headerStep field) (fun _ => []) 2 tail = if (2 : Fin 3) = field then tail else [] := by
  induction tail with
  | nil => simp [scan]
  | cons b bs ih =>
    by_cases h : (2 : Fin 3) = field
    · subst field
      simp [scan, headerStep, ih]
    · simp [scan, headerStep, ih, h]

private abbrev GridInput := List Bool × List Bool × List Bool

/-- Read the unary column and row counts and the literal incidence bits. -/
private def gridInput (x : List Bool) : GridInput :=
  (readField 0 (padDense x), readField 1 (padDense x), readField 2 (padDense x))

private theorem readField_header (field : Fin 3) (n m : ℕ) (bits : List Bool) :
    readField field (List.replicate n true ++ false ::
        (List.replicate m true ++ false :: bits)) =
      if field = 0 then List.replicate n true else
        if field = 1 then List.replicate m true else bits := by
  fin_cases field <;>
    simp [readField, scan_header_true, scan, headerStep, scan_header_body,
      show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide]

private theorem gridInput_poly : IsPolyTime gridInput := by
  have h (q : Fin 3) : IsPolyTime (fun x => readField q (padDense x)) :=
    isPolyTime_padDense.comp (polyScan _ _ _)
  exact (PolyRaw.pair (PolyRaw.of_bits (h 0))
    (PolyRaw.pair (PolyRaw.of_bits (h 1)) (PolyRaw.of_bits (h 2)))).isPolyTime

private def nCols (input : GridInput) : ℕ := input.1.length
private def nRows (input : GridInput) : ℕ := input.2.1.length

private theorem nCols_poly : PolyRaw nCols := PolyRaw.fst.comp PolyRaw.length
private theorem nRows_poly : PolyRaw nRows := (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length

private theorem encodePoint_poly : PolyRaw (fun x : Site × Coord => encodePoint x.1 x.2) := by
  have col : PolyRaw (fun x : Site × Coord => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have row : PolyRaw (fun x : Site × Coord => x.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have xcoord : PolyRaw (fun x : Site × Coord => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have ycoord : PolyRaw (fun x : Site × Coord => x.2.2) := PolyRaw.snd.comp PolyRaw.snd
  exact PolyRaw.pair
    (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 1600) col) xcoord)
      (PolyRaw.const 0))
    (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 1200) row) ycoord)
      (PolyRaw.const 0))

private theorem sites_poly : PolyRaw (fun p : GridInput => sites (nRows p) (nCols p)) := by
  have vars : PolyRaw (fun p : GridInput => List.range (nCols p)) :=
    PolyRaw.fst.comp PolyRaw.rangeLength
  have rows : PolyRaw (fun p : GridInput => List.range (nRows p)) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.rangeLength
  have cols : PolyRaw (fun p : GridInput => List.range (2 * nCols p)) := by
    refine ((PolyRaw.append PolyRaw.fst PolyRaw.fst).comp PolyRaw.rangeLength).congr ?_
    intro p
    simp [nCols, two_mul]
  have hvar : PolyRaw (fun p : GridInput × ℕ => ((2 * p.2, 0) : Site)) :=
    PolyRaw.pair (PolyRaw.natMul (PolyRaw.const 2) PolyRaw.snd) (PolyRaw.const 0)
  have hrow : PolyRaw (fun p : GridInput × ℕ =>
      (List.range (2 * nCols p.1)).map fun j => ((j, p.2 + 1) : Site)) :=
    PolyRaw.listMap (PolyRaw.fst.comp cols)
      (PolyRaw.pair PolyRaw.snd ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.succ))
  exact PolyRaw.append (PolyRaw.listMap vars hvar) (PolyRaw.listFlatMap rows hrow)

private theorem indicator_poly :
    PolyRaw (fun p : GridInput × Site => indicator (nCols p.1) p.1.2.2 p.2) := by
  have hx : PolyRaw (fun p : GridInput × Site => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hy : PolyRaw (fun p : GridInput × Site => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hw : PolyRaw (fun p : GridInput × Site => p.1.2.2) :=
    (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd
  have hn := PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.fst.comp nCols_poly :
    PolyRaw (fun p : GridInput × Site => nCols p.1))
  have hi := PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natSub hy (PolyRaw.const 1)) hn) hx
  refine (((PolyRaw.pair hw hi).comp PolyRaw.dropTakeOne).comp
    (PolyRaw.of_bits (PolyTime.headD false))).congr ?_
  intro p
  unfold indicator
  rw [List.getD_eq_getElem?_getD]
  generalize (p.2.2 - 1) * (2 * nCols p.1) + p.2.1 = j
  have he : (p.1.2.2.drop j)[0]? = p.1.2.2[j]? := by simp [List.getElem?_drop]
  rw [← he]
  cases p.1.2.2.drop j <;> rfl

private theorem localPoints_poly :
    PolyRaw (fun p : GridInput × Site => localPoints (nCols p.1) p.1.2.2 p.2) := by
  have hz : PolyRaw (fun p : GridInput × Site => decide (p.2.2 = 0)) :=
    (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.const 0)).comp PolyRaw.natEq
  have hright : PolyRaw (fun p : GridInput × Site => decide (p.2.1 + 1 < 2 * nCols p.1)) :=
    (PolyRaw.pair ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.succ)
      (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.fst.comp nCols_poly))).comp PolyRaw.natLt
  let varPs := variableAnchors.map Anchor.pos ++ variablePorts.map Port.pos
  let tilePs (b r : Bool) := tileAnchors.map Anchor.pos ++ (tilePorts b r).map Port.pos
  refine (PolyRaw.ite hz (PolyRaw.const varPs)
    (PolyRaw.ite indicator_poly
      (PolyRaw.ite hright (PolyRaw.const (tilePs true true))
        (PolyRaw.const (tilePs true false)))
      (PolyRaw.ite hright (PolyRaw.const (tilePs false true))
        (PolyRaw.const (tilePs false false))))).congr ?_
  intro p
  by_cases hz' : p.2.2 = 0 <;>
    cases hb : indicator (nCols p.1) p.1.2.2 p.2 <;>
    cases hr : decide (p.2.1 + 1 < 2 * nCols p.1) <;>
    simp [hz', hb, hr, varPs, tilePs, localPoints, portsAt, anchors, isVariable]

private theorem instanceFor_poly :
    PolyRaw (fun p : GridInput => instanceFor (nRows p) (nCols p) p.2.2) := by
  have hp : PolyRaw (fun p : GridInput × Site =>
      (localPoints (nCols p.1) p.1.2.2 p.2).map (encodePoint p.2)) :=
    PolyRaw.listMap localPoints_poly
      ((PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd).comp encodePoint_poly)
  have hb := PolyRaw.natAdd (PolyRaw.natMul nCols_poly (PolyRaw.const 7))
    (PolyRaw.natMul (PolyRaw.natMul nRows_poly (PolyRaw.natMul (PolyRaw.const 2) nCols_poly))
      (PolyRaw.const 13))
  have hpoints := PolyRaw.listFlatMap
    (f := fun p s => (localPoints (nCols p) p.2.2 s).map (encodePoint s)) sites_poly hp
  refine (PolyRaw.pair hpoints (PolyRaw.pair hb (PolyRaw.const (100, 1)))).congr ?_
  intro p
  rw [instanceFor, anchor_count]

private def emptyYes : EuclideanPCenterInstance := ([], 1, (100, 1))

private def emit (input : GridInput) : EuclideanPCenterInstance :=
  if input.2.1.isEmpty then emptyYes else instanceFor (nRows input) (nCols input) input.2.2

private theorem emit_poly : IsPolyTime emit :=
  (PolyRaw.ite ((PolyRaw.snd.comp PolyRaw.fst).comp (PolyRaw.of_bits PolyTime.isEmpty))
    (PolyRaw.const emptyYes) instanceFor_poly).isPolyTime

private def reduce (w : List Bool) : List Bool := bitEncode (emit (gridInput w))

private theorem reduce_poly : IsPolyTime reduce :=
  (gridInput_poly.comp emit_poly).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (w : List Bool) :
    Cslib.Complexity.DenseSAT.denseSatDec w = euclideanPCenterDec (reduce w) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [reduce, euclideanPCenterDec, bitDecode_bitEncode,
    Cslib.Complexity.DenseSAT.denseSatDec]
  rw [decide_eq_true_eq, decide_eq_true_eq]
  unfold Cslib.Complexity.DenseSAT.SAT
  by_cases hw : decodeCNF w = []
  · have he : gridInput w = ([], [], []) := by
      simp [gridInput, padDense, hw, readField, scan]
    rw [hw, he]
    constructor
    · intro _
      exact ⟨by simp [emit, emptyYes, WellFormed], fun _ => (0, 0), by simp [emit, emptyYes]⟩
    · intro _
      exact ⟨[], by simp [cnfSat]⟩
  · have hn := (decodeCNF_nonempty_length (w := w) (by simpa using hw)).2
    have hp : gridInput w = (List.replicate (w.length / 2) true,
        List.replicate (decodeCNF w).length true, paddedBits (w.length / 2) (decodeCNF w)) := by
      simp [gridInput, padDense, hw, readField_header]
    rw [hp]
    have hm := List.length_pos_iff.mpr hw
    have hne : (List.replicate (decodeCNF w).length true).isEmpty = false := by
      simp [Nat.ne_of_gt hm]
    simp only [emit, hne, Bool.false_eq_true, ite_false, nRows, nCols, List.length_replicate]
    rw [instanceFor_matrixSat hn, matrixSat_padded (decodeCNF_clause_length_le w)]
    exact ⟨fun h => ⟨instanceFor_wellFormed _ _ _ hn, h⟩, And.right⟩

/-- **SAT reduces to EUCLIDEAN p-CENTER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Megiddo and Supowit (1984); Crescenzi and Kann, MINIMUM
GEOMETRIC DISK COVER. -/
public theorem satDec_polyManyOneRed_euclideanPCenter :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec euclideanPCenterDec
    := by
  exact (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ⟨reduce, reduce_poly, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.EuclideanPCenter
