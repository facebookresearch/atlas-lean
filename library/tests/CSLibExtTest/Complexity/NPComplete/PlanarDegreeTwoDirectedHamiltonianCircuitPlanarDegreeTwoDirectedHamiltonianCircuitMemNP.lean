/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuitPlanarDegreeTwoDirectedHamiltonianCircuitMemNP
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for planar DIRECTED HAMILTONIAN CIRCUIT with degree bound two in NP

Membership in NP yields one polynomial-time verifier. It accepts some short certificate for an
orientation of the complete graph on four vertices, whose two chords interleave on the circuit.
It rejects every short certificate when the circuit, a degree bound or planarity fails.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PlanarDegreeTwoDirectedHamiltonianCircuitPlanarDegreeTwoDirectedHamiltonianCircuitMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit
open SimpleGraph (Segment)

private abbrev Instance := PlanarDegreeTwoDirectedHamiltonianCircuitInstance

/-- One verifier separates the encoded yes-instances from all other encoded instances. -/
private theorem exists_verifier : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧ ∀ i : Instance,
      (WellFormed i ∧ PlanarDegreeTwoDirectedHamiltonianCircuitFeasible i) ↔
        ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) = true := by
  obtain ⟨p, R, hR, h⟩ := planarDegreeTwoDirectedHamiltonianCircuit_mem_NP
  refine ⟨p, R, hR, fun i => ?_⟩
  rw [← h (bitEncode i)]
  simp [planarDegreeTwoDirectedHamiltonianCircuitDec, bitDecode_bitEncode]

/-! ### A yes-instance that needs both pages -/

/-- The circuit `0 → 1 → 2 → 3 → 0` with the interleaving chords `0 → 2` and `1 → 3`. -/
private abbrev k4 : Instance := (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)])

private noncomputable def point : Fin 4 → ℝ × ℝ := ![(0, 0), (3, 0), (0, 3), (1, 1)]

private theorem segment_comm {a b P : ℝ × ℝ} (h : P ∈ Segment a b) : P ∈ Segment b a := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by linear_combination hx, by linear_combination hy⟩

private theorem meet_end {a b c P : ℝ × ℝ}
    (hd : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) (hb : P ∈ Segment a b)
    (hc : P ∈ Segment a c) : P = a := by
  obtain ⟨s, -, -, hx, hy⟩ := hb
  obtain ⟨t, -, -, hx', hy'⟩ := hc
  have h : s * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
    linear_combination (c.2 - a.2) * (hx' - hx) - (c.1 - a.1) * (hy' - hy)
  have hs := (mul_eq_zero.mp h).resolve_right hd
  exact Prod.ext (by rw [hx, hs]; ring) (by rw [hy, hs]; ring)

private theorem not_collinear : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    ((point b).1 - (point a).1) * ((point c).2 - (point a).2) -
      ((point b).2 - (point a).2) * ((point c).1 - (point a).1) ≠ 0 := by
  intro a b c h₁ h₂ h₃
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl h₁
    | (fin_cases c <;> first
        | exact absurd rfl h₂
        | exact absurd rfl h₃
        | norm_num [point])

private theorem opposite : ∀ v w x y : Fin 4, v ≠ w → x ≠ y → v ≠ x → v ≠ y → w ≠ x → w ≠ y →
    ∀ P ∈ Segment (point v) (point w), P ∉ Segment (point x) (point y) := by
  rintro v w x y h₁ h₂ h₃ h₄ h₅ h₆ P ⟨s, hs₀, hs₁, hx, hy⟩ ⟨t, ht₀, ht₁, hx', hy'⟩
  fin_cases v <;> fin_cases w <;> first
    | exact absurd rfl h₁
    | (fin_cases x <;> first
        | exact absurd rfl h₃
        | exact absurd rfl h₅
        | (fin_cases y <;> first
            | exact absurd rfl h₂
            | exact absurd rfl h₄
            | exact absurd rfl h₆
            | (norm_num [point] at hx hy hx' hy'
               linarith)))

private theorem point_injective : Function.Injective point := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (norm_num [point] at h)

/-- Every graph on four vertices is planar: put one vertex inside the triangle of the others. -/
private theorem planar_four (G : SimpleGraph (Fin 4)) : G.IsPlanar := by
  refine .inr ⟨point, point_injective, fun v w h => point_injective.ne h.ne, ?_⟩
  rintro v w x y h h' hne P ⟨hP, hQ⟩
  by_cases h₁ : v = x
  · subst h₁
    have hwy : w ≠ y := fun e => hne (by rw [e])
    rw [meet_end (not_collinear _ _ _ h.ne h'.ne hwy) hP hQ]
    simp
  by_cases h₂ : v = y
  · subst h₂
    have hwx : w ≠ x := fun e => hne (by rw [e, Set.pair_comm])
    rw [meet_end (not_collinear _ _ _ h.ne h'.ne.symm hwx) hP (segment_comm hQ)]
    simp
  by_cases h₃ : w = x
  · subst h₃
    rw [meet_end (not_collinear _ _ _ h.ne.symm h'.ne h₂) (segment_comm hP) hQ]
    simp
  by_cases h₄ : w = y
  · subst h₄
    rw [meet_end (not_collinear _ _ _ h.ne.symm h'.ne.symm h₁) (segment_comm hP)
      (segment_comm hQ)]
    simp
  exact absurd hQ (opposite v w x y h.ne h'.ne h₁ h₂ h₃ h₄ P hP)

/-- All degrees reach the bound or stay one below it, and the circuit is `0, 1, 2, 3`. -/
private theorem k4_yes : WellFormed k4 ∧ PlanarDegreeTwoDirectedHamiltonianCircuitFeasible k4 :=
  ⟨⟨by unfold HamiltonianCycleDirected.WellFormed; decide, planar_four _, by decide⟩,
    [0, 1, 2, 3], by decide, rfl, by decide, by decide⟩

example : planarDegreeTwoDirectedHamiltonianCircuitDec (bitEncode k4) = true := by
  simp [planarDegreeTwoDirectedHamiltonianCircuitDec, bitDecode_bitEncode, k4_yes]

/-! ### No-instances, one for each condition -/

/-- Without the arc `3 → 0` the instance is still well-formed, but no arc leaves `3`. -/
private abbrev open4 : Instance := (4, [(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)])

private theorem open4_no :
    WellFormed open4 ∧ ¬PlanarDegreeTwoDirectedHamiltonianCircuitFeasible open4 := by
  refine ⟨⟨by unfold HamiltonianCycleDirected.WellFormed; decide, planar_four _, by decide⟩, ?_⟩
  rintro ⟨C, -, hl, hm, hC⟩
  obtain ⟨j, hj, h⟩ := List.getElem_of_mem (hm 3 (by decide))
  have hj' : j < 4 := hj.trans_eq hl
  have := hC j hj'
  rw [List.getD_eq_getElem _ _ hj, h] at this
  simp [HamiltonianCycleDirected.DAdj] at this

/-- The vertex `0` has three outgoing arcs, although the instance has a circuit and is planar. -/
private abbrev out3 : Instance := (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0, 3)])

private theorem out3_no :
    PlanarDegreeTwoDirectedHamiltonianCircuitFeasible out3 ∧ ¬WellFormed out3 :=
  ⟨⟨[0, 1, 2, 3], by decide, rfl, by decide, by decide⟩,
    fun h => absurd (h.2.2 0 (by decide)).2 (by decide)⟩

/-- The vertex `3` has three incoming arcs, although the instance has a circuit and is planar. -/
private abbrev in3 : Instance := (4, [(0, 1), (1, 2), (2, 3), (3, 0), (1, 3), (0, 3)])

private theorem in3_no :
    PlanarDegreeTwoDirectedHamiltonianCircuitFeasible in3 ∧ ¬WellFormed in3 :=
  ⟨⟨[0, 1, 2, 3], by decide, rfl, by decide, by decide⟩,
    fun h => absurd (h.2.2 3 (by decide)).1 (by decide)⟩

/-- The complete graph on five vertices, oriented with all in- and out-degrees equal to two. -/
private abbrev k5 : Instance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (2, 4), (4, 1), (1, 3), (3, 0)])

/-- Only planarity fails: a planar graph on five vertices has at most nine edges. -/
private theorem k5_no :
    PlanarDegreeTwoDirectedHamiltonianCircuitFeasible k5 ∧ HamiltonianCycleDirected.WellFormed k5 ∧
      (∀ v < 5, (k5.2.filter fun a => a.2 = v).length ≤ 2 ∧
        (k5.2.filter fun a => a.1 = v).length ≤ 2) ∧ ¬WellFormed k5 := by
  refine ⟨⟨[0, 1, 2, 3, 4], by decide, rfl, by decide, by decide⟩,
    by unfold HamiltonianCycleDirected.WellFormed; decide, by decide, fun h => ?_⟩
  have e : UnderlyingGraph k5 = ⊤ := by
    ext v w
    simp only [UnderlyingGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.top_adj]
    revert v w
    decide
  have hp := h.2.1
  rw [e] at hp
  have hs := (hp.degree_sum_bounds _ (by decide)).1
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hs
  norm_num [Nat.choose] at hs

/-- The verifier accepts a short certificate for `k4` and none for the four no-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode k4).length ∧ R (bitEncode k4, w) = true) ∧
      ∀ i ∈ [open4, out3, in3, k5], ∀ w : List Bool,
        w.length ≤ p.eval (bitEncode i).length → R (bitEncode i, w) = false := by
  obtain ⟨p, R, hR, h⟩ := exists_verifier
  refine ⟨p, R, hR, (h k4).mp k4_yes, fun i hi w hw => ?_⟩
  have hno : ¬(WellFormed i ∧ PlanarDegreeTwoDirectedHamiltonianCircuitFeasible i) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact fun h => open4_no.2 h.2
    · exact fun h => out3_no.2 h.1
    · exact fun h => in3_no.2 h.1
    · exact fun h => k5_no.2.2.2 h.1
  exact Bool.eq_false_iff.mpr fun hv => hno ((h i).mpr ⟨w, hw, hv⟩)

/-- A bitstring that decodes to no instance is rejected. -/
example : planarDegreeTwoDirectedHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := Instance) [true] = none := rfl
  simp [planarDegreeTwoDirectedHamiltonianCircuitDec, h]

end PlanarDegreeTwoDirectedHamiltonianCircuitPlanarDegreeTwoDirectedHamiltonianCircuitMemNP
end CSLibExtTest.Complexity.NPComplete
