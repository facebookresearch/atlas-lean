/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarIndependentSetCubicPlanarMemNP
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests: INDEPENDENT SET on cubic planar graphs belongs to NP

The triangular prism is cubic and planar, and its largest independent sets have two vertices. The
polynomial-time verifier given by `independentSetCubicPlanar_mem_NP` accepts a short certificate for
the prism with bound `2`. It accepts none for the prism with bound `3`, none for the prism without
one edge, which still has an independent set of two vertices but is not cubic, and none for a bit
string that encodes no instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.IndependentSetCubicPlanarIndependentSetCubicPlanarMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar

/-- The edges of the triangular prism: the triangles `0 1 2` and `3 4 5`, and three edges between
them. -/
private abbrev edges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]

/-- The triangular prism with bound `K`. -/
private abbrev prism (K : ℕ) : IndependentSetCubicPlanarInstance := (6, edges, K)

/-- A drawing of the prism: the second triangle lies inside the first. -/
private def pos : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (12, 0)
  | 2 => (0, 12)
  | 3 => (2, 2)
  | 4 => (6, 2)
  | _ => (2, 6)

private theorem listed_meet {e f : ℕ × ℕ} (he : e ∈ edges) (hf : f ∈ edges) (hne : e ≠ f) :
    SimpleGraph.Segment (pos e.1) (pos e.2) ∩ SimpleGraph.Segment (pos f.1) (pos f.2) ⊆
      ({pos e.1, pos e.2} : Set (ℝ × ℝ)) ∩ {pos f.1, pos f.2} := by
  rintro p ⟨⟨s, hs₀, hs₁, hsx, hsy⟩, t, ht₀, ht₁, htx, hty⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases he <;> fin_cases hf <;>
    first
      | exact absurd rfl hne
      | (simp only [pos] at hsx hsy htx hty ⊢
         first
           | (exfalso; linarith)
           | (constructor <;>
               first
                 | exact Or.inl (Prod.ext (by linarith) (by linarith))
                 | exact Or.inr (Prod.ext (by linarith) (by linarith))))

private theorem segment_comm (a b : ℝ × ℝ) :
    SimpleGraph.Segment a b = SimpleGraph.Segment b a := by
  have h (a b : ℝ × ℝ) : SimpleGraph.Segment a b ⊆ SimpleGraph.Segment b a := by
    rintro p ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩
  exact (h a b).antisymm (h b a)

private theorem prism_planar (K : ℕ) : (Graph (prism K)).IsPlanar := by
  have hinj : Function.Injective fun v : Fin 6 => pos v := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [pos, Prod.ext_iff]
  refine Or.inr ⟨fun v => pos v, hinj, fun v w h => hinj.ne h.ne, ?_⟩
  intro v w x y hvw hxy hne
  have key {a b c d : Fin 6} (h₁ : ((a : ℕ), (b : ℕ)) ∈ edges) (h₂ : ((c : ℕ), (d : ℕ)) ∈ edges)
      (h : ({a, b} : Set (Fin 6)) ≠ {c, d}) := listed_meet h₁ h₂ fun e => h (by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [Fin.ext e₁, Fin.ext e₂])
  rcases hvw.2 with h₁ | h₁ <;> rcases hxy.2 with h₂ | h₂
  · exact key h₁ h₂ hne
  · rw [segment_comm (pos x), Set.pair_comm (pos x)]
    exact key h₁ h₂ (by rwa [Set.pair_comm y])
  · rw [segment_comm (pos v), Set.pair_comm (pos v)]
    exact key h₁ h₂ (by rwa [Set.pair_comm w])
  · rw [segment_comm (pos v), Set.pair_comm (pos v), segment_comm (pos x), Set.pair_comm (pos x)]
    exact key h₁ h₂ (by rwa [Set.pair_comm w, Set.pair_comm y])

open scoped Classical in
private theorem prism_wellFormed {K : ℕ} (hK : 0 < K ∧ K ≤ 6) : WellFormed (prism K) := by
  refine ⟨(by decide : edges.Nodup ∧ ∀ e ∈ edges, e.1 < 6 ∧ e.2 < 6 ∧ e.1 ≠ e.2 ∧
    (e.2, e.1) ∉ edges), fun v => ?_, prism_planar K, hK⟩
  have h : (Graph (prism K)).neighborFinset v = Finset.univ.filter fun w : Fin 6 =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ edges ∨ ((w : ℕ), (v : ℕ)) ∈ edges) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_iff_right (Finset.mem_univ w)]
    exact Iff.rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  convert (by decide : ∀ v : Fin 6, (Finset.univ.filter fun w : Fin 6 =>
    v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ edges ∨ ((w : ℕ), (v : ℕ)) ∈ edges)).card = 3) v

/-- The vertices `0` and `4` are not adjacent. -/
private theorem prism_accepted : independentSetCubicPlanarDec (bitEncode (prism 2)) = true := by
  have hf : IndependentSetCubicPlanarFeasible (prism 2) :=
    ⟨{0, 4}, by decide, by
      rw [SimpleGraph.isIndepSet_iff]
      simp [Set.pairwise_insert, Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  simpa [independentSetCubicPlanarDec, bitDecode_bitEncode] using
    And.intro (prism_wellFormed (by decide)) hf

/-- The encoding of an instance that is malformed or infeasible is rejected. -/
private theorem dec_eq_false {i : IndependentSetCubicPlanarInstance}
    (h : ¬(WellFormed i ∧ IndependentSetCubicPlanarFeasible i)) :
    independentSetCubicPlanarDec (bitEncode i) = false := by
  simpa [independentSetCubicPlanarDec, bitDecode_bitEncode] using h

/-- Among three vertices, two lie in the same triangle. -/
private theorem prism_rejected : independentSetCubicPlanarDec (bitEncode (prism 3)) = false := by
  have hf : ¬IndependentSetCubicPlanarFeasible (prism 3) := by
    rintro ⟨s, hs, hind⟩
    obtain ⟨u, hu, v, hv, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (t := Finset.range 2) (f := fun v : Fin 6 => (v : ℕ) / 3)
      (by simpa using Nat.lt_of_succ_le hs) (fun v _ => by simp; omega)
    exact hind hu hv hne ⟨hne, (by decide : ∀ u v : Fin 6, u ≠ v → (u : ℕ) / 3 = (v : ℕ) / 3 →
      ((u : ℕ), (v : ℕ)) ∈ edges ∨ ((v : ℕ), (u : ℕ)) ∈ edges) u v hne he⟩
  exact dec_eq_false fun h => hf h.2

/-- Without the edge `0 1`, the vertex `0` has only the neighbors `2` and `3`. -/
private theorem subgraph_rejected :
    IndependentSetCubicPlanarFeasible (6, edges.tail, 2) ∧
      independentSetCubicPlanarDec (bitEncode (6, edges.tail, 2)) = false := by
  classical
  refine ⟨⟨{0, 4}, by decide, ?_⟩, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff]
    simp [Set.pairwise_insert, Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬WellFormed (6, edges.tail, 2) := by
    intro h
    have h₀ : ((Graph (6, edges.tail, 2)).neighborFinset 0).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact h.2.1 0
    have hs : (Graph (6, edges.tail, 2)).neighborFinset 0 ⊆ {2, 3} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      fin_cases w <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
    have := Finset.card_le_card hs
    rw [h₀] at this
    exact absurd this (by decide)
  exact dec_eq_false fun h => hw h.1

/-- A single `true` encodes no instance. -/
private theorem garbage_rejected : independentSetCubicPlanarDec [true] = false := by
  have h : bitDecode (α := IndependentSetCubicPlanarInstance) [true] = none := rfl
  simp [independentSetCubicPlanarDec, h]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (prism 2)).length ∧
        R (bitEncode (prism 2), w) = true) ∧
      ∀ x ∈ [bitEncode (prism 3), bitEncode (6, edges.tail, 2), [true]],
        ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := independentSetCubicPlanar_mem_NP
  refine ⟨p, R, hR, (h _).mp prism_accepted, fun x hx w hw => ?_⟩
  have hx' : independentSetCubicPlanarDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [prism_rejected, subgraph_rejected.2, garbage_rejected]
  by_contra hr
  have := (h x).mpr ⟨w, hw, by simpa using hr⟩
  simp [hx'] at this

end CSLibExtTest.Complexity.NPComplete.IndependentSetCubicPlanarIndependentSetCubicPlanarMemNP
