/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

/-!
# GRAPH THICKNESS: definitions

An assignment of edge positions to layers witnesses a thickness bound when each layer has
its own straight-line planar drawing on the full vertex set.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphThickness

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev GraphThicknessInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and `0 < K`. -/
def WellFormed (i : GraphThicknessInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2

/-- The edges `Eᵢ = f⁻¹(c)` of class `c` of an assignment `f` of the edges to `K` classes. -/
def edgeClass (i : GraphThicknessInstance) (f : Fin i.2.1.length → Fin i.2.2) (c : Fin i.2.2) :
    List (ℕ × ℕ) :=
  ((List.finRange i.2.1.length).filter fun e => f e = c).map i.2.1.get

/-- Each position of the edge list can be assigned to one of `K` possibly empty layers so that the
graph on `Fin n` of each layer's entries is planar; that graph drops loops and out-of-range
pairs, and repeated or reversed pairs give one edge. -/
def GraphThicknessFeasible (i : GraphThicknessInstance) : Prop :=
  ∃ f : Fin i.2.1.length → Fin i.2.2, ∀ c,
    (Cslib.Complexity.Karp.edgeGraph i.1 (edgeClass i f c)).IsPlanar

open Cslib.Complexity.Karp (edgeGraph)

/-- If the graph of an edge list on `Fin n` is planar, then for any `k ≥ 1` the positions of
that list can be assigned to `k` possibly empty planar layers on the same vertices. -/
theorem GraphThicknessFeasible.of_isPlanar {n k : ℕ} {E : List (ℕ × ℕ)}
    (hk : 1 ≤ k) (h : (edgeGraph n E).IsPlanar) : GraphThicknessFeasible (n, E, k) := by
  -- Put every edge in layer zero. The same drawing works for every layer, even an empty one.
  let layer : Fin E.length → Fin k := fun _ => ⟨0, hk⟩
  refine ⟨layer, fun c => ?_⟩
  have hsub : edgeClass (n, E, k) layer c ⊆ E := by
    intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact E.get_mem j
  have hle : edgeGraph n (edgeClass (n, E, k) layer c) ≤ edgeGraph n E := by
    intro u v huv
    exact ⟨huv.1, huv.2.imp (fun he => hsub he) (fun he => hsub he)⟩
  rcases h with h | ⟨f, hf, hne, hcross⟩
  · exact Or.inl h
  · exact Or.inr ⟨f, hf, fun _ _ huv => hne (hle huv),
      fun _ _ _ _ huv hxy => hcross (hle huv) (hle hxy)⟩

end MetaMathlibExt.Complexity.NPComplete.GraphThickness
