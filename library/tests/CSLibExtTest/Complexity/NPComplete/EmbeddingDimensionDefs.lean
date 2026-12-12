/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EmbeddingDimensionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open NesetrilRodlDimension (NesetrilRodlDimensionInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : NesetrilRodlDimensionInstance) :
    embeddingDimensionDec (bitEncode i) = true ↔ WellFormed i ∧ EmbeddingDimensionFeasible i := by
  simp [embeddingDimensionDec, bitDecode_bitEncode]

/-- Adjacency in the host: distinct tuples whose components differ by at most `1`. -/
private theorem host_adj (K : ℕ) (f g : Fin K → Fin 3) :
    (Host K).Adj f g ↔ f ≠ g ∧ ((∀ k, (f k : ℕ) ≤ g k + 1 ∧ (g k : ℕ) ≤ f k + 1) ∨
      ∀ k, (g k : ℕ) ≤ f k + 1 ∧ (f k : ℕ) ≤ g k + 1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : NesetrilRodlDimensionInstance) (u v : Fin i.1.length) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Adjacency in a host is decidable. -/
private instance (K : ℕ) : DecidableRel (Host K).Adj := fun f g =>
  decidable_of_iff _ (host_adj K f g).symm

/-- In `{0, 1, 2}`, the values `0` and `1` are adjacent. -/
example : (Host 1).Adj (fun _ => 0) (fun _ => 1) := by decide

/-- In `{0, 1, 2}`, the values `0` and `2` differ by two and are not adjacent. -/
example : ¬ (Host 1).Adj (fun _ => 0) (fun _ => 2) := by decide

/-- In `{0, 1, 2}²`, the diagonal neighbours `(0, 0)` and `(1, 1)` are adjacent. -/
example : (Host 2).Adj (fun _ => 0) (fun _ => 1) := by decide

/-- A tuple is never adjacent to itself, so the `u = v` case reads as non-adjacent. -/
example (f : Fin 2 → Fin 3) : ¬ (Host 2).Adj f f := (Host 2).loopless.irrefl f

/-- The single edge `0 1` on two vertices, the vertex count `2` in unary, with bound `K`. -/
private abbrev edge (b : Bool) (K : ℕ) : NesetrilRodlDimensionInstance := ([true, b], [(0, 1)], K)

/-- The edge embeds into `{0, 1, 2}` as `0 ↦ 0`, `1 ↦ 1`. -/
private theorem edge_feasible (b : Bool) : EmbeddingDimensionFeasible (edge b 1) := by
  let : DecidableRel (Graph (edge b 1)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (edge b 1) u v).symm
  have hrel : ∀ u v : Fin 2, (Host 1).Adj (fun _ => (⟨u, by omega⟩ : Fin 3))
      (fun _ => (⟨v, by omega⟩ : Fin 3)) ↔ (Graph (edge b 1)).Adj u v := by
    cases b <;> decide
  exact ⟨⟨⟨fun (u : Fin 2) _ => ⟨u, by omega⟩, fun u v h => Fin.ext (by
    simpa using congrFun h 0)⟩, hrel _ _⟩⟩

/-- The edge in dimension `1` is accepted. -/
example : embeddingDimensionDec (bitEncode (edge true 1)) = true := by
  have hw : WellFormed (edge true 1) := by unfold WellFormed; decide
  simp [embeddingDimensionDec, bitDecode_bitEncode, hw, edge_feasible]

/-- The triangle with bound `1`. -/
private abbrev triangle : NesetrilRodlDimensionInstance := ([true, true, true], [(0, 1), (1, 2),
    (0, 2)], 1)

/-- `{0, 1, 2}` is a path, which has no triangle, so the triangle has no induced copy in it: the
decision problem rejects dimension `1`. -/
example : WellFormed triangle ∧ embeddingDimensionDec (bitEncode triangle) = false := by
  let : DecidableRel (Graph triangle).Adj := fun u v =>
    decidable_of_iff _ (graph_adj triangle u v).symm
  have hf : ¬ EmbeddingDimensionFeasible triangle := by
    rintro ⟨f⟩
    have key : ∀ g : Fin 3 → Fin 1 → Fin 3, Function.Injective g →
        ¬ ∀ u v, (Host 1).Adj (g u) (g v) ↔ (Graph triangle).Adj u v := by decide
    exact key f f.injective fun u v => f.map_rel_iff
  exact ⟨by unfold WellFormed; decide, by simp [embeddingDimensionDec, bitDecode_bitEncode, hf]⟩

/-- A `false` digit in the unary vertex count is malformed, though the graph on two vertices still
embeds: the decision problem rejects it. -/
example : EmbeddingDimensionFeasible (edge false 1) ∧
    embeddingDimensionDec (bitEncode (edge false 1)) = false := by
  have hw : ¬ WellFormed (edge false 1) := by unfold WellFormed; decide
  exact ⟨edge_feasible false, by simp [embeddingDimensionDec, bitDecode_bitEncode, hw]⟩

/-- A single vertex embeds into `{0, 1, 2}⁰`, which has one point, but `K` must be positive. -/
example : EmbeddingDimensionFeasible (([true], [], 0) : NesetrilRodlDimensionInstance) ∧
    ¬ WellFormed (([true], [], 0) : NesetrilRodlDimensionInstance) := by
  let : DecidableRel (Graph (([true], [], 0) : NesetrilRodlDimensionInstance)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj _ u v).symm
  refine ⟨⟨⟨⟨fun _ k => k.elim0, fun (u v : Fin 1) _ => Subsingleton.elim u v⟩, fun {u v} => ?_⟩⟩,
    by unfold WellFormed; decide⟩
  revert u v
  decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : embeddingDimensionDec [true] = false := by
  have h : bitDecode (α := NesetrilRodlDimensionInstance) [true] = none := rfl
  simp [embeddingDimensionDec, h]

end MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension
