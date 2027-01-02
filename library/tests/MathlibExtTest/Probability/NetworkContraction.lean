/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.NetworkContraction

/-! # Tests for contraction of finite networks -/

namespace EndpointMapMultigraph.FiniteNetworkTest

/-- The triangle with edge $i$ joining $i$ to $i+1$ modulo three, of conductance $i+1$. -/
private noncomputable abbrev triangle : FiniteNetwork where
  Vertex := Fin 3
  Edge := Fin 3
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := id
  end₂ := fun i => i + 1
  edgeConductance := fun i => (i.val.succ : ℝ)
  edgeConductance_pos := fun i => Nat.cast_pos.mpr i.val.succ_pos

example (G : FiniteNetwork) (F : Finset G.Edge) :
    (G.contract F).edgeConductance = G.edgeConductance := rfl

example (G : FiniteNetwork) :
    ∃ f : G.Vertex ≃ (G.contract ∅).Vertex, ∀ e : G.Edge,
      (G.contract ∅).end₁ e = f (G.end₁ e) ∧ (G.contract ∅).end₂ e = f (G.end₂ e) :=
  ⟨Equiv.ofBijective _ G.bijective_vertexClass_empty, fun _ => ⟨rfl, rfl⟩⟩

-- Contracting edge 0 leaves edges 1 and 2 parallel between distinct vertices.
example :
    let H := triangle.contract {0}
    H.end₁ (1 : Fin 3) = H.end₂ (2 : Fin 3) ∧ H.end₂ (1 : Fin 3) = H.end₁ (2 : Fin 3) ∧
      H.end₁ (1 : Fin 3) ≠ H.end₂ (1 : Fin 3) := by
  refine ⟨(triangle.contract_loop (F := {0}) (e := 0) (by decide)).symm, rfl, ?_⟩
  change triangle.vertexClass {0} 1 ≠ triangle.vertexClass {0} 2
  rw [Ne, triangle.vertexClass_eq_iff]
  intro h
  cases h with
  | tail _ hadj => simp [AdjacentUsing, triangle] at hadj

-- Contracting a two-edge path turns the third edge into a loop too.
example :
    let H := triangle.contract {0, 1}
    H.end₁ (2 : Fin 3) = H.end₂ (2 : Fin 3) := by
  have h (e : Fin 3) (he : e ∈ ({0, 1} : Finset (Fin 3))) :=
    triangle.contract_loop (F := {0, 1}) (e := e) he
  exact ((h 0 (by decide)).trans (h 1 (by decide))).symm

end EndpointMapMultigraph.FiniteNetworkTest
