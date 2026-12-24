/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.ShortestPath.Distance
import Mathlib.Tactic.NormNum

/-! # Tests of the three shortest-path distance cases -/

namespace Cslib.Algorithms.Lean.CostDigraphTests

variable {V : Type*} [Finite V] (G : CostDigraph V) {u v : V}

-- The path chosen by the definition need not be the given minimizing path.
example (p : G.Path u v) (hp : G.IsShortestPath p) :
    G.shortestPathDistance u v = (G.pathCost p : EReal) := by
  have hr : @Quiver.Reachable V G.quiver u v := ⟨p⟩
  have hm : ∃ q : G.Path u v, G.IsShortestPath q := ⟨p, hp⟩
  simp only [CostDigraph.shortestPathDistance, hr, hm, ↓reduceIte, ↓reduceDIte]
  exact congrArg (fun x : ℝ => (x : EReal))
    (le_antisymm (isMinOn_univ_iff.mp hm.choose_spec p) (isMinOn_univ_iff.mp hp hm.choose))

example (u : V) : G.pathCost (@Quiver.Path.nil V G.quiver u) = 0 := by
  let _ : Quiver V := G.quiver
  rw [CostDigraph.pathCost, Quiver.Path.addWeight_nil]

-- A negative edge is not by itself a reason to return negative infinity.
private noncomputable def oneWay : CostDigraph Bool where
  Adj x y := x = false ∧ y = true
  loopless := by simp
  cost _ := -1

example : oneWay.shortestPathDistance true false = ⊤ := by
  have h : ¬ @Quiver.Reachable Bool oneWay.quiver true false := by
    rintro ⟨p⟩
    cases p with
    | cons _ e => exact Bool.false_ne_true e.down.2
  simp [CostDigraph.shortestPathDistance, h]

example : oneWay.shortestPathDistance false true = ((-1 : ℝ) : EReal) := by
  let _ : Quiver Bool := oneWay.quiver
  have he : false ⟶ true := ⟨rfl, rfl⟩
  have hc (p : oneWay.Path false true) : oneWay.pathCost p = -1 := by
    cases p with
    | @cons b _ q e =>
      obtain rfl : b = false := e.down.1
      cases q with
      | nil =>
        rw [CostDigraph.pathCost, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add]
        rfl
      | cons _ f => exact (Bool.false_ne_true f.down.2).elim
  have hr : Quiver.Reachable false true := ⟨he.toPath⟩
  have hm : ∃ p : oneWay.Path false true, oneWay.IsShortestPath p :=
    ⟨he.toPath, isMinOn_univ_iff.mpr (fun q => by rw [hc, hc])⟩
  simp [CostDigraph.shortestPathDistance, hr, hm, hc]

-- A round trip can be appended to every candidate, including the empty path.
private noncomputable def twoWay : CostDigraph Bool where
  Adj x y := x ≠ y
  loopless := fun _ h => h rfl
  cost _ := -1

example : twoWay.shortestPathDistance false false = ⊥ := by
  let _ : Quiver Bool := twoWay.quiver
  have he : false ⟶ true := ⟨Bool.false_ne_true⟩
  have hf : true ⟶ false := ⟨Ne.symm Bool.false_ne_true⟩
  have hm : ¬ ∃ p : twoWay.Path false false, twoWay.IsShortestPath p := by
    rintro ⟨p, hp⟩
    have h := isMinOn_univ_iff.mp hp ((p.cons he).cons hf)
    rw [CostDigraph.pathCost, CostDigraph.pathCost, Quiver.Path.addWeight_cons,
      Quiver.Path.addWeight_cons, add_assoc, le_add_iff_nonneg_right] at h
    change (0 : ℝ) ≤ -1 + -1 at h
    norm_num at h
  simp [CostDigraph.shortestPathDistance, hm]

end Cslib.Algorithms.Lean.CostDigraphTests
