/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.SpeciesGraphBalance
import Mathlib.Tactic.FinCases

/-!
# Tests for consistent spin assignments of connected species graphs

* On the connected graph with the single edge $v_0 \to v_1$ labeled $+1$, the consistent spin
  assignments are exactly the constant spins $+1$ and $-1$.
* The triangle with edges $v_0 \to v_1$ labeled $+1$, $v_1 \to v_2$ labeled $-1$ and
  $v_2 \to v_0$ labeled $-1$ is connected and has the consistent spins $(+1, +1, -1)$, so its
  consistent spin assignments are exactly these spins and their flip $(-1, -1, +1)$.
-/

namespace DomainsTest.Biology.SystemsBiology.SpeciesGraphBalance

open MetaMathlibExt Domains.Biology.SystemsBiology.SpeciesGraphBalance

/-- The single edge from $v_0$ to $v_1$ labeled $+1$. -/
def edge : LabeledDigraph (Fin 2) Unit ℤˣ where
  src _ := 0
  tgt _ := 1
  label _ := 1

/-- On the single edge, the consistent spin assignments are the two constant ones. -/
theorem edge_consistent_iff (τ : Fin 2 → ℤˣ) :
    (∀ e, edge.label e = τ (edge.src e) * τ (edge.tgt e)) ↔
      (τ = fun _ => 1) ∨ τ = -fun _ => 1 := by
  refine (consistent_iff_eq_or_eq_neg edge (fun u v => ?_) (fun _ => 1)
    (fun _ => (mul_one (1 : ℤˣ)).symm)).2 τ
  fin_cases u <;> fin_cases v
  · exact ⟨.nil 0⟩
  · exact ⟨.forward () rfl (.nil 1)⟩
  · exact ⟨.backward () rfl (.nil 0)⟩
  · exact ⟨.nil 1⟩

/-- The triangle: the edge `e` goes from `e` to `e + 1`, labeled `+1` for `e = 0` and `-1`
otherwise. -/
def triangle : LabeledDigraph (Fin 3) (Fin 3) ℤˣ where
  src e := e
  tgt e := e + 1
  label e := if e = 0 then 1 else -1

/-- The spins $(+1, +1, -1)$. -/
def triangleSpin (v : Fin 3) : ℤˣ := if v = 2 then -1 else 1

/-- The consistent spin assignments of the triangle are its spins $(+1, +1, -1)$ and their flip. -/
theorem triangle_consistent_iff (τ : Fin 3 → ℤˣ) :
    (∀ e, triangle.label e = τ (triangle.src e) * τ (triangle.tgt e)) ↔
      τ = triangleSpin ∨ τ = -triangleSpin := by
  refine (consistent_iff_eq_or_eq_neg triangle (fun u v => ?_) triangleSpin
    (by unfold triangle triangleSpin; decide)).2 τ
  fin_cases u <;> fin_cases v
  · exact ⟨.nil 0⟩
  · exact ⟨.forward 0 rfl (.nil 1)⟩
  · exact ⟨.backward 2 rfl (.nil 2)⟩
  · exact ⟨.backward 0 rfl (.nil 0)⟩
  · exact ⟨.nil 1⟩
  · exact ⟨.forward 1 rfl (.nil 2)⟩
  · exact ⟨.forward 2 rfl (.nil 0)⟩
  · exact ⟨.backward 1 rfl (.nil 1)⟩
  · exact ⟨.nil 2⟩

end DomainsTest.Biology.SystemsBiology.SpeciesGraphBalance
