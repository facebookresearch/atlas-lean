/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Tactic.FinCases

/-!
# Hexagons under locally injective graph homomorphisms

In a graph with no triangles or hexagons, a six-step closed walk cannot be the locally injective
image of a simple hexagon.
-/

@[expose] public section
namespace MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching

open SimpleGraph

private theorem triangle_of_three {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : (cycleGraph 3).IsContained G := by
  let l := [a,b,c]
  have hd : l.Nodup := by simpa [l] using And.intro ⟨hab.ne, hca.ne.symm⟩ hbc.ne
  refine ⟨⟨⟨l.get, ?_⟩, hd.injective_get⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | assumption | exact hab.symm | exact hbc.symm | exact hca.symm |
      exact False.elim (of_decide_eq_false rfl hij)

-- A homomorphism injective on each neighborhood preserves the obstruction from C3 and C6.
/-- **Hexagon exclusion under locally injective projection.** If a graph homomorphism is injective
on each neighborhood and its target has neither a triangle nor a hexagon, its source has no
hexagon. -/
theorem free_lift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (p : H →g G)
    (loc : ∀ ⦃w x y⦄, H.Adj w x → H.Adj w y → p x = p y → x = y)
    (h₃ : (cycleGraph 3).Free G) (h₆ : (cycleGraph 6).Free G) : (cycleGraph 6).Free H := by
  rintro ⟨f⟩
  let g := p.comp f.toHom
  apply h₆
  refine ⟨⟨g, ?_⟩⟩
  intro i j he
  by_contra hne
  have routes : ∀ i j : Fin 6, i ≠ j → (cycleGraph 6).Adj i j ∨
      (∃ k, (cycleGraph 6).Adj k i ∧ (cycleGraph 6).Adj k j) ∨
      ∃ k l, (cycleGraph 6).Adj i k ∧ (cycleGraph 6).Adj k l ∧ (cycleGraph 6).Adj l j := by decide
  rcases routes i j hne with ha | ⟨k, hki, hkj⟩ | ⟨k, l, hik, hkl, hlj⟩
  · exact (g.map_rel' ha).ne he
  · exact hne (f.injective (loc (f.toHom.map_rel' hki) (f.toHom.map_rel' hkj) he))
  · have close : G.Adj (g l) (g i) := by rw [he]; exact g.map_rel' hlj
    exact h₃ (triangle_of_three (g.map_rel' hik) (g.map_rel' hkl) close)

end MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching
