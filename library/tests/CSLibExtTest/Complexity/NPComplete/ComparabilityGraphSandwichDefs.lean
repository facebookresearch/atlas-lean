/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ComparabilityGraphSandwichDefs
import CSLibExt.Computability.Complexity.Karp.Color

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich

/-- The empty graph on `Fin 0` is a comparability graph. -/
example : IsComparabilityGraph (⊥ : SimpleGraph (Fin 0)) :=
  ⟨fun _ _ => False, { irrefl := fun u => u.elim0, trans := fun u => u.elim0 },
    fun u => u.elim0⟩

/-- The singleton graph on `Fin 1` is a comparability graph. -/
example : IsComparabilityGraph (⊥ : SimpleGraph (Fin 1)) :=
  ⟨fun _ _ => False, { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }, by simp⟩

/-- The complete graph `K₃` is a comparability graph (oriented by `<`). -/
example : IsComparabilityGraph (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨(· < ·), inferInstance, fun u v => ?_⟩
  simp only [SimpleGraph.top_adj]
  exact ne_iff_lt_or_gt

/-- The 4-cycle `C₄` is a comparability graph (oriented from even to odd vertices). -/
example : IsComparabilityGraph
    (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (3, 0)]) := by
  let G := Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (3, 0)]
  refine ⟨fun u v => u.val % 2 = 0 ∧ v.val % 2 = 1 ∧ G.Adj u v,
    { irrefl := fun _ h => by omega, trans := fun _ _ _ h₁ h₂ => by omega }, fun u v => ?_⟩
  fin_cases u <;> fin_cases v <;> simp [G, Cslib.Complexity.Karp.edgeGraph]

/-- The 5-cycle `C₅` is not a comparability graph: any transitive orientation of consecutive
edges forces a chord. -/
example : ¬ IsComparabilityGraph
    (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]) := by
  let G := Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
  rintro ⟨r, hord, hr⟩
  have htr : ∀ a b c : Fin 5, r a b → r b c → G.Adj a c :=
    fun a b c hab hbc => (hr a c).2 (Or.inl (hord.trans _ _ _ hab hbc))
  have hadj : ∀ a b : Fin 5, G.Adj a b → r a b ∨ r b a := fun a b h => (hr a b).1 h
  have e01 : r 0 1 ∨ r 1 0 := hadj 0 1 (by simp [G, Cslib.Complexity.Karp.edgeGraph])
  have e12 : r 1 2 ∨ r 2 1 := hadj 1 2 (by simp [G, Cslib.Complexity.Karp.edgeGraph])
  have e23 : r 2 3 ∨ r 3 2 := hadj 2 3 (by simp [G, Cslib.Complexity.Karp.edgeGraph])
  have e34 : r 3 4 ∨ r 4 3 := hadj 3 4 (by simp [G, Cslib.Complexity.Karp.edgeGraph])
  have e40 : r 4 0 ∨ r 0 4 := hadj 4 0 (by simp [G, Cslib.Complexity.Karp.edgeGraph])
  have n02 : ¬ G.Adj 0 2 := by simp [G, Cslib.Complexity.Karp.edgeGraph]
  have n13 : ¬ G.Adj 1 3 := by simp [G, Cslib.Complexity.Karp.edgeGraph]
  have n24 : ¬ G.Adj 2 4 := by simp [G, Cslib.Complexity.Karp.edgeGraph]
  have n30 : ¬ G.Adj 3 0 := by simp [G, Cslib.Complexity.Karp.edgeGraph]
  have n41 : ¬ G.Adj 4 1 := by simp [G, Cslib.Complexity.Karp.edgeGraph]
  rcases e01 with h01 | h10
  · rcases e12 with h12 | h21
    · exact n02 (htr 0 1 2 h01 h12)
    · rcases e23 with h23 | h32
      · rcases e34 with h34 | h43
        · exact n24 (htr 2 3 4 h23 h34)
        · rcases e40 with h40 | h04
          · exact n41 (htr 4 0 1 h40 h01)
          · exact n30 (htr 0 4 3 h04 h43).symm
      · exact n13 (htr 3 2 1 h32 h21).symm
  · rcases e12 with h12 | h21
    · rcases e23 with h23 | h32
      · exact n13 (htr 1 2 3 h12 h23)
      · rcases e34 with h34 | h43
        · rcases e40 with h40 | h04
          · exact n30 (htr 3 4 0 h34 h40)
          · exact n41 (htr 1 0 4 h10 h04).symm
        · exact n24 (htr 4 3 2 h43 h32).symm
    · exact n02 (htr 2 1 0 h21 h10).symm

end MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich
