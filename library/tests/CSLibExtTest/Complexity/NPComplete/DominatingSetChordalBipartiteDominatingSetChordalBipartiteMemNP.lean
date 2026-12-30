/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetChordalBipartiteDominatingSetChordalBipartiteMemNP
import Mathlib.Tactic.FinCases

namespace CSLibExtTest.Complexity.NPComplete
namespace DominatingSetChordalBipartiteDominatingSetChordalBipartiteMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalBipartite

private abbrev path (k : ℕ) : DominatingSetInstance := (4, [(0, 1), (1, 2), (2, 3)], k)

private theorem path_adj {k : ℕ} (u v : Fin 4) :
    (Graph (path k)).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  change (Graph (path 0)).Adj u v ↔ _
  fin_cases u <;> fin_cases v <;>
    unfold Graph Cslib.Complexity.Karp.edgeGraph SimpleGraph.fromRel <;> decide

private theorem path_yes : dominatingSetChordalBipartiteDec (bitEncode (path 2)) = true := by
  simp only [dominatingSetChordalBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, ?_, by decide⟩, ?_⟩
  · unfold MetaMathlibExt.Complexity.NPComplete.DominatingSet.WellFormed
    decide
  · refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, by omega⟩) ?_⟩
    intro u v h e
    have he := congrArg Fin.val e
    change u.val % 2 = v.val % 2 at he
    obtain h | h := (path_adj u v).mp h <;> omega
  · intro n hn ⟨f⟩
    have h := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at h
    omega
  · refine ⟨{1, 2}, by decide, fun v => ?_⟩
    fin_cases v
    · exact Or.inr ⟨1, by decide, (path_adj _ _).mpr (Or.inr (by decide))⟩
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨2, by decide, (path_adj _ _).mpr (Or.inl (by decide))⟩

private theorem path_no : dominatingSetChordalBipartiteDec (bitEncode (path 1)) = false := by
  simp only [dominatingSetChordalBipartiteDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, S, hcard, hdom⟩
  have left : ∃ v ∈ S, v.val ≤ 1 := by
    rcases hdom 0 with h | ⟨u, hu, h⟩
    · exact ⟨0, h, by decide⟩
    · refine ⟨u, hu, ?_⟩
      have := (path_adj u 0).mp h
      change u.val + 1 = 0 ∨ 1 = u.val at this
      omega
  have right : ∃ v ∈ S, 2 ≤ v.val := by
    rcases hdom 3 with h | ⟨u, hu, h⟩
    · exact ⟨3, h, by decide⟩
    · refine ⟨u, hu, ?_⟩
      have := (path_adj u 3).mp h
      change u.val + 1 = 3 ∨ 4 = u.val at this
      omega
  obtain ⟨u, hu, hleft⟩ := left
  obtain ⟨v, hv, hright⟩ := right
  have hne : u ≠ v := fun e => by
    have := congrArg Fin.val e
    omega
  have htwo := Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
  change S.card ≤ 1 at hcard
  omega

private abbrev hexagon : DominatingSetInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], 6)

private theorem hexagon_no : dominatingSetChordalBipartiteDec (bitEncode hexagon) = false := by
  simp only [dominatingSetChordalBipartiteDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, _⟩
  have edge (u v : Fin 6) : (Graph hexagon).Adj u v ↔ (SimpleGraph.cycleGraph 6).Adj u v := by
    fin_cases u <;> fin_cases v <;>
      unfold Graph Cslib.Complexity.Karp.edgeGraph SimpleGraph.fromRel <;> decide
  exact hw.2.2.1 6 (by decide) ⟨⟨⟨id, fun _ _ h => h⟩, fun {u v} => edge u v⟩⟩

-- A single polynomial-time verifier accepts a certificate for the path at budget two.
-- It rejects bounded certificates for the path at budget one and for the induced hexagon.
example : ∃ (p : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime verify ∧
    (∃ w, w.length ≤ p.eval (bitEncode (path 2)).length ∧
      verify (bitEncode (path 2), w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (path 1)).length →
      verify (bitEncode (path 1), w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode hexagon).length →
      verify (bitEncode hexagon, w) = false) := by
  obtain ⟨p, verify, hpoly, hspec⟩ := dominatingSetChordalBipartite_mem_NP
  have reject {x : List Bool} (hx : dominatingSetChordalBipartiteDec x = false) (w : List Bool)
      (hsize : w.length ≤ p.eval x.length) : verify (x, w) = false := by
    cases hv : verify (x, w) with
    | false => rfl
    | true =>
      have ht := (hspec x).mpr ⟨w, hsize, hv⟩
      simp [hx] at ht
  exact ⟨p, verify, hpoly, (hspec _).mp path_yes, reject path_no, reject hexagon_no⟩

end DominatingSetChordalBipartiteDominatingSetChordalBipartiteMemNP
end CSLibExtTest.Complexity.NPComplete
