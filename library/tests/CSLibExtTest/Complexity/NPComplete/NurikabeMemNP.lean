/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NurikabeMemNP

/-!
# NURIKABE membership tests

Without any numbers, the board must be entirely black. This works for a domino, but not
for a square of four cells. Test the verifier supplied by NP membership on both boards.
-/

namespace CSLibExtTest.Complexity.NPComplete.NurikabeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Nurikabe

private abbrev domino : NurikabeInstance := [[0, 0]]
private abbrev pool : NurikabeInstance := [[0, 0], [0, 0]]

private theorem domino_yes : nurikabeDec (bitEncode domino) = true := by
  simp only [nurikabeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed rows cols; decide, fun _ _ => true, ?_, ?_, ?_, ?_⟩
  · have zero : ∀ x, label domino x = 0 := by decide
    exact fun x hx => (hx (zero x)).elim
  · intro C
    obtain ⟨v, _⟩ := C.nonempty_supp
    exact (Bool.false_ne_true v.property.symm).elim
  · intro x y
    by_cases h : x.val.2 = y.val.2
    · have e : x = y := Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) h)
      exact e ▸ SimpleGraph.Reachable.rfl
    apply SimpleGraph.Adj.reachable
    change (Grid domino).Adj x.val y.val
    rw [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
    have hx : x.val.2.val < 2 := x.val.2.isLt
    have hy : y.val.2.val < 2 := y.val.2.isLt
    exact .inr ⟨by omega, Subsingleton.elim (α := Fin 1) _ _⟩
  · intro r c hr
    exact (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le r)) hr).elim

private theorem pool_no : nurikabeDec (bitEncode pool) = false := by
  simp only [nurikabeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, p, _, white, _, square⟩
  have zero : ∀ x, label pool x = 0 := by decide
  have black (r c : ℕ) (hr : r < 2) (hc : c < 2) : p r c = true := by
    cases h : p r c with
    | true => rfl
    | false =>
      obtain ⟨v, _, hv, _⟩ := white (SimpleGraph.connectedComponentMk _
        ⟨(⟨r, hr⟩, ⟨c, hc⟩), h⟩)
      exact (hv (zero _)).elim
  exact square 0 0 (by decide) (by decide) ⟨black 0 0 (by decide) (by decide),
    black 0 1 (by decide) (by decide), black 1 0 (by decide) (by decide),
    black 1 1 (by decide) (by decide)⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode domino).length ∧ R (bitEncode domino, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode pool).length → R (bitEncode pool, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := nurikabe_mem_NP
  refine ⟨p, R, hR, (h _).mp domino_yes, fun w hw => Bool.eq_false_iff.mpr fun e => ?_⟩
  exact Bool.false_ne_true (pool_no.symm.trans ((h _).mpr ⟨w, hw, e⟩))

-- A ragged board fails the length check even though neither row is empty.
example : nurikabeDec (bitEncode ([[0, 0], [0]] : NurikabeInstance)) = false := by
  simp [nurikabeDec, bitDecode_bitEncode, WellFormed, cols]

end CSLibExtTest.Complexity.NPComplete.NurikabeMemNP
