/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsMemNP

/-!
# SOLVABILITY OF PEG SOLITAIRE ON GRAPHS NP membership tests

The tests decide a path on three vertices, which one jump solves; two vertices without edges,
already solved by the initial position; three vertices without edges, where no jump is possible;
and instances with a repeated edge, a reversed edge and a loop, which are malformed. They extract
the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.PegSolitaireOnGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs

-- The path `0 - 1 - 2`: with the hole at `0`, the peg on `2` jumps over `1` to `0`.
private abbrev path : PegSolitaireOnGraphsInstance := (3, [(0, 1), (1, 2)])

private theorem path_accepted : pegSolitaireOnGraphsDec (bitEncode path) = true := by
  classical
  simp only [pegSolitaireOnGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed path; decide, 0, {0}, .single ⟨2, 1, 0, ?_, ?_, by decide,
    by decide, by decide, by decide⟩, rfl⟩
  · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide

-- Two vertices without edges: the initial position already has one peg.
example : pegSolitaireOnGraphsDec
    (bitEncode ((2, []) : PegSolitaireOnGraphsInstance)) = true := by
  classical
  simp only [pegSolitaireOnGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, 0, _, .refl, by decide⟩

-- Three vertices without edges: no jump is possible, and two pegs remain.
private abbrev threeIsolated : PegSolitaireOnGraphsInstance := (3, [])

private theorem threeIsolated_rejected :
    pegSolitaireOnGraphsDec (bitEncode threeIsolated) = false := by
  classical
  simp only [pegSolitaireOnGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, s, Q, hQ, hc⟩
  have hQs : Q = Finset.univ.erase s := by
    induction hQ with
    | refl => rfl
    | tail _ hj _ =>
      obtain ⟨x, y, z, hxy, -⟩ := hj
      simp [threeIsolated, Graph, Cslib.Complexity.Karp.edgeGraph] at hxy
  subst hQs
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
  exact absurd hc (by decide)

-- A repeated edge, a reversed edge and a loop make the instance malformed.
example : pegSolitaireOnGraphsDec
    (bitEncode ((3, [(0, 1), (0, 1)]) : PegSolitaireOnGraphsInstance)) = false := by
  classical
  simp [pegSolitaireOnGraphsDec, WellFormed]

example : pegSolitaireOnGraphsDec
    (bitEncode ((3, [(0, 1), (1, 0)]) : PegSolitaireOnGraphsInstance)) = false := by
  classical
  simp [pegSolitaireOnGraphsDec, WellFormed]

example : pegSolitaireOnGraphsDec
    (bitEncode ((3, [(1, 1)]) : PegSolitaireOnGraphsInstance)) = false := by
  classical
  simp [pegSolitaireOnGraphsDec, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧
      R (bitEncode path, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode threeIsolated).length →
      R (bitEncode threeIsolated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := pegSolitaireOnGraphs_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode threeIsolated, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [threeIsolated_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.PegSolitaireOnGraphsMemNP
