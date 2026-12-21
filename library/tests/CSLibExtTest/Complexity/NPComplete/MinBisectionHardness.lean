/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinBisectionHardness
import CSLibExt.Complexity.NPComplete.MinBisection.Internal.Correct
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to MINIMUM BISECTION

Checks the stated reduction theorem on a satisfiable formula, an unsatisfiable formula, an empty
formula, and malformed inputs; exercises the internal CLIQUE-to-MINIMUM-BISECTION map on degenerate
and boundary inputs (empty string, malformed header, wrong pair-bit count, `k > n`, `n = 0` with
`k = 0`, and 2-vertex yes/no clique graphs); and directly decodes and verifies the output instance
for `(k = 1, n = 2, bits = [false])` with nonzero cut budget `K = 1` via an explicit bisection
without rewriting through the correctness theorem.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinBisectionHardness

open Cslib.CookLevin Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.MinBisection
open Cslib.Complexity.MinBisection.Internal.Correct

example : Cslib.Complexity.PolyManyOneRed satDec minBisectionDec :=
  satDec_polyManyOneRed_minBisection

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      minBisectionDec (f (encodeCNF [])) = true ∧
      minBisectionDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      minBisectionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      minBisectionDec (f []) = false ∧
      minBisectionDec (f [true]) = false := by
  obtain ⟨f, hf, hdec⟩ := satDec_polyManyOneRed_minBisection
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdec]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [← hdec]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [← hdec, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp h
    have h0 : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have h1 : v 0 = false := by simpa using hv [(0, false)] (by simp)
    rw [h0] at h1
    exact Bool.noConfusion h1
  · rw [← hdec]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)
  · rw [← hdec]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

-- Degenerate and boundary inputs to `cliqueToMinBisection`.
example : cliqueToMinBisection [] = [] := rfl
example : cliqueToMinBisection [true] = [] := rfl
example : cliqueToMinBisection (encodeKG 0 2 []) = [] := by decide
example : cliqueToMinBisection (encodeKG 3 2 [true]) = [] := by decide
example : minBisectionDec (cliqueToMinBisection []) = false := rfl
example : minBisectionDec (cliqueToMinBisection (encodeKG 3 2 [true])) = false := by
  rw [← cliqueDec_eq_minBisectionDec, Bool.eq_false_iff]
  intro h
  obtain ⟨-, s, hs⟩ := kgDec_encodeKG_eq_true.mp h
  have hle : s.card ≤ 2 := by simpa using Finset.card_le_univ s
  have := hs.card_eq
  omega

-- `n = 0, k = 0` is a yes-instance (empty clique of size 0).
example : minBisectionDec (cliqueToMinBisection (encodeKG 0 0 [])) = true := by
  rw [← cliqueDec_eq_minBisectionDec]
  exact kgDec_encodeKG_eq_true.mpr ⟨rfl, ∅, by simp⟩

-- `K_2` has a 2-clique; the empty graph on 2 vertices does not.
example : minBisectionDec (cliqueToMinBisection (encodeKG 2 2 [true])) = true := by
  rw [← cliqueDec_eq_minBisectionDec]
  refine kgDec_encodeKG_eq_true.mpr ⟨rfl, Finset.univ, ?_⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨fun a _ b _ hab => ⟨hab, ?_⟩, by simp⟩
  rcases a with ⟨_ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _, hb⟩ <;>
    first | omega | rfl

example : minBisectionDec (cliqueToMinBisection (encodeKG 2 2 [false])) = false := by
  rw [← cliqueDec_eq_minBisectionDec, Bool.eq_false_iff]
  intro h
  obtain ⟨-, s, hs⟩ := kgDec_encodeKG_eq_true.mp h
  have hsub : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.card_eq)
  have hadj := hs.isClique (hsub ▸ Finset.mem_univ (0 : Fin 2))
    (hsub ▸ Finset.mem_univ (1 : Fin 2)) (by decide)
  exact Bool.false_ne_true hadj.2

-- Direct output check with nonzero cut budget `K = 1`: `(k = 1, n = 2, bits = [false])` decodes
-- to a 14-vertex instance with budget 1 and is accepted via the explicit bisection
-- `{0, 8, 9, 10, 11, 12, 13}` (which cuts only the single balancing edge `(0, 3)`).
example :
    MetaMathlibExt.BitstringEncoding.bitDecode (α := MinBisectionInstance)
      (cliqueToMinBisection (encodeKG 1 2 [false])) =
      some (bisectInstance 2 1 [false]) ∧
    (bisectInstance 2 1 [false]).1 = 14 ∧
    (bisectInstance 2 1 [false]).2.2 = 1 := by
  have hdec : MetaMathlibExt.BitstringEncoding.bitDecode (α := MinBisectionInstance)
      (cliqueToMinBisection (encodeKG 1 2 [false])) =
      some (bisectInstance 2 1 [false]) := by
    have hlen : ([false] : List Bool).length = (pairs 2).length := rfl
    rw [cliqueToMinBisection, decodeKG_encodeKG]
    simp [hlen, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  exact ⟨hdec, by decide, by decide⟩

example : minBisectionDec (cliqueToMinBisection (encodeKG 1 2 [false])) = true := by
  have hdec : MetaMathlibExt.BitstringEncoding.bitDecode (α := MinBisectionInstance)
      (cliqueToMinBisection (encodeKG 1 2 [false])) =
      some (bisectInstance 2 1 [false]) := by
    have hlen : ([false] : List Bool).length = (pairs 2).length := rfl
    rw [cliqueToMinBisection, decodeKG_encodeKG]
    simp [hlen, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  unfold minBisectionDec
  rw [hdec]
  simp only [decide_eq_true_eq]
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨{0, 8, 9, 10, 11, 12, 13}, by decide, by decide, ?_⟩⟩
  rintro ⟨cut, hsub, hlen, hcross⟩
  let S : Finset ℕ := {0, 8, 9, 10, 11, 12, 13}
  let p : ℕ × ℕ → Bool := fun e =>
    decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))
  have hfeq : cut.filter p = cut :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (hcross e he)
  have hfilt : cut.Sublist ((bisectInstance 2 1 [false]).2.1.filter p) :=
    hfeq ▸ hsub.filter p
  have hle : cut.length ≤ ((bisectInstance 2 1 [false]).2.1.filter p).length := hfilt.length_le
  have hcount : ((bisectInstance 2 1 [false]).2.1.filter p).length = 1 := by decide
  have hbudget : (bisectInstance 2 1 [false]).2.2 = 1 := by decide
  omega

end CSLibExtTest.Complexity.NPComplete.MinBisectionHardness
