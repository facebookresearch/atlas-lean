/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueHamiltonianHardness
import CSLibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Correct
import Mathlib.Tactic.FinCases

/-!
Tests for `CSLibExt.Complexity.NPComplete.CliqueHamiltonianHardness`:
1. The proved reduction `cliqueDec_polyManyOneRed_cliqueHamiltonian` has the expected type.
2. Malformed encodings (`[]`, `[true]`, and `encodeKG 0 2 [true, false]` with wrong pair-bit count)
   map under `cliqueToHam` to `[]` and are rejected by `cliqueHamiltonianDec`.
3. Out-of-range threshold `k > n` (`encodeKG 2 1 []`) maps under `cliqueToHam` to `[]` and is
   rejected by `cliqueHamiltonianDec`.
4. Degenerate `n = 0, k = 0` (`encodeKG 0 0 []`) maps to the encoding of the triangle
   `(3, [(0, 1), (0, 2), (1, 2)], 3)` and is accepted.
5. `n = 1` instances with `k = 0` and `k = 1` (`encodeKG 0 1 []`, `encodeKG 1 1 []`) are accepted.
6. `n = 2, k = 2` instances with no edge (`encodeKG 2 2 [false]`) and one edge
   (`encodeKG 2 2 [true]`) are rejected and accepted respectively.
7. `n = 3, k = 3` instances with a missing edge (`encodeKG 3 3 [true, false, true]`) and a
   triangle (`encodeKG 3 3 [true, true, true]`) are rejected and accepted respectively.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Correct
  (cliqueToHam cliqueDec_eq_cliqueHamiltonianDec)
open Cslib.Complexity.Karp (encodeKG cliqueDec kgDec_encodeKG_eq_true pairs toGraph)

/-- 1. Type check of the proved polynomial-time many-one reduction. -/
example :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.cliqueDec cliqueHamiltonianDec :=
  cliqueDec_polyManyOneRed_cliqueHamiltonian

/-- 2a. Empty bitstring maps to `[]` and is rejected. -/
example : cliqueToHam [] = [] ∧ cliqueHamiltonianDec (cliqueToHam []) = false :=
  ⟨rfl, rfl⟩

/-- 2b. Truncated unary header `[true]` maps to `[]` and is rejected. -/
example : cliqueToHam [true] = [] ∧ cliqueHamiltonianDec (cliqueToHam [true]) = false :=
  ⟨rfl, rfl⟩

/-- 2c. Wrong pair-bit count (`n = 2` needs 1 pair bit, given 2) maps to `[]` and is rejected. -/
example :
    cliqueToHam (encodeKG 0 2 [true, false]) = [] ∧
      cliqueHamiltonianDec (cliqueToHam (encodeKG 0 2 [true, false])) = false :=
  ⟨rfl, rfl⟩

/-- 3. Out-of-range threshold `k = 2 > n = 1` maps to `[]` and is rejected. -/
example :
    cliqueToHam (encodeKG 2 1 []) = [] ∧
      cliqueHamiltonianDec (cliqueToHam (encodeKG 2 1 [])) = false :=
  ⟨rfl, rfl⟩

/-- 4. Degenerate `n = 0, k = 0` decodes to the triangle `(3, [(0, 1), (0, 2), (1, 2)], 3)` and
is accepted. -/
example :
    bitDecode (α := GraphColoringInstance) (cliqueToHam (encodeKG 0 0 [])) =
        some (3, [(0, 1), (0, 2), (1, 2)], 3) ∧
      cliqueHamiltonianDec (cliqueToHam (encodeKG 0 0 [])) = true := by
  refine ⟨rfl, ?_⟩
  rw [← cliqueDec_eq_cliqueHamiltonianDec]
  exact (kgDec_encodeKG_eq_true (k := 0) (n := 0) (bits := [])).mpr ⟨rfl, ∅, by simp⟩

/-- 5. `n = 1` with `k = 0` and `k = 1` are both accepted. -/
example :
    cliqueHamiltonianDec (cliqueToHam (encodeKG 0 1 [])) = true ∧
      cliqueHamiltonianDec (cliqueToHam (encodeKG 1 1 [])) = true := by
  constructor
  · rw [← cliqueDec_eq_cliqueHamiltonianDec]
    exact (kgDec_encodeKG_eq_true (k := 0) (n := 1) (bits := [])).mpr ⟨rfl, ∅, by simp⟩
  · rw [← cliqueDec_eq_cliqueHamiltonianDec]
    exact (kgDec_encodeKG_eq_true (k := 1) (n := 1) (bits := [])).mpr ⟨rfl, {0}, by simp, by simp⟩

/-- 6. `n = 2, k = 2`: edgeless graph is rejected; single edge is accepted. -/
example :
    cliqueHamiltonianDec (cliqueToHam (encodeKG 2 2 [false])) = false ∧
      cliqueHamiltonianDec (cliqueToHam (encodeKG 2 2 [true])) = true := by
  constructor
  · rw [← cliqueDec_eq_cliqueHamiltonianDec, Bool.eq_false_iff, ne_eq, cliqueDec,
      kgDec_encodeKG_eq_true]
    rintro ⟨-, s, hs⟩
    have hcard : s.card = 2 := hs.card_eq
    have hsub : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
    have h01 : (toGraph 2 [false]).Adj 0 1 := hs.isClique (by simp [hsub]) (by simp [hsub]) (by decide)
    exact absurd h01.2 (by decide)
  · rw [← cliqueDec_eq_cliqueHamiltonianDec]
    refine (kgDec_encodeKG_eq_true (k := 2) (n := 2) (bits := [true])).mpr
      ⟨rfl, Finset.univ, ?_, by simp⟩
    intro u _ v _ huv
    refine ⟨huv, ?_⟩
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide

/-- 7. `n = 3, k = 3`: missing edge is rejected; triangle is accepted. -/
example :
    cliqueHamiltonianDec (cliqueToHam (encodeKG 3 3 [true, false, true])) = false ∧
      cliqueHamiltonianDec (cliqueToHam (encodeKG 3 3 [true, true, true])) = true := by
  constructor
  · rw [← cliqueDec_eq_cliqueHamiltonianDec, Bool.eq_false_iff, ne_eq, cliqueDec,
      kgDec_encodeKG_eq_true]
    rintro ⟨-, s, hs⟩
    have hsub : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.card_eq)
    have h01 : (toGraph 3 [true, false, true]).Adj 0 1 :=
      hs.isClique (by simp [hsub]) (by simp [hsub]) (by decide)
    exact absurd h01.2 (by decide)
  · rw [← cliqueDec_eq_cliqueHamiltonianDec]
    refine (kgDec_encodeKG_eq_true (k := 3) (n := 3) (bits := [true, true, true])).mpr
      ⟨rfl, Finset.univ, ?_, by simp⟩
    intro u _ v _ huv
    refine ⟨huv, ?_⟩
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide

end MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian
