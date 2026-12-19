/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.Encoding

namespace Cslib.Complexity.FOTC.Internal

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- Renaming, shifting, and congruence on free variables below a bound.
example (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) :
    tcEval G ρ (tcBase G) (shift 2 (ltF 0 1)) ↔ (ρ 2).val < (ρ 3).val := by
  simp [tcEval_shift]

example (G : TCOrderedGraph) (ρ₁ ρ₂ : ℕ → Fin G.1) (h : ∀ j < 2, ρ₁ j = ρ₂ j) :
    tcEval G ρ₁ (tcBase G) (ltF 0 1) ↔ tcEval G ρ₂ (tcBase G) (ltF 0 1) :=
  tcEval_congr_below (m := 2) (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> omega) h

-- First-order constants, including out-of-range constants evaluating to `False`.
example (ρ : ℕ → Fin 3) :
    ¬ tcEval (3, List.replicate 9 false) ρ (tcBase (3, List.replicate 9 false)) (isConstF 3 0) := by
  rw [tcEval_isConstF]
  exact Nat.ne_of_lt (ρ 0).isLt

example :
    let G : TCOrderedGraph := (3, List.replicate 9 false)
    let ρ : ℕ → Fin 3 := fun | 0 => ⟨0, by omega⟩ | _ => ⟨2, by omega⟩
    tcEval G ρ (tcBase G) (.and (isMinF 0) (isMaxF 1)) := by
  intro G ρ
  simp [G, ρ]

-- Base-n tuple value, roundtrip, and carry propagation in `tupleSuccF` on `d = 2` and `d = 0`.
example : tupleVal (ofNatTuple (n := 5) (by omega) 2 17) = 17 :=
  tupleVal_ofNatTuple (by omega) 2 17 (by decide)

example : tupleVal (ofNatTuple (n := 5) (by omega) 0 0) = 0 :=
  tupleVal_ofNatTuple (by omega) 0 0 (by decide)

example :
    let G : TCOrderedGraph := (3, List.replicate 9 false)
    let ρ : ℕ → Fin 3 := fun
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨2, by omega⟩
      | 2 => ⟨1, by omega⟩
      | _ => ⟨0, by omega⟩
    tcEval G ρ (tcBase G)
      (tupleSuccF (d := 2) (fun i => i.val) (fun i => i.val + 2)) := by
  intro G ρ
  rw [tcEval_tupleSuccF, tupleVal_two, tupleVal_two]
  decide

-- Addition, multiplication, and Euclidean division on tuples and single variables.
example :
    let G : TCOrderedGraph := (5, List.replicate 25 false)
    let ρ : ℕ → Fin 5 := fun
      | 0 => ⟨1, by omega⟩
      | 1 => ⟨3, by omega⟩
      | 2 => ⟨0, by omega⟩
      | 3 => ⟨4, by omega⟩
      | 4 => ⟨2, by omega⟩
      | _ => ⟨2, by omega⟩
    tcEval G ρ (tcBase G)
      (tupleAddF (d := 2) (fun i => i.val) (fun i => i.val + 2) (fun i => i.val + 4)) := by
  intro G ρ
  rw [tcEval_tupleAddF, tupleVal_two, tupleVal_two, tupleVal_two]
  decide

example :
    let G : TCOrderedGraph := (7, List.replicate 49 false)
    let ρ : ℕ → Fin 7 := fun
      | 0 => ⟨2, by omega⟩
      | 1 => ⟨3, by omega⟩
      | _ => ⟨6, by omega⟩
    tcEval G ρ (tcBase G) (finMulF 0 1 2) := by
  intro G ρ
  rw [tcEval_finMulF]
  decide

example :
    let G : TCOrderedGraph := (7, List.replicate 49 false)
    let ρ : ℕ → Fin 7 := fun
      | 0 => ⟨5, by omega⟩
      | 1 => ⟨2, by omega⟩
      | 2 => ⟨2, by omega⟩
      | _ => ⟨1, by omega⟩
    tcEval G ρ (tcBase G) (finDivModF 0 1 2 3) := by
  intro G ρ
  rw [tcEval_finDivModF]
  decide

-- Division by 2 and 3, powers of 2, `bitF`, `domainBitF`, `log2F`, and `natSizeF`.
example :
    let G : TCOrderedGraph := (5, List.replicate 25 false)
    let ρ : ℕ → Fin 5 := fun
      | 0 => ⟨2, by omega⟩
      | _ => ⟨4, by omega⟩
    tcEval G ρ (tcBase G) (pow2F 0 1) := by
  intro G ρ
  rw [tcEval_pow2F G (by decide)]
  decide

example :
    let G : TCOrderedGraph := (5, List.replicate 25 false)
    let ρ : ℕ → Fin 5 := fun | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | _ => ⟨2, by omega⟩
    tcEval G ρ (tcBase G) (.and (domainBitF 0) (.and (.not (domainBitF 1)) (domainBitF 2))) := by
  intro G ρ
  simp only [tcEval_and, tcEval_not, tcEval_domainBitF G (by decide)]
  decide

example :
    let G : TCOrderedGraph := (5, List.replicate 25 false)
    let ρ : ℕ → Fin 5 := fun | 0 => ⟨2, by omega⟩ | _ => ⟨3, by omega⟩
    tcEval G ρ (tcBase G) (.and (log2F 0) (natSizeF 1)) := by
  intro G ρ
  simp only [tcEval_and, tcEval_log2F G (by decide), tcEval_natSizeF G (by decide)]
  decide

-- Non-canonical `decodeNat` cases: `[false]` and `[false, true]` both decode to `2`,
-- `[true, false]` and `[true, false, true]` both decode to `5`, and `[]` decodes to `0`.
example : Computability.decodeNat [false] = 2 :=
  (decodeNat_eq_iff [false] 2).mpr (Or.inr ⟨rfl, rfl⟩)

example : Computability.decodeNat [true, false] = 5 :=
  (decodeNat_eq_iff [true, false] 5).mpr (Or.inr ⟨rfl, rfl⟩)

example : Computability.decodeNat [] = 0 :=
  (decodeNat_eq_iff [] 0).mpr (Or.inl rfl)

-- Input-tape length and symbol predicates on a canonical 5-vertex graph with edge `(0, 0)`.
private def sampleGraph5 : TCOrderedGraph :=
  (5, true :: List.replicate 24 false)

private theorem sampleGraph5_len : sampleGraph5.2.length = sampleGraph5.1 * sampleGraph5.1 := by
  decide

example : (bitEncode sampleGraph5).length = 82 := by
  rw [length_bitEncode_tcOrderedGraph]
  decide

example : (bitEncode sampleGraph5).length + 2 < sampleGraph5.1 ^ 3 :=
  length_bitEncode_tcOrderedGraph_lt_cube sampleGraph5_len (by decide)

-- Verify `inputSymbolF` at boundaries (`0`, `83`), header (`1`, `2`, `4`, `7`), and edge `(0, 0)` (`9`).
example :
    let ρ : ℕ → Fin sampleGraph5.1 := fun j =>
      if h : j < 3 then ofNatTuple (n := 5) (by omega) 3 0 ⟨j, h⟩ else ⟨0, by decide⟩
    tcEval sampleGraph5 ρ (tcBase sampleGraph5) (inputSymbolF (fun i => i.val) none) := by
  intro ρ
  rw [tcEval_inputSymbolF sampleGraph5 sampleGraph5_len (by decide)]
  have h : tupleVal (ρ ∘ fun i : Fin 3 => i.val) = 0 := by
    change tupleVal (ofNatTuple (n := 5) (by omega) 3 0) = 0
    exact tupleVal_ofNatTuple (by omega) 3 0 (by decide)
  rw [h]; rfl

example :
    let ρ : ℕ → Fin sampleGraph5.1 := fun j =>
      if h : j < 3 then ofNatTuple (n := 5) (by omega) 3 1 ⟨j, h⟩ else ⟨0, by decide⟩
    tcEval sampleGraph5 ρ (tcBase sampleGraph5) (inputSymbolF (fun i => i.val) (some true)) := by
  intro ρ
  rw [tcEval_inputSymbolF sampleGraph5 sampleGraph5_len (by decide)]
  have h : tupleVal (ρ ∘ fun i : Fin 3 => i.val) = 1 := by
    change tupleVal (ofNatTuple (n := 5) (by omega) 3 1) = 1
    exact tupleVal_ofNatTuple (by omega) 3 1 (by decide)
  rw [h]; decide

example :
    let ρ : ℕ → Fin sampleGraph5.1 := fun j =>
      if h : j < 3 then ofNatTuple (n := 5) (by omega) 3 2 ⟨j, h⟩ else ⟨0, by decide⟩
    tcEval sampleGraph5 ρ (tcBase sampleGraph5) (inputSymbolF (fun i => i.val) (some true)) := by
  intro ρ
  rw [tcEval_inputSymbolF sampleGraph5 sampleGraph5_len (by decide)]
  have h : tupleVal (ρ ∘ fun i : Fin 3 => i.val) = 2 := by
    change tupleVal (ofNatTuple (n := 5) (by omega) 3 2) = 2
    exact tupleVal_ofNatTuple (by omega) 3 2 (by decide)
  rw [h]; decide

example :
    let ρ : ℕ → Fin sampleGraph5.1 := fun j =>
      if h : j < 3 then ofNatTuple (n := 5) (by omega) 3 4 ⟨j, h⟩ else ⟨0, by decide⟩
    tcEval sampleGraph5 ρ (tcBase sampleGraph5) (inputSymbolF (fun i => i.val) (some false)) := by
  intro ρ
  rw [tcEval_inputSymbolF sampleGraph5 sampleGraph5_len (by decide)]
  have h : tupleVal (ρ ∘ fun i : Fin 3 => i.val) = 4 := by
    change tupleVal (ofNatTuple (n := 5) (by omega) 3 4) = 4
    exact tupleVal_ofNatTuple (by omega) 3 4 (by decide)
  rw [h]; decide

example :
    let ρ : ℕ → Fin sampleGraph5.1 := fun j =>
      if h : j < 3 then ofNatTuple (n := 5) (by omega) 3 7 ⟨j, h⟩ else ⟨0, by decide⟩
    tcEval sampleGraph5 ρ (tcBase sampleGraph5) (inputSymbolF (fun i => i.val) (some false)) := by
  intro ρ
  rw [tcEval_inputSymbolF sampleGraph5 sampleGraph5_len (by decide)]
  have h : tupleVal (ρ ∘ fun i : Fin 3 => i.val) = 7 := by
    change tupleVal (ofNatTuple (n := 5) (by omega) 3 7) = 7
    exact tupleVal_ofNatTuple (by omega) 3 7 (by decide)
  rw [h]; decide

example :
    let ρ : ℕ → Fin sampleGraph5.1 := fun j =>
      if h : j < 3 then ofNatTuple (n := 5) (by omega) 3 9 ⟨j, h⟩ else ⟨0, by decide⟩
    tcEval sampleGraph5 ρ (tcBase sampleGraph5) (inputSymbolF (fun i => i.val) (some true)) := by
  intro ρ
  rw [tcEval_inputSymbolF sampleGraph5 sampleGraph5_len (by decide)]
  have h : tupleVal (ρ ∘ fun i : Fin 3 => i.val) = 9 := by
    change tupleVal (ofNatTuple (n := 5) (by omega) 3 9) = 9
    exact tupleVal_ofNatTuple (by omega) 3 9 (by decide)
  rw [h]; decide

example :
    let ρ : ℕ → Fin sampleGraph5.1 := fun j =>
      if h : j < 3 then ofNatTuple (n := 5) (by omega) 3 83 ⟨j, h⟩ else ⟨0, by decide⟩
    tcEval sampleGraph5 ρ (tcBase sampleGraph5) (inputSymbolF (fun i => i.val) none) := by
  intro ρ
  rw [tcEval_inputSymbolF sampleGraph5 sampleGraph5_len (by decide)]
  have h : tupleVal (ρ ∘ fun i : Fin 3 => i.val) = 83 := by
    change tupleVal (ofNatTuple (n := 5) (by omega) 3 83) = 83
    exact tupleVal_ofNatTuple (by omega) 3 83 (by decide)
  rw [h]; decide

-- Bounded-size first-order definability via `exists_fo_of_lt_bound`.
example : ∃ φ : TCFO, IsFO φ ∧
    (tcSat (1, [true]) (by omega) φ) ∧ (¬ tcSat (1, [false]) (by omega) φ) := by
  obtain ⟨φ, hFO, hsat⟩ := exists_fo_of_lt_bound 2 {(1, [true])}
  refine ⟨φ, hFO, (hsat (1, [true]) rfl (by omega) (by omega)).mpr rfl, ?_⟩
  intro h
  have := (hsat (1, [false]) rfl (by omega) (by omega)).mp h
  cases this

end Cslib.Complexity.FOTC.Internal
