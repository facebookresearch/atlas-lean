/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.LocalDecodingTruthTable
import CSLibExt.Coding.HadamardLocalDecoder

/-!
# Simulating the two-query Hadamard decoder

Use the Hadamard encoding of an arbitrary Boolean truth table on `Fin m`. Each seed selects a
pair of positions. At most twice as many seeds fail as there are erroneous encoded coordinates.
The final checks exercise a faulty deterministic procedure and genuinely adaptive query paths.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

open Cslib.CodingTheory Cslib.CodingTheory.LocalDecodingTruthTable StatMech.OSSS Finset

namespace LocalDecodingTruthTableTest

private abbrev F := ZMod 2
private abbrev Pos (m : ℕ) := Fin m → F
private def bit (a : F) := decide (a = 1)
private def val (b : Bool) : F := if b then 1 else 0
private lemma bit_val (b : Bool) : bit (val b) = b := by cases b <;> decide
private lemma val_bit (a : F) : val (bit a) = a := by decide +revert

private def enc {m : ℕ} (f : Fin m → Bool) (y : Pos m) := bit (Hadamard.encode (val ∘ f) y)

private def pairTree {m : ℕ} (i : Fin m) (y : Pos m) : DecisionTree (Pos m) :=
  let j := y + Pi.single i 1
  .node y (.node j (.leaf false) (.leaf true)) (.node j (.leaf true) (.leaf false))

private lemma pair_eval {m : ℕ} (i : Fin m) (y : Pos m) (w : Pos m → Bool) :
    (pairTree i y).eval w = bit (Hadamard.localDecode (val ∘ w) i y) := by
  change (if w y then (if w (y + Pi.single i 1) then false else true)
    else (if w (y + Pi.single i 1) then true else false)) =
    bit (val (w y) + val (w (y + Pi.single i 1)))
  cases w y <;> cases w (y + Pi.single i 1) <;> decide

private lemma local_spec {m : ℕ} (f : Fin m → Bool) (w : Pos m → Bool)
    (h : 10 * hammingDist w (enc f) ≤ Fintype.card (Pos m)) (i : Fin m) :
    2 * Fintype.card (Pos m) ≤ 3 * #{y | (pairTree i y).eval w = f i} := by
  have hd : hammingDist (val ∘ w) (Hadamard.encode (val ∘ f)) = hammingDist w (enc f) := by
    unfold hammingDist
    congr 1
    apply filter_congr
    intro y _
    rw [Function.comp_apply, enc]
    have he (b : Bool) (a : F) : val b ≠ a ↔ b ≠ bit a := by decide +revert
    exact he ..
  have hf := Hadamard.card_localDecode_ne_le (val ∘ f) (val ∘ w) i
  rw [hd] at hf
  have he (y : Pos m) : (pairTree i y).eval w = f i ↔
      Hadamard.localDecode (val ∘ w) i y = (val ∘ f) i := by
    rw [pair_eval, Function.comp_apply]
    exact ⟨fun h ↦ by rw [← h, val_bit], fun h ↦ by rw [h, bit_val]⟩
  have hc := univ.card_filter_add_card_filter_not
    (fun y ↦ Hadamard.localDecode (val ∘ w) i y = (val ∘ f) i)
  rw [card_univ] at hc
  have arith {N e good bad : ℕ} (h₁ : 10 * e ≤ N) (h₂ : bad ≤ 2 * e)
      (h₃ : good + bad = N) : 2 * N ≤ 3 * good := by omega
  have hn : 2 * Fintype.card (Pos m) ≤
      3 * #{y | Hadamard.localDecode (val ∘ w) i y = (val ∘ f) i} := arith h hf hc
  apply hn.trans_eq
  congr 2
  exact filter_congr fun y _ ↦ (he y).symm

-- For every Boolean truth table, each target bit is recovered under arbitrary tenth-fraction
-- corruption; the two unit-cost calls plus two query visits and a leaf cost exactly five.
example {m : ℕ} (f : Fin m → Bool) (A : Pos m → Bool) (i : Fin m)
    (h : 10 * #{j | A j ≠ enc f j} ≤ Fintype.card (Pos m)) :
    2 * Fintype.card (Pos m) ≤
        3 * #{y | (simulate (fun j ↦ (A j, 1)) (pairTree i y)).1 = f i} ∧
      ∀ y, (simulate (fun j ↦ (A j, 1)) (pairTree i y)).2 ≤ 5 :=
  worst_input_recovery enc pairTree (q := 2) (fun _ _ ↦ by simp [DecisionTree.depth, pairTree])
    local_spec f (fun j ↦ (A j, 1)) (K := 1) (fun _ ↦ le_rfl) h i

-- Flip just the origin of the zero truth table's length-16 Hadamard word.
private def faulty (j : Pos 4) : Bool × ℕ := (decide (j = 0), 1)

example : #{y : Pos 4 | (simulate faulty (pairTree 0 y)).1 = false} = 14 := by decide +kernel

-- After reading coordinate zero the simulator either stops or reads coordinate one twice.
private def adaptive : DecisionTree (Fin 2) :=
  .node 0 (.leaf true) (.node 1 (.node 1 (.leaf true) (.leaf false)) (.leaf false))

example : simulate (fun j ↦ (decide (j = 0), 2)) adaptive = (true, 4) ∧
    simulate (fun j ↦ (decide (j = 1), 2)) adaptive = (true, 10) := by decide

end LocalDecodingTruthTableTest
