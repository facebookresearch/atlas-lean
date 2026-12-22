/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SyndromeCompression

/-! # A two-bit syndrome for three independent binary errors -/

namespace Cslib.CodingTheory.SyndromeCompressionTests

open Matrix ProbabilityTheory BoundedDistanceBSC SyndromeCompression

private abbrev B := ZMod 2
private def H : Matrix (Fin 3) (Fin 2) B := !![1, 1; 1, 0; 0, 1]
private def G : Matrix (Fin 1) (Fin 3) B := !![1, 1, 1]
private def R : Matrix (Fin 3) (Fin 1) B := !![1; 0; 0]

private def D (s : Fin 2 → B) : Fin 3 → B :=
  if s = ![1, 1] then ![1, 0, 0] else if s = ![1, 0] then ![0, 1, 0]
  else if s = ![0, 1] then ![0, 0, 1] else 0

-- The first bit of the repetition codeword 111 was flipped. Reading that bit before correction
-- gives the wrong message; subtracting the recovered error gives the transmitted message.
example : let y : Fin 3 → B := (![1] ᵥ* G) + ![1, 0, 0]
    y = ![0, 1, 1] ∧ y ᵥ* R ≠ ![1] ∧ D (y ᵥ* H) = ![1, 0, 0] ∧
      (y - D (y ᵥ* H)) ᵥ* R = ![1] := by decide

-- All eight noises are accounted for: decompression fails precisely at weights two and three.
private lemma bad_syndromes : {z : Fin 3 → B | D (z ᵥ* H) ≠ z} = {z | 2 ≤ hammingNorm z} := by
  ext z
  exact (show ∀ z : Fin 3 → B, D (z ᵥ* H) ≠ z ↔ 2 ≤ hammingNorm z by decide) z

-- At crossover probability 1/4, this gives the nontrivial error guarantee 5/32 for each message.
example (m : Fin 1 → B) :
    (bscMeasure 3 (1 / 4) (by norm_num) (by norm_num)).real
      {z | let y := m ᵥ* G + z; (y - D (y ᵥ* H)) ᵥ* R ≠ m} ≤ 5 / 32 := by
  apply bsc_error_le_of_syndrome_compression H G R (by decide) (by decide) D
    (1 / 4) (by norm_num) (by norm_num) _ m
  rw [bad_syndromes, bsc_real_weight_ge_eq_binomTail]
  norm_num [binomTail, show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Nat.choose]

end Cslib.CodingTheory.SyndromeCompressionTests
