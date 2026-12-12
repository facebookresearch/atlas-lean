/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.QuasispeciesSharpPeak
import Mathlib.Tactic.NormNum

/-! # Tests for the sharp-peak Galton–Watson model

* The master sequence has fitness `σ`, and every other genotype has fitness `1`.
* A letter stays with probability `1 - q` and turns into a given other letter of a four-letter
  alphabet with probability `q / 3`; on a single locus the mutation kernel is that one factor.
* The zeroth Hamming class is the master sequence alone.
* Class frequencies are zero at extinction, and a process that is extinct from the start is not
  in the survival set.
-/

namespace DomainsTest.Biology.Dynamics.QuasispeciesSharpPeak

open Domains.Biology.Dynamics.QuasispeciesSharpPeak

example (σ : ℝ) (w : Genotype 2 3) : fitness σ w w = σ := by
  simp [fitness]

example (σ : ℝ) (w u : Genotype 2 3) (h : u ≠ w) : fitness σ w u = 1 := by
  simp [fitness, h]

example (q : ℝ) : mutationProb 4 q 0 0 = 1 - q := by
  simp [mutationProb]

example (q : ℝ) : mutationProb 4 q 0 1 = q / 3 := by
  norm_num [mutationProb]

example (q : ℝ) (u v : Genotype 3 1) :
    mutationKernel 3 1 q u v = mutationProb 3 q (u 0) (v 0) := by
  simp [mutationKernel]

example (w : Genotype 2 3) : hammingClass 2 3 w 0 = {w} := by
  ext u
  simp [hammingClass]

example (w : Genotype 2 3) (k : ℕ) : classFreq 2 3 w k (fun _ => 0) = 0 := by
  simp [classFreq, totalPop]

example {Ω : Type*} [MeasurableSpace Ω] :
    survivalSet 2 3 (fun (_ : ℕ) (_ : Ω) (_ : Genotype 2 3) => (0 : ℕ)) = ∅ := by
  ext ω
  simp [survivalSet, totalPop]

end DomainsTest.Biology.Dynamics.QuasispeciesSharpPeak
