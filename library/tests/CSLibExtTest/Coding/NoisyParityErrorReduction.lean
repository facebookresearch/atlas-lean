/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.NoisyParityErrorReduction

open Finset Cslib.CodingTheory.NoisyParity

private def N (_ : Unit) : Finset (Fin 8) := univ
private def noisy (j : Fin 8) : ZMod 2 := if j = 0 then 1 else 0
private def ones : Unit → ZMod 2 := fun _ ↦ 1
private theorem degreeEight (i : Unit) : (N i).card = 8 := by simp [N]
private theorem expands : ∀ S : Finset Unit, S.card ≤ 10 → 3 * 8 * S.card ≤
    4 * (univ.filter fun j : Fin 8 ↦ (S.filter fun i ↦ j ∈ N i).card = 1).card := by decide

-- With the original data zero and one false check label, seven checks initially vote to
-- flip an erroneous one. It is repaired, but that one false check stays unsatisfied.
example : Run N noisy ones 0 ∧ hammingDist (parity N 0) noisy = 1 ∧
    (unsatisfied N noisy 0).card = 1 := by
  refine ⟨?_, by decide, by decide⟩
  have hi : CanFlip N noisy ones () := by unfold CanFlip; decide
  have he : ones + Pi.single () 1 = (0 : Unit → ZMod 2) := by decide
  exact .step ones 0 () hi (he ▸ Run.stop 0 (by unfold CanFlip; decide))

-- The noisy guarantee forces zero residual errors for *any* complete run in this example.
example {u} (h : Run N noisy ones u) : u = 0 := by
  have hb := (error_reduction N degreeEight (by decide) expands 0 ones noisy h (by decide)).2
  have oneBad : hammingDist (parity N 0) noisy = 1 := by decide
  rw [oneBad] at hb
  exact hammingDist_eq_zero.mp (by omega)

-- Noiseless observations: termination plus the exact-recovery corollary gives a run to truth.
example : Run N (parity N 0) ones 0 := by
  obtain ⟨u,hu⟩ := exists_run N (parity N 0) ones
  have : u = 0 := eq_of_clean_checks N degreeEight (by decide) expands 0 ones hu (by decide)
  exact this ▸ hu
