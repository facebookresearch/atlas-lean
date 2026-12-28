/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EntropyTriple

open InformationTheory
open scoped ENNReal

-- Only the values on the support matter, even for infinite alphabets.
example : IsEntropyTriple (PMF.pure (7 : ℕ)) id Nat.succ (fun n ↦ n == 7) := by
  classical
  simp [IsEntropyTriple, PMF.pure_map, entropyBits, PMF.pure_apply, apply_ite, surprisal]

-- The pair of constants misses the information in the first observation.
example (p : PMF ℕ) (hp : entropyBits p ≠ 0) :
    ¬ IsEntropyTriple p id (Function.const ℕ ()) (Function.const ℕ ()) := by
  rintro ⟨-, -, -, h₁₂, ha, -, -, h₂₃, hb⟩
  have h := (h₁₂.trans ha).symm.trans (h₂₃.trans hb)
  have hzero : entropyBits (PMF.pure ()) = 0 := by simp [entropyBits, tsum_fintype, surprisal]
  exact hp (by simpa [PMF.map_id, PMF.map_const, hzero] using h)

-- Extended-real equalities alone do not suffice at infinite entropy.
example (p : PMF ℕ) (hp : entropyBits p = ∞) : ¬ IsEntropyTriple p id id id := by
  intro h
  exact h.1 (by rw [PMF.map_id, hp])
