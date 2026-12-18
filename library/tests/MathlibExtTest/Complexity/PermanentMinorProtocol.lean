/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PermanentMinorProtocol
import Mathlib.Tactic.NormNum

open Matrix.PermanentProtocol

-- A two-square terminal check gives no opportunity at all for a false claim, even over
-- a small field, and needs no asymptotic field-size hypothesis.
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (v : Fin 2 ↪ F)
    (A : Matrix (Fin 2) (Fin 2) F) (k : F) (hk : k ≠ A.permanent) (P : Prover F 2) :
    acceptance 2 v A k P = 0 := by
  simp only [acceptance, ite_eq_right hk.symm]

-- A dishonest prover's first message cannot pass the consistency check on a nonzero claim
-- when the whole first row is zero. The strategy below the first challenge is unrestricted.
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (v : Fin 4 ↪ F)
    (A : Matrix (Fin 4) (Fin 4) F) (ha : ∀ j, A 0 j = 0) (P : Prover F 4) :
    acceptance 4 v A 1 P = 0 := by simp [acceptance, ha]

-- At dimension four, the prover tree has two real challenge levels: coefficients of degree
-- at most twelve followed by coefficients of degree at most six, even on adaptive branches.
example {F : Type} (P : Prover F 4) (r : Fin 4 → F) : branchSize 4 P r = (20, 2) := by
  simp [branchSize]

-- A field need not represent distinct node indices by casts of the corresponding integers.
-- A supplied embedding alone gives the full adaptive guarantee, even in characteristic two.
example {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (v : Fin n ↪ F)
    (A : Matrix (Fin n) (Fin n) F) : ∃ P, acceptance n v A A.permanent P = 1 :=
  (completeness_soundness v A).1
