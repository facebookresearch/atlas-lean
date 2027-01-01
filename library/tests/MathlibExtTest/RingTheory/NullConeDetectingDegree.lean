/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.NullConeDetectingDegree

/-! # Tests for the invariant degree that cuts out the matrix null cone -/

open scoped MatrixGroups

open Matrix

variable (K : Type*) [Field K] [Infinite K]

-- An admissible degree bounds `γ(n, m)` from above.
example (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (D : ℕ) (hD : 0 < D)
    (h : {X : Fin m → Matrix (Fin n) (Fin n) K | ∀ p : MvPolynomial (Fin m × Fin n × Fin n) K,
      0 < p.totalDegree → p.totalDegree ≤ D → p.IsHomogeneous p.totalDegree →
      let f (Y : Fin m → Matrix (Fin n) (Fin n) K) := p.eval (fun ⟨i, j, k⟩ ↦ Y i j k)
      (∀ (A B : SL(n, K)) (Y : Fin m → Matrix (Fin n) (Fin n) K),
        f (fun i ↦ A.val * Y i * (B⁻¹).val) = f Y) → f X = 0} =
      leftRightNullCone K n m hn hm) :
    nullConeDetectingDegree K n m hn hm ≤ D := by
  rw [nullConeDetectingDegree_def]
  exact Nat.sInf_le ⟨hD, h⟩

-- When some degree is admissible, `γ(n, m)` is positive.
example (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (D : ℕ) (hD : 0 < D)
    (h : {X : Fin m → Matrix (Fin n) (Fin n) K | ∀ p : MvPolynomial (Fin m × Fin n × Fin n) K,
      0 < p.totalDegree → p.totalDegree ≤ D → p.IsHomogeneous p.totalDegree →
      let f (Y : Fin m → Matrix (Fin n) (Fin n) K) := p.eval (fun ⟨i, j, k⟩ ↦ Y i j k)
      (∀ (A B : SL(n, K)) (Y : Fin m → Matrix (Fin n) (Fin n) K),
        f (fun i ↦ A.val * Y i * (B⁻¹).val) = f Y) → f X = 0} =
      leftRightNullCone K n m hn hm) :
    0 < nullConeDetectingDegree K n m hn hm := by
  rw [nullConeDetectingDegree_def]
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rcases Nat.sInf_eq_zero.1 h0 with h0' | hempty
  · exact lt_irrefl 0 h0'.1
  · exact Set.Nonempty.ne_empty ⟨D, by exact ⟨hD, h⟩⟩ hempty

-- When some degree is admissible, `γ(n, m)` is itself admissible.
example (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (D : ℕ) (hD : 0 < D)
    (h : {X : Fin m → Matrix (Fin n) (Fin n) K | ∀ p : MvPolynomial (Fin m × Fin n × Fin n) K,
      0 < p.totalDegree → p.totalDegree ≤ D → p.IsHomogeneous p.totalDegree →
      let f (Y : Fin m → Matrix (Fin n) (Fin n) K) := p.eval (fun ⟨i, j, k⟩ ↦ Y i j k)
      (∀ (A B : SL(n, K)) (Y : Fin m → Matrix (Fin n) (Fin n) K),
        f (fun i ↦ A.val * Y i * (B⁻¹).val) = f Y) → f X = 0} =
      leftRightNullCone K n m hn hm) :
    nullConeDetectingDegree K n m hn hm ∈ {D : ℕ | 0 < D ∧
      {X : Fin m → Matrix (Fin n) (Fin n) K | ∀ p : MvPolynomial (Fin m × Fin n × Fin n) K,
        0 < p.totalDegree → p.totalDegree ≤ D → p.IsHomogeneous p.totalDegree →
        let f (Y : Fin m → Matrix (Fin n) (Fin n) K) := p.eval (fun ⟨i, j, k⟩ ↦ Y i j k)
        (∀ (A B : SL(n, K)) (Y : Fin m → Matrix (Fin n) (Fin n) K),
          f (fun i ↦ A.val * Y i * (B⁻¹).val) = f Y) → f X = 0} =
        leftRightNullCone K n m hn hm} := by
  rw [nullConeDetectingDegree_def]
  exact Nat.sInf_mem ⟨D, by exact ⟨hD, h⟩⟩
