/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.MatrixSemiInvariantNullCone

/-!
# The invariant degree that cuts out the matrix null cone

For an infinite field `K` and integers `n ≥ 2` and `m ≥ 1`, the special linear group `SL_n(K)`
acts on both sides of tuples of `m` matrices of size `n × n` over `K`, and `γ(n, m)` is the least
positive integer `D` for which the homogeneous invariants of total degrees `1` through `D` have as
their common zero set the set `𝒩(n, m)` of `Matrix.leftRightNullCone`.

## Main definitions

* `Matrix.nullConeDetectingDegree`: the number `γ(n, m)`.

## Implementation notes

Invariants are written as in `Matrix.leftRightNullCone`: polynomials over `K` in the matrix entries
whose value on every tuple `Y` is unchanged when each `Y_i` is replaced by `A Y_i B⁻¹` for the same
`A, B ∈ SL_n(K)`. The number is the infimum (`sInf`) of the set of admissible degrees `D`, which is
`0` when that set is empty. The lemma `Matrix.nullConeDetectingDegree_def` unfolds the definition.

## References

* [H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*
  (arXiv:1512.03393v1, Definition 1.5, p. 3)][derksen2017matrix]
-/

public section

open scoped MatrixGroups

namespace Matrix

/-- **The invariant degree that cuts out the matrix null cone.** For an infinite field `K` and
integers `n ≥ 2` and `m ≥ 1`, `γ(n, m)` is the least positive integer `D` for which the homogeneous
invariants of total degrees `1` through `D` have common zero set `𝒩(n, m)`, the null cone
`Matrix.leftRightNullCone`: a tuple of `m` matrices of size `n × n` over `K` lies in `𝒩(n, m)`
exactly when every such invariant vanishes at it. Here an invariant is a polynomial over `K` in the
matrix entries whose value on every tuple `Y` is unchanged when each `Y_i` is replaced by
`A Y_i B⁻¹` for the same `A, B ∈ SL_n(K)`. The value is `0` if there is no such `D`.

Source: [H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*
(arXiv:1512.03393v1, Definition 1.5, p. 3)][derksen2017matrix]. -/
noncomputable def nullConeDetectingDegree (K : Type*) [Field K] [Infinite K] (n m : ℕ)
    (hn : 2 ≤ n) (hm : 1 ≤ m) : ℕ :=
  sInf {D : ℕ | 0 < D ∧
    {X : Fin m → Matrix (Fin n) (Fin n) K | ∀ p : MvPolynomial (Fin m × Fin n × Fin n) K,
      0 < p.totalDegree → p.totalDegree ≤ D → p.IsHomogeneous p.totalDegree →
      let f (Y : Fin m → Matrix (Fin n) (Fin n) K) := p.eval (fun ⟨i, j, k⟩ ↦ Y i j k)
      (∀ (A B : SL(n, K)) (Y : Fin m → Matrix (Fin n) (Fin n) K),
        f (fun i ↦ A.val * Y i * (B⁻¹).val) = f Y) → f X = 0} =
      leftRightNullCone K n m hn hm}

/-- `γ(n, m)` is the infimum of the positive integers `D` for which the homogeneous invariants of
total degrees `1` through `D` of the left–right action of `SL_n(K) × SL_n(K)` on tuples of `m`
matrices of size `n × n` over the infinite field `K` have common zero set
`Matrix.leftRightNullCone`; the infimum of the empty set is `0`. -/
theorem nullConeDetectingDegree_def (K : Type*) [Field K] [Infinite K] (n m : ℕ)
    (hn : 2 ≤ n) (hm : 1 ≤ m) :
    nullConeDetectingDegree K n m hn hm = sInf {D : ℕ | 0 < D ∧
      {X : Fin m → Matrix (Fin n) (Fin n) K | ∀ p : MvPolynomial (Fin m × Fin n × Fin n) K,
        0 < p.totalDegree → p.totalDegree ≤ D → p.IsHomogeneous p.totalDegree →
        let f (Y : Fin m → Matrix (Fin n) (Fin n) K) := p.eval (fun ⟨i, j, k⟩ ↦ Y i j k)
        (∀ (A B : SL(n, K)) (Y : Fin m → Matrix (Fin n) (Fin n) K),
          f (fun i ↦ A.val * Y i * (B⁻¹).val) = f Y) → f X = 0} =
        leftRightNullCone K n m hn hm} := by
  rw [nullConeDetectingDegree]

end Matrix
