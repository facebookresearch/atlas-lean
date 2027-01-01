/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.RingTheory.MatrixSemiInvariantNullCone

/-!
# Block size needed to detect the matrix null cone

A bound is uniform over all tuples outside the null cone. The size of a witnessing block
and the matrices used to form it may both depend on the tuple.
-/

@[expose] public noncomputable section

namespace DetectionSize

open scoped Kronecker

/-- For $m$-tuples $X$ and $T$ of square matrices of sizes $n$ and $d$ over a field $K$,
this is the $nd \times nd$ matrix with $(j,k)$ block $\sum_i (X_i)_{jk} T_i$.
It is the sum of the Kronecker products of corresponding matrices.

Source: [H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*
(arXiv:1512.03393v1, §1.1, p. 2, and Definition 1.7,
p. 3)][derksen2017matrix] (not read; unverified). -/
def block {K : Type*} [Field K] {n m d : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) K)
    (T : Fin m → Matrix (Fin d) (Fin d) K) : Matrix (Fin n × Fin d) (Fin n × Fin d) K :=
  ∑ i, X i ⊗ₖ T i

/-- Over an infinite field $K$, with $n \ge 2$ and $m \ge 1$, a positive integer $s$ is a
bound if every $m$-tuple $X$ of $n \times n$ matrices outside the left–right null cone admits
some $1 \le d \le s$ and an $m$-tuple $T$ of $d \times d$ matrices for which the block matrix
has nonzero determinant.

Source: [H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*
(arXiv:1512.03393v1, §1.1, p. 2, and Definition 1.7,
p. 3)][derksen2017matrix] (not read; unverified). -/
def bounds (K : Type*) [Field K] [Infinite K] {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) : Set ℕ :=
  {s | 1 ≤ s ∧ ∀ X ∉ Matrix.leftRightNullCone K n m hn hm,
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ s ∧ ∃ T : Fin m → Matrix (Fin d) (Fin d) K, (block X T).det ≠ 0}

/-- For an infinite field $K$, $n \ge 2$ and $m \ge 1$, the detection size $\delta(n,m)$ is the
infimum of the positive bounds $s$ such that every tuple outside the left–right null cone
has a nonzero block determinant at some size $1 \le d \le s$. It is $\infty$ if there is no
such bound. Infinitude and the restrictions on $n,m$ match the domain of
`Matrix.leftRightNullCone`; taking the infimum itself does not require them.

Source: [H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*
(arXiv:1512.03393v1, §1.1, p. 2, and Definition 1.7,
p. 3)][derksen2017matrix] (not read; unverified). -/
def delta (K : Type*) [Field K] [Infinite K] {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) : WithTop ℕ :=
  sInf ((fun s : ℕ => (s : WithTop ℕ)) '' bounds K hn hm)

/-- Over an infinite field $K$ with $n \ge 2$ and $m \ge 1$, the entry at $(j,a),(k,b)$ of a
positive-size block matrix is $\sum_i (X_i)_{jk}(T_i)_{ab}$. A bound $s$ is positive and
allows each tuple outside the null cone a witness at some size between $1$ and $s$. The
infimum is at least one, is infinite exactly for the empty set of bounds, and otherwise
is the least bound. The entry formula specializes `Matrix.sum_apply` and `Matrix.kronecker_apply`.
The infimum statements use `sInf_eq_top`, `isLeast_csInf`, `WithTop.coe_sInf'` and `le_sInf`.
The entry formula itself does not require $d \ge 1$; this restriction keeps the witness sizes
positive, as in the definition of the bounds.

Source: [H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*
(arXiv:1512.03393v1, §1.1, p. 2, and Definition 1.7,
p. 3)][derksen2017matrix] (not read; unverified). -/
theorem rules (K : Type*) [Field K] [Infinite K] {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (∀ d : ℕ, 1 ≤ d → ∀ (X : Fin m → Matrix (Fin n) (Fin n) K)
      (T : Fin m → Matrix (Fin d) (Fin d) K) j k a b,
      block X T (j, a) (k, b) = ∑ i, X i j k * T i a b) ∧
    (∀ s, s ∈ bounds K hn hm ↔ 1 ≤ s ∧ ∀ X ∉ Matrix.leftRightNullCone K n m hn hm,
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ s ∧ ∃ T : Fin m → Matrix (Fin d) (Fin d) K, (block X T).det ≠ 0) ∧
    (delta K hn hm = ⊤ ↔ bounds K hn hm = ∅) ∧
    ((bounds K hn hm).Nonempty → ∃ s, IsLeast (bounds K hn hm) s ∧ delta K hn hm = ↑s) ∧
    1 ≤ delta K hn hm := by
  refine ⟨?_, fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro d _ X T j k a b
    simp only [block, Matrix.sum_apply, Matrix.kronecker_apply]
  · simp [delta, sInf_eq_top, Set.eq_empty_iff_forall_notMem]
  · intro h
    exact ⟨_, isLeast_csInf h, (WithTop.coe_sInf' h (OrderBot.bddBelow _)).symm⟩
  · apply le_sInf
    rintro _ ⟨s, hs, rfl⟩
    exact WithTop.one_le_coe.mpr hs.1

end DetectionSize
