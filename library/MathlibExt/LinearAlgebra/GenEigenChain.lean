/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Chains of generalized eigenvectors of a matrix

For a square matrix `A` over a commutative ring, a scalar `μ` and the shifted matrix
`N = A - μ • 1`, a vector `w` with `N ^ k` killing `w` while `N ^ (k - 1)` does not generates
the chain `v 1, …, v k` with `v k = w` and `v j = N * v (j + 1)`.

## Main definitions

* `genEigenChain`: the chain of generalized eigenvectors ending at a given vector.

## Main results

* `genEigenChain_last` and `genEigenChain_eq_mulVec_succ`: the two defining relations.
* `eq_genEigenChain`: those two relations determine the chain.
* `hasEigenvector_genEigenChain_zero`: under the two shifted-power conditions the chain starts
  at an eigenvector of `A` for `μ`.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.GenEigenChain

open Matrix

variable {K : Type*} [CommRing K] {n : ℕ}

/-- **Chain of generalized eigenvectors at one eigenvalue.** Let $K$ be a commutative ring, let
$A$ be an $n \times n$ matrix over $K$, let $\mu \in K$, and put $N = A - \mu I_n$, where $I_n$
is the identity matrix. For a length $k$ and a vector $w \in K^n$, the *chain of generalized
eigenvectors ending at $w$* is the family of $k$ vectors whose entry at the position $j$,
counted from $0$, is $N^{k - 1 - j} w$. Written $v_1, \dots, v_k$ in the usual one-based
numbering, it satisfies $v_k = w$ and $v_j = N v_{j+1}$, and for $k = 1$ it is $w$ alone.

The intended use fixes $k \ge 1$ and a $w$ with $N^k w = 0$ and $N^{k-1} w \ne 0$; the
definition itself puts no condition on $A$, $\mu$, $k$ or $w$.

Source: the chain relations are those of J. Lebl, *Notes on Diffy Qs: Differential Equations for
Engineers*, edition 6, version 6.11, §3.7.2, p. 166, immediately after Example 3.7.2, where they
are stated for a real matrix; they are taken here over an arbitrary commutative ring. -/
def genEigenChain (A : Matrix (Fin n) (Fin n) K) (μ : K) (k : ℕ) (w : Fin n → K)
    (j : Fin k) : Fin n → K :=
  ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ (k - 1 - (j : ℕ))).mulVec w

/-- **The chain of generalized eigenvectors ends at its generating vector.** Let $K$ be a
commutative ring, let $A$ be an $n \times n$ matrix over $K$, let $\mu \in K$, let $k \ge 1$ and
let $w \in K^n$. The last entry $v_k$ of the chain ending at $w$ is $w$. -/
theorem genEigenChain_last (A : Matrix (Fin n) (Fin n) K) (μ : K) {k : ℕ} (hk : 0 < k)
    (w : Fin n → K) :
    genEigenChain A μ k w ⟨k - 1, by omega⟩ = w := by
  simp [genEigenChain]

/-- **Each entry of the chain of generalized eigenvectors is the shifted matrix applied to the
next.** Let $K$ be a commutative ring, let $A$ be an $n \times n$ matrix over $K$, let
$\mu \in K$, put $N = A - \mu I_n$, let $k$ be a length and let $w \in K^n$. For every position
$j$ of the chain ending at $w$ other than the last, $v_j = N v_{j+1}$. -/
theorem genEigenChain_eq_mulVec_succ (A : Matrix (Fin n) (Fin n) K) (μ : K) {k : ℕ}
    (w : Fin n → K) (j : Fin k) (hj : (j : ℕ) + 1 < k) :
    genEigenChain A μ k w j =
      (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec
        (genEigenChain A μ k w ⟨(j : ℕ) + 1, hj⟩) := by
  have hpow : k - 1 - (j : ℕ) = (k - 1 - ((j : ℕ) + 1)) + 1 := by omega
  simp only [genEigenChain, hpow, pow_succ']
  rw [← mulVec_mulVec]

/-- **The two chain relations determine the chain of generalized eigenvectors.** Let $K$ be a
commutative ring, let $A$ be an $n \times n$ matrix over $K$, let $\mu \in K$, put
$N = A - \mu I_n$, let $k \ge 1$ and let $w \in K^n$. A family of $k$ vectors whose last entry
is $w$ and each of whose other entries is $N$ applied to its successor is the chain of
generalized eigenvectors ending at $w$. -/
theorem eq_genEigenChain {A : Matrix (Fin n) (Fin n) K} {μ : K} {k : ℕ} {w : Fin n → K}
    {v : Fin k → Fin n → K} (hk : 0 < k) (hlast : v ⟨k - 1, by omega⟩ = w)
    (hstep : ∀ (j : Fin k) (hj : (j : ℕ) + 1 < k),
      v j = (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec (v ⟨(j : ℕ) + 1, hj⟩)) :
    v = genEigenChain A μ k w := by
  have key : ∀ d j (hjk : j < k), k - 1 - j = d →
      v ⟨j, hjk⟩ = genEigenChain A μ k w ⟨j, hjk⟩ := by
    intro d
    induction d with
    | zero =>
      intro j hjk hd
      have hjk' : j = k - 1 := by omega
      subst hjk'
      rw [hlast, genEigenChain_last A μ hk w]
    | succ d ih =>
      intro j hjk hd
      have hj' : j + 1 < k := by omega
      rw [hstep ⟨j, hjk⟩ hj', ih (j + 1) hj' (by omega),
        genEigenChain_eq_mulVec_succ A μ w ⟨j, hjk⟩ hj']
  funext j
  obtain ⟨j, hjk⟩ := j
  exact key _ j hjk rfl

/-- **The chain of generalized eigenvectors starts at a nonzero vector.** Let $K$ be a
commutative ring, let $A$ be an $n \times n$ matrix over $K$, let $\mu \in K$, put
$N = A - \mu I_n$, let $k \ge 1$ and let $w \in K^n$ with $N^{k-1} w \ne 0$. The first entry
$v_1$ of the chain ending at $w$ is nonzero. -/
theorem genEigenChain_zero_ne_zero {A : Matrix (Fin n) (Fin n) K} {μ : K} {k : ℕ}
    {w : Fin n → K} (hk : 0 < k)
    (hne : ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ (k - 1)).mulVec w ≠ 0) :
    genEigenChain A μ k w ⟨0, hk⟩ ≠ 0 := by
  simpa [genEigenChain] using hne

/-- **The first entry of the chain of generalized eigenvectors satisfies the eigenvalue
equation.** Let $K$ be a commutative ring, let $A$ be an $n \times n$ matrix over $K$, let
$\mu \in K$, put $N = A - \mu I_n$, let $k \ge 1$ and let $w \in K^n$ with $N^k w = 0$. The
first entry $v_1$ of the chain ending at $w$ satisfies $A v_1 = \mu v_1$. It may be the zero
vector, which the eigenvalue equation alone does not exclude. -/
theorem mulVec_genEigenChain_zero {A : Matrix (Fin n) (Fin n) K} {μ : K} {k : ℕ}
    {w : Fin n → K} (hk : 0 < k)
    (hzero : ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ k).mulVec w = 0) :
    A.mulVec (genEigenChain A μ k w ⟨0, hk⟩) =
      μ • genEigenChain A μ k w ⟨0, hk⟩ := by
  have hk' : k - 1 - 0 + 1 = k := by omega
  have hstep : (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec
      (genEigenChain A μ k w ⟨0, hk⟩) = 0 := by
    simp only [genEigenChain]
    rw [mulVec_mulVec, ← pow_succ', hk', hzero]
  have hsub : (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec
      (genEigenChain A μ k w ⟨0, hk⟩) =
      A.mulVec (genEigenChain A μ k w ⟨0, hk⟩) -
        μ • genEigenChain A μ k w ⟨0, hk⟩ := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
  rw [hsub, sub_eq_zero] at hstep
  exact hstep

/-- **The chain of generalized eigenvectors starts at an eigenvector.** Let $K$ be a commutative
ring, let $A$ be an $n \times n$ matrix over $K$, let $\mu \in K$, put $N = A - \mu I_n$, let
$k \ge 1$ and let $w \in K^n$ with $N^k w = 0$ and $N^{k-1} w \ne 0$. The first entry $v_1$ of
the chain ending at $w$ is an eigenvector of $A$, read as a linear map, for the eigenvalue
$\mu$: it is nonzero and satisfies $A v_1 = \mu v_1$. -/
theorem hasEigenvector_genEigenChain_zero {A : Matrix (Fin n) (Fin n) K} {μ : K} {k : ℕ}
    {w : Fin n → K} (hk : 0 < k)
    (hzero : ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ k).mulVec w = 0)
    (hne : ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ (k - 1)).mulVec w ≠ 0) :
    Module.End.HasEigenvector (Matrix.toLin' A) μ (genEigenChain A μ k w ⟨0, hk⟩) :=
  Module.End.hasEigenvector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mpr (by
        rw [Matrix.toLin'_apply]; exact mulVec_genEigenChain_zero hk hzero),
      genEigenChain_zero_ne_zero hk hne⟩

end MathlibExt.LinearAlgebra.GenEigenChain
