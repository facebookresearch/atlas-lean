/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace HomogeneousLinearLoop

/-- The simultaneous update `x := Ax` satisfies every strict guard inequality at every
iteration, including iteration zero. -/
@[expose] public def RunsForever {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i : Fin m, 0 < (B.mulVec ((A.toLin' ^ k) x)) i

/-- Failure of termination from every initial state: some initial state runs forever. -/
public def Nonterminating {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, RunsForever A B x

/-- For the real homogeneous loop `while (Bx > 0) {x := Ax}`, nontermination yields a
nonzero real eigenvector for a positive eigenvalue whose guard components are nonnegative.
If every such eigenvector has strictly positive guard components, nontermination is
equivalent to an infinite run starting from an eigenvector.

The guard conjunction is nonempty (`0 < m`); with an empty guard, even `A = 0` runs forever
and need not have a positive eigenvalue.

Source: A. Tiwari, "Termination of linear programs", CAV 2004, LNCS 3114, pp. 70–82,
Section 2, Theorems 1–2 and Corollary 2. In Section 2.1 the guard matrix `B` has rational entries;
here `A` and `B` are real matrices. -/
public theorem_wanted nonterminating_eigenvector_witness {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    (Nonterminating A B →
      ∃ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ ∧ Module.End.HasEigenvector A.toLin' μ v ∧ (∀ i : Fin m, 0 ≤ (B.mulVec v) i)) ∧
    ((∀ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ → Module.End.HasEigenvector A.toLin' μ v →
          (∀ i : Fin m, 0 ≤ (B.mulVec v) i) → (∀ i : Fin m, 0 < (B.mulVec v) i)) →
      (Nonterminating A B ↔
        ∃ (μ : ℝ) (v : Fin n → ℝ), Module.End.HasEigenvector A.toLin' μ v ∧ RunsForever A B v))

end HomogeneousLinearLoop
