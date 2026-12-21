/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Matrix.Basis

/-! # Uniqueness of the trace among cyclic linear functionals -/

open Module

namespace LinearMap

private lemma matrix_trace_of_cyclic {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι K →ₗ[K] K) (hσ : ∀ A B, σ (A * B) = σ (B * A))
    (hI : σ 1 = (Fintype.card ι : K)) (A : Matrix ι ι K) : σ A = A.trace := by
  classical
  have hd (i j : ι) : σ (Matrix.single i i 1) = σ (Matrix.single j j 1) := by
    simpa using hσ (Matrix.single i j 1) (Matrix.single j i 1)
  have diag (i : ι) : σ (Matrix.single i i 1) = 1 := by
    have hn : (Fintype.card ι : K) ≠ 0 := by
      have := Nonempty.intro i
      exact_mod_cast Fintype.card_ne_zero
    have e := hI
    rw [← Matrix.sum_single_one, map_sum] at e
    simp_rw [fun j => hd j i] at e
    simpa [nsmul_eq_mul, hn] using e
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B hA hB => simp [hA, hB]
  | h_std_basis i j x =>
    by_cases hij : i = j
    · subst j
      rw [Matrix.trace_single_eq_same, ← mul_one x, ← smul_eq_mul, ← Matrix.smul_single,
        map_smul, diag, smul_eq_mul]
    · have e := hσ (Matrix.single i i 1) (Matrix.single i j x)
      simpa [Ne.symm hij, hij] using e

/-- **Cyclicity and the value at the identity characterize the trace.**
Let $V$ be a finite-dimensional real or complex vector space. A linear functional $\tau$ on
$\operatorname{End}(V)$ is the trace if and only if $\tau(ST)=\tau(TS)$ for every pair of
endomorphisms and $\tau(I)=\dim V$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8D, Exercise 10, p. 331](https://linear.axler.net/LADR4e.pdf#page=345), for nonzero real or
complex spaces. The zero-dimensional case is derived here. -/
public theorem cyclic_and_apply_one_iff_eq_trace {K V : Type*} [RCLike K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (τ : Module.End K V →ₗ[K] K) :
    ((∀ S T : Module.End K V, τ (S * T) = τ (T * S)) ∧ τ 1 = (finrank K V : K)) ↔
      τ = trace K V := by
  classical
  constructor
  · rintro ⟨hcyc, hI⟩
    let b := Module.Free.chooseBasis K V
    let e := LinearMap.toMatrixAlgEquiv b
    let σ := τ.comp e.symm.toLinearMap
    have hc (A B) : σ (A * B) = σ (B * A) := by simpa [σ] using hcyc (e.symm A) (e.symm B)
    have hσ : σ 1 = (Fintype.card (Module.Free.ChooseBasisIndex K V) : K) := by
      simpa [σ, finrank_eq_card_basis b] using hI
    ext T
    have h := matrix_trace_of_cyclic σ hc hσ (e T)
    calc τ T = (e T).trace := by simpa [σ] using h
         _ = trace K V T := (trace_eq_matrix_trace K b T).symm
  · rintro rfl; exact ⟨trace_mul_comm K, trace_one K V⟩

end LinearMap
