/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.WernerHolevoQutrit
import Mathlib.Tactic.NormNum

open CPTPMap Matrix Complex
open scoped Matrix Kronecker

noncomputable section
namespace WernerHolevoExamples

private abbrev Q := Fin 3
local notation "Φ" => wernerHolevoQutrit

-- A nonreal off-diagonal entry moves across the diagonal without conjugation.
example : wernerHolevoQutrit.map (Matrix.single 0 1 I) 1 0 = -I / 2 := by
  rw [wernerHolevoQutrit_apply]
  norm_num [Matrix.smul_apply, Matrix.one_apply, Matrix.single, Complex.ext_iff]

private def fifth {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) := (ρ.M ^ (5 : ℕ)).trace

private lemma product_fifth (ρ τ : MState Q) : fifth (ρ.prod τ) = fifth ρ * fifth τ := by
  have hp (n : ℕ) : (ρ.m ⊗ₖ τ.m)^n = (ρ.m ^ n) ⊗ₖ (τ.m ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]
  have ht (S : MState Q) : ((fifth S : ℝ) : ℂ) = (S.m ^ 5).trace := by
    exact HermitianMat.trace_eq_trace (S.M ^ (5 : ℕ))
  unfold fifth; rw [HermitianMat.trace_eq_re_trace, HermitianMat.mat_pow]
  change (((ρ.m ⊗ₖ τ.m)^5).trace).re = fifth ρ * fifth τ
  rw [hp, Matrix.trace_kronecker, ← ht, ← ht, ← Complex.ofReal_mul, Complex.ofReal_re]

-- No product input can attain the Bell-pair value. The rational gap 5/20736 is a lower
-- bound for every product input and is attained on a product of single-copy maximizers.
example : ∀ ρ τ : MState Q,
    fifth ((CPTPMap.prod Φ Φ) (ρ.prod τ)) + 5/20736 ≤
      fifth ((CPTPMap.prod Φ Φ) (MState.pure (Ket.MES Q))) := by
  intro ρ τ
  obtain ⟨maximum, pair, _⟩ := wernerHolevo_fifth_moment
  have hBell : fifth ((CPTPMap.prod Φ Φ) (MState.pure (Ket.MES Q))) = 43/10368 := by
    change fifth _ = _ at pair; exact pair.trans (by norm_num)
  have h (S : MState Q) : fifth (Φ S) ≤ 1/16 := maximum.2 ⟨S, rfl⟩
  have hpos : 0 ≤ fifth (Φ τ) := by
    unfold fifth; rw [← HermitianMat.cfc_pow, HermitianMat.trace_cfc_eq]
    exact Finset.sum_nonneg fun i _ ↦ pow_nonneg ((Φ τ).eigenvalue_nonneg i) _
  rw [CPTPMap.prod_apply_prod, product_fifth, hBell]
  linarith [mul_le_mul (h ρ) (h τ) hpos (by norm_num : (0 : ℝ) ≤ 1/16)]

end WernerHolevoExamples
