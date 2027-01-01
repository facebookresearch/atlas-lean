/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ExtendedFba
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Tests for finite, absent and inconsistent bounds in the flux balance program. -/

open MathlibExt.Biology.Dynamics.SystemsBiology
open MathlibExt.Biology.Dynamics.SystemsBiology.ExtendedFba
open Matrix

namespace DomainsTest.Biology.Dynamics.ExtendedFba

-- On finite feasible instances the existing dual certificate still has the right cost.
example {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (l r c : Fin n → ℝ) (b : Fin m → ℝ)
    (h : (fbaFeasible S l r b).Nonempty) :
    let lo := fun j => (l j : WithBot ℝ)
    let hi := fun j => (r j : WithTop ℝ)
    ∃ y α β, dualFeasible S lo hi c y α β ∧ ↑(dualValue lo hi b y α β) = value S lo hi c b := by
  obtain ⟨y, α, β, hd, heq⟩ := exists_fbaDualValue_eq (c := c) h
  refine ⟨y, α, β, ⟨hd, by simp, by simp⟩, ?_⟩
  rw [value_coe_of_nonempty S c l r b h]
  simpa [dualValue] using congrArg (fun x : ℝ => (x : EReal)) heq

-- Inconsistent endpoints give minus infinity, not the real-valued empty supremum.
example : value (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => ↑(1 : ℝ))
    (fun _ => ↑(0 : ℝ)) ![1] 0 = ⊥ := by
  have h : fbaFeasible (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) (fun _ => 0) 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (zero_lt_one : (0 : ℝ) < 1).not_ge ((hv.2.1 0).trans (hv.2.2 0))
  rw [value, feasible_coe, h]
  simp

-- With no bounds the objective can be unbounded above.
example : value (0 : Matrix (Fin 1) (Fin 1) ℝ) ⊥ ⊤ ![1] 0 = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro t
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one t)) ?_
  apply le_sSup
  exact ⟨![t + 1], by simp [feasible], by simp [dotProduct]⟩

-- The absent upper bound cannot carry a positive multiplier, even if the dual equation holds.
example : ¬ dualFeasible (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ⊤ ![1] 0 ![1] 0 := by
  intro h
  exact one_ne_zero (h.2.1 0 rfl)

-- On a one-sided interval a negative flux is allowed, and the upper endpoint is optimal.
example : ![(-1 : ℝ)] ∈ optimalFluxes (0 : Matrix (Fin 1) (Fin 1) ℝ) ⊥
    ![↑(-1 : ℝ)] ![1] := by
  refine ⟨by simp [feasible, Fin.forall_fin_one], ?_⟩
  intro w hw
  simpa [dotProduct] using (WithTop.coe_le_coe.mp (hw.2.2 0))

end DomainsTest.Biology.Dynamics.ExtendedFba
