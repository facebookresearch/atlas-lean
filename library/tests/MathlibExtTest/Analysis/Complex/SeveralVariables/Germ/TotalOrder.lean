/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.Germ.TotalOrder

/-!
# Tests for the total order of a holomorphic germ

The constant `1` on `ℂ²` has order zero at the origin, and the first coordinate function has
order one there.
-/

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.Germ.TotalOrder

open MathlibExt.SeveralComplexVariables

/-- The constant `1` has a nonzero homogeneous part of degree zero. -/
example :
    taylorHomogeneousPart (fun h : Fin 2 → ℂ => (fun _ : Fin 2 → ℂ => (1 : ℂ)) (0 + h)) 0 ≠ 0 :=
  ((taylorHomogeneousPart_order_eq_iff (f := fun _ : Fin 2 → ℂ => (1 : ℂ)) (p := 0)
    analyticAt_const 0).2 ⟨fun m hm => absurd hm (Nat.not_lt_zero m), Fin.elim0, by simp⟩).2

/-- The first coordinate function on `ℂ²` has order one at the origin: its homogeneous part of
degree zero vanishes and its homogeneous part of degree one does not. -/
example :
    taylorHomogeneousPart (fun h : Fin 2 → ℂ => (fun z : Fin 2 → ℂ => z 0) (0 + h)) 0 = 0 ∧
      taylorHomogeneousPart (fun h : Fin 2 → ℂ => (fun z : Fin 2 → ℂ => z 0) (0 + h)) 1 ≠ 0 := by
  have ha : AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 0) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt 0
  have hd : fderiv ℂ (fun z : Fin 2 → ℂ => z 0) 0 =
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 :=
    (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) 0 0).fderiv
  have h := (taylorHomogeneousPart_order_eq_iff ha 1).2 ⟨fun m hm j => ?_, fun _ => 0, ?_⟩
  · exact ⟨h.1 0 Nat.zero_lt_one, h.2⟩
  · obtain rfl : m = 0 := Nat.lt_one_iff.1 hm
    simp
  · rw [iteratedFDeriv_one_apply, hd]
    simp
