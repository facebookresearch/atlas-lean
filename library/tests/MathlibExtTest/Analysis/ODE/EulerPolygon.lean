/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.EulerPolygon

/-! Tests for `MathlibExt.Analysis.ODE.EulerPolygon`.

* For the zero field the Euler polygon is the constant initial value $z$, at every time and for
  every step size.
* For a constant field $v$ the Euler polygon is the straight line $z + (t - a) v$, at every time
  and for every step size.
* For a step size $h > 0$ and $D$ the pairs $(t, x)$ with $t \le a + h$, the mesh points $t_0 = a$
  and $t_1 = a + h$ lie in $D$ but $t_2 = a + 2h$ does not, so $a + 2h$ is in the domain and
  $a + 5h/2$ is not. -/

open MathlibExt.Analysis.ODE.EulerPolygon
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExtTest.Analysis.ODE.EulerPolygon

-- The zero field: every mesh value, and so the polygon, is the initial value.
example (n : ℕ) (a : ℝ) (z : E n) (h t : ℝ) :
    eulerPolygon (fun _ _ => 0) a z h t = z := by
  have hm : ∀ j, eulerMeshValue (fun _ _ => 0) a z h j = z := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [eulerMeshValue, ih]
  simp [eulerPolygon, hm]

-- A constant field gives the straight line through the initial value.
example (n : ℕ) (a : ℝ) (z v : E n) (h t : ℝ) :
    eulerPolygon (fun _ _ => v) a z h t = z + (t - a) • v := by
  have hm : ∀ j : ℕ, eulerMeshValue (fun _ _ => v) a z h j = z + ((j : ℝ) * h) • v := by
    intro j
    induction j with
    | zero => simp [eulerMeshValue]
    | succ j ih =>
      simp only [eulerMeshValue, ih]
      push_cast
      rw [add_assoc, ← add_smul]
      congr 2
      ring
  simp only [eulerPolygon, hm]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

-- The polygon stops at the first mesh point outside `D`.
example (n : ℕ) (f : ℝ → E n → E n) (a : ℝ)
    (z : E n) {h : ℝ} (hh : 0 < h) :
    a + 2 * h ∈ eulerPolygonDomain f {p | p.1 ≤ a + h} a z h ∧
      a + 5 / 2 * h ∉ eulerPolygonDomain f {p | p.1 ≤ a + h} a z h := by
  constructor
  · refine ⟨1, fun k hk => ?_, by push_cast; linarith, by push_cast; linarith⟩
    interval_cases k <;> simp; linarith
  · rintro ⟨j, hD, -, hj2⟩
    have h2 : (3 / 2 : ℝ) ≤ j := by nlinarith
    have hj : 2 ≤ j := by
      have : (1 : ℝ) < j := by linarith
      exact_mod_cast this
    have := hD 2 hj
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat] at this
    linarith

end MathlibExtTest.Analysis.ODE.EulerPolygon
