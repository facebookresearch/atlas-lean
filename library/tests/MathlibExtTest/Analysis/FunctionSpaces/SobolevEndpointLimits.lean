/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionSpaces.SobolevEndpointLimits

/-! # Tests for the endpoint limits of interval Sobolev derivatives -/

open Filter MeasureTheory Set Topology

-- On a right half-line we get a right limit at the finite end and decay at infinity.
example {a : ℝ} {f g : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi a)))
    (hg : MemLp g 2 (volume.restrict (Ioi a)))
    (hac : ∀ x > a, ∀ y > a, AbsolutelyContinuousOnInterval f x y)
    (hd : ∀ᵐ x ∂volume.restrict (Ioi a), HasDerivAt f (g x) x) :
    (∃ z : ℂ, Tendsto f (𝓝[>] a) (𝓝 z)) ∧ Tendsto f atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ x > a, ‖f x‖ ≤ C := by
  let v : ℕ → ℝ → ℂ := fun j => if j = 0 then f else g
  have h := SobolevInterval.endpoint_limits isOpen_Ioi ordConnected_Ioi (nonempty_Ioi (a := a))
    (v := v) (m := 1) le_rfl (fun j _ => by unfold v; split <;> assumption)
    (fun j hj => by obtain rfl := Nat.lt_one_iff.mp hj; exact hac)
    (fun j hj => by obtain rfl := Nat.lt_one_iff.mp hj; exact hd)
  obtain ⟨hfin, _, htop⟩ := h.1 0 Nat.zero_lt_one
  exact ⟨hfin a (by simp), htop (Ioi_mem_atTop a), h.2⟩

-- At the largest eligible order (one below the top), both ends of the line are infinite.
example {v : ℕ → ℝ → ℂ} (hL : ∀ j ≤ 2, MemLp (v j) 2 volume)
    (hac : ∀ j < 2, ∀ x y, AbsolutelyContinuousOnInterval (v j) x y)
    (hd : ∀ j < 2, ∀ᵐ x, HasDerivAt (v j) (v (j + 1) x) x) :
    Tendsto (v 1) atBot (𝓝 0) ∧ Tendsto (v 1) atTop (𝓝 0) := by
  have h := SobolevInterval.endpoint_limits isOpen_univ ordConnected_univ univ_nonempty
    (v := v) (m := 2) (by decide) (by simpa using hL)
    (fun j hj x _ y _ => hac j hj x y) (by simpa using hd)
  exact ⟨(h.1 1 (by decide)).2.1 univ_mem, (h.1 1 (by decide)).2.2 univ_mem⟩
