/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Chemistry.TangentPlaneStability

open Chemistry.Amounts MathlibExt.SupportingGradient

-- A molar Gibbs energy that is linear in the composition is its own tangent plane, so no split
-- of an equimolar binary feed lowers it: here the two-phase split into the pure components.
example (c : (Fin 2 → ℝ) →L[ℝ] ℝ) :
    c (moleFraction fun _ : Fin 2 => (1 : ℝ)) ≤
      (1 / 2 : ℝ) * c (Pi.single 0 1) + (1 / 2 : ℝ) * c (Pi.single 1 1) := by
  have hsupp : IsSupportingGradient c
      {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
      (moleFraction fun _ : Fin 2 => (1 : ℝ)) c := by
    intro y _
    rw [map_sub, add_sub_cancel]
  have h0 : (Pi.single 0 1 : Fin 2 → ℝ) ∈ {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
    ⟨fun i => by fin_cases i <;> simp, by simp⟩
  have h1 : (Pi.single 1 1 : Fin 2 → ℝ) ∈ {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
    ⟨fun i => by fin_cases i <;> simp, by simp⟩
  have h := (WantedExt.Chemistry.tangent_plane_stability (ι := Fin 2) c (fun _ => 1)
    (fun _ => one_pos) c c.hasFDerivWithinAt).1 hsupp 2 ![1 / 2, 1 / 2]
    ![Pi.single 0 1, Pi.single 1 1] (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> assumption)
    (by norm_num [Fin.sum_univ_two])
    (by
      funext i
      fin_cases i <;> simp [Fin.sum_univ_two, moleFraction])
  simpa [Fin.sum_univ_two] using h

-- A constant energy passes the test at every positive feed.
example {ι : Type} [Fintype ι] [Nonempty ι] (n : ι → ℝ) (hn : ∀ i, 0 < n i) (e : ℝ) :
    IsSupportingGradient (fun _ => e) {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
      (moleFraction n) 0 := by
  refine (WantedExt.Chemistry.tangent_plane_stability (fun _ => e) n hn 0
    (hasFDerivWithinAt_const _ _ _)).2 fun m lam w _ _ hsum _ => ?_
  simp [← Finset.sum_mul, hsum]
