/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.TransversalReturnTime
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# A transverse hit in negative time

Translation at unit speed is restricted to the time interval $(-2,2)$. The section is
defined only where the first coordinate is negative and is hit at time $-1$ from zero.
-/

open Set

local notation "Line" => EuclideanSpace ℝ (Fin 1)

example (k : ℕ) (hk : 1 ≤ k) :
    ∃ V : Set Line, IsOpen V ∧ 0 ∈ V ∧ ∃ τ : Line → ℝ, ContDiffOn ℝ k τ V ∧ τ 0 = -1 ∧
      ∀ y ∈ V, τ y ∈ Ioo (-2) 2 ∧ y 0 + τ y < 0 ∧ y 0 + τ y = -1 := by
  let v : Line := WithLp.toLp 2 fun _ => 1
  let L : Line →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hv : L v = 1 := rfl
  let Φ (z : Line × ℝ) := z.1 + z.2 • v
  let D : Set (Line × ℝ) := univ ×ˢ Ioo (-2) 2
  have reg : ContDiffOn ℝ k Φ D := (contDiff_fst.add (contDiff_snd.smul_const v)).contDiffOn
  have curve (y : Line) : IsIntegralCurveOn (fun t => Φ (y, t)) (fun _ _ => v) (Ioo (-2) 2) := by
    intro t _
    have hd : HasDerivAt (fun s => y + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add y
    exact hd.hasDerivWithinAt
  have slice (y : Line) : {t | (y, t) ∈ D} = Ioo (-2) 2 := by ext; simp [D]
  have U : IsOpen (L ⁻¹' Iio 0) := isOpen_Iio.preimage L.continuous
  obtain ⟨V, vo, vx, _, τ, ct, te, hit, _⟩ := ReturnTime.sectionTime hk isOpen_univ U
    (subset_univ _) (fun _ => v) contDiffOn_const (D := D) (isOpen_univ.prod isOpen_Ioo) Φ reg
    (by
      intro y _
      rw [slice]
      exact ⟨by norm_num [D], by simp [Φ], ordConnected_Ioo, fun _ _ => mem_univ _, curve y⟩)
    (fun z => L z + 1) (L.contDiff.add contDiff_const).contDiffOn
    (by intro z _ _; rw [fderiv_add_const, L.fderiv, hv]; exact one_ne_zero)
    0 (-1) (mem_univ _) (by norm_num [D]) (by simp [Φ, hv]) (by simp [Φ, hv])
  refine ⟨V, vo, vx, τ, ct, te, ?_⟩
  intro y hy
  obtain ⟨hd, hu, hz⟩ := hit y hy
  have hL : L (Φ (y, τ y)) = y 0 + τ y := by simp [Φ, hv]; rfl
  change L (Φ (y, τ y)) < 0 at hu
  rw [hL] at hu hz
  exact ⟨hd.2, hu, eq_neg_of_add_eq_zero_left hz⟩
