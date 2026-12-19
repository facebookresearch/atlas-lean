/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.AbsoluteConcentrationRobustness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx

/-! # Tests for positive equilibria, compatibility and maximal-time limits -/

open Domains.Biology.Dynamics Set Filter
open scoped Topology

namespace DomainsTest.Biology.Dynamics.AbsoluteConcentrationRobustness

-- The first velocity is a square; the second concentration is conserved.
private noncomputable def squareDrift (c : ℝ) : ConcentrationSystem (Fin 2) where
  field x i := if i = 0 then (x 0 - c) ^ 2 else 0
  smooth x _ := by
    refine contDiffAt_pi.mpr fun i => ?_
    split <;> fun_prop
  invariant T hT γ hx hγ i := by
    have hmono : MonotoneOn (fun t => γ t i) (Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        ((continuous_apply i).comp_continuousOn hγ.continuousOn)
        (fun t ht => (hasDerivWithinAt_pi.mp (hγ t (interior_subset ht)) i).mono interior_subset)
        (fun t _ => ?_)
      dsimp only
      split
      · exact sq_nonneg _
      · exact le_rfl
    exact (hx i).trans (hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)

-- The equilibrium constraint fixes just the first coordinate.
example : (squareDrift 1).IsStaticACR 0 1 := by
  refine ⟨zero_lt_one, ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩, fun x hx => ?_⟩
  · ext i
    simp [squareDrift]
  · simpa [squareDrift, sub_eq_zero] using congrFun hx.2 0

-- Equilibria on the boundary alone do not give static ACR, even vacuously.
example : ¬ (squareDrift 0).HasStaticACR := by
  rintro ⟨i, a, _, ⟨x, hx⟩, _⟩
  apply (hx.1 0).ne'
  simpa [squareDrift] using congrFun hx.2 0

-- A frozen coordinate cannot be dynamic ACR even if it starts at its target value.
example (c a : ℝ) : ¬ (squareDrift c).IsDynamicACR 1 a := by
  rintro ⟨_, ⟨z, _, hz⟩, _⟩
  exact hz (by simp [squareDrift])

-- Starting with the conserved coordinate equal to two cannot be compatible with level one.
example : 2 ∈ (squareDrift 1).incompatibleCoordinates 1 1 := by
  refine ⟨fun _ => 2, ⟨fun _ => by norm_num, ?_⟩, rfl⟩
  rintro ⟨x, rfl, y, ⟨_, hy⟩, _, _, hv⟩
  have hzero : ∀ v ∈ (squareDrift 1).kineticSubspace, v 1 = 0 := by
    intro v h
    induction h using Submodule.span_induction with
    | mem v h => obtain ⟨x, _, rfl⟩ := h; simp [squareDrift]
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ _ h => simp [h]
  have := hzero _ hv
  norm_num [hy] at this

-- An empty exceptional set counts as bounded, not as a separate third case.
example {D : ConcentrationSystem (Fin 2)} {i : Fin 2} {a : ℝ} (h : D.IsFullBasinACR i a) :
    D.IsWideBasinACR i a ∧ ¬ D.IsNarrowBasinACR i a := by
  have hb : BddAbove (D.incompatibleCoordinates i a) := by simp [h.2]
  exact ⟨⟨h.1, hb⟩, fun hn => hn.2 hb⟩

-- A genuine solution on a finite interval need not be maximal. The stationary trajectory at
-- (1,1) extends through every proposed finite endpoint.
example (T : ℝ) (hT : 0 < T) :
    (squareDrift 1).IsForwardSolution 1 (Ico 0 T) (fun _ => 1) ∧
      ¬ (squareDrift 1).IsUniqueMaximalSolution 1 (Ico 0 T) (fun _ => 1) := by
  have hzero : (squareDrift 1).field 1 = 0 := by ext i; simp [squareDrift]
  have hsol : (squareDrift 1).IsForwardSolution 1 (Ici 0) (fun _ => 1) := by
    refine ⟨Or.inl rfl, rfl, fun _ _ _ => zero_le_one, fun t _ => ?_⟩
    simpa only [hzero] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : Fin 2 → ℝ)
  refine ⟨⟨Or.inr ⟨T, hT, rfl⟩, rfl, hsol.2.2.1.mono_left Ico_subset_Ici_self,
    hsol.2.2.2.mono Ico_subset_Ici_self⟩, fun hmax => ?_⟩
  exact lt_irrefl T (((hmax.2 _ _ hsol).1 (mem_Ici.mpr hT.le)).2)

-- The two possible time domains in the definition give the intended one-sided limits.
example (f : ℝ → ℝ) (a T : ℝ) (hT : 0 < T) :
    Tendsto (fun t : Ico 0 T => f t) atTop (𝓝 a) ↔ Tendsto f (𝓝[<] T) (𝓝 a) := by
  have h := map_coe_atTop_of_Ioo_subset (Ico_subset_Iio_self (a := (0 : ℝ)) (b := T))
    (fun _ _ => ⟨0, hT, Ioo_subset_Ico_self⟩)
  rw [← h, tendsto_map'_iff, Function.comp_def]

example (f : ℝ → ℝ) (a : ℝ) :
    Tendsto (fun t : Ici (0 : ℝ) => f t) atTop (𝓝 a) ↔ Tendsto f atTop (𝓝 a) :=
  tendsto_comp_val_Ici_atTop

end DomainsTest.Biology.Dynamics.AbsoluteConcentrationRobustness
