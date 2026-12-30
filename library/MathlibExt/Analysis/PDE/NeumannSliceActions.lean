/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannMultiplier

/-!
# Operations on spatial slices

Linear combinations of cylinder fields commute almost everywhere with
slicing. A multiplier on the cylinder gives the same norm bound for its
action on almost every spatial slice.
-/

open MeasureTheory Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U : Set (E n)} {T : ℝ}

local notation "I" => Ioo (0 : ℝ) T

/-- The slice of a sum is the sum of slices almost everywhere, by
`Lp.coeFn_add` and `slice_eq`. -/
public theorem slice_add (u v : SpaceTimeL2 U T) :
    ∀ᵐ t ∂volume.restrict I, slice (u + v) t = slice u t + slice v t := by
  filter_upwards [slice_eq (Lp.coeFn_add u v), slice_ae u, slice_ae v] with t ht hu hv
  exact Lp.ext (ht.trans ((hu.add hv).symm.trans (Lp.coeFn_add _ _).symm))

/-- The slice of a difference is the difference of slices almost everywhere,
by `Lp.coeFn_sub` and `slice_eq`. -/
public theorem slice_sub (u v : SpaceTimeL2 U T) :
    ∀ᵐ t ∂volume.restrict I, slice (u - v) t = slice u t - slice v t := by
  filter_upwards [slice_eq (Lp.coeFn_sub u v), slice_ae u, slice_ae v] with t ht hu hv
  exact Lp.ext (ht.trans ((hu.sub hv).symm.trans (Lp.coeFn_sub _ _).symm))

/-- The slice of a real multiple is the corresponding multiple of the slice
almost everywhere, by `Lp.coeFn_smul` and `slice_eq`. -/
public theorem slice_smul (c : ℝ) (u : SpaceTimeL2 U T) :
    ∀ᵐ t ∂volume.restrict I, slice (c • u) t = c • slice u t := by
  filter_upwards [slice_eq (Lp.coeFn_smul c u), slice_ae u] with t ht hu
  refine Lp.ext (ht.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm))
  filter_upwards [hu] with x hx
  simp only [Pi.smul_apply, hx]

/-- Almost every spatial slice of the multiplier action is bounded in L² by
the cylinder essential supremum times the norm of the input slice. -/
public theorem Multiplier.norm_slice (A : Multiplier U T) (u : SpaceTimeL2 U T) :
    ∀ᵐ t ∂volume.restrict I, ‖slice (A.act u) t‖ ≤ A.bound * ‖slice u t‖ := by
  have hs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (ae_le_lpNorm_exponent_top A.bounded))
  filter_upwards [slice_eq (A.act_ae u), slice_ae u, hs] with t ht hu hb
  have hp : 0 ≤ A.bound := lpNorm_nonneg
  rw [← abs_of_nonneg hp, ← Real.norm_eq_abs, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ht, hu, hb, Lp.coeFn_smul A.bound (slice u t)] with x hx hy hz hw
  rw [hx, hw, Pi.smul_apply, norm_smul, Real.norm_eq_abs A.bound, abs_of_nonneg hp, hy, norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
