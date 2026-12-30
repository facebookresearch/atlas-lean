/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannAverages
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Multiplication on a backward time grid

Average a bounded coefficient times a spatial value on each cell. This
preserves the operator bound and recovers the cell averages of the product
with a reconstructed field. No point values at time nodes are needed.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U : Set (E n)} {T : ℝ}

local notation "I" => Ioo (0 : ℝ) T
local notation "μ" => Measure.prod (Measure.restrict volume U) (Measure.restrict volume I)

/-- A real coefficient essentially bounded on the space-time cylinder. -/
public structure Multiplier (U : Set (E n)) (T : ℝ) where
  /-- The coefficient function. -/
  val : E n × ℝ → ℝ
  /-- Essential boundedness on the cylinder. -/
  bounded : MemLp val ∞ ((volume.restrict U).prod (volume.restrict (Ioo 0 T)))

namespace Multiplier

variable (A : Multiplier U T)

/-- Essential supremum of the absolute value of the coefficient on the cylinder. -/
@[expose] public def bound : ℝ := lpNorm A.val ∞ μ

/-- Multiply a space-time L² field by the coefficient. -/
public def act (u : SpaceTimeL2 U T) : SpaceTimeL2 U T :=
  (show MemLp (A.val * ⇑u) 2 μ from A.bounded.mul (Lp.memLp u)).toLp _

/-- The action is pointwise multiplication almost everywhere, by `MemLp.coeFn_toLp`. -/
public theorem act_ae (u : SpaceTimeL2 U T) :
    ⇑(A.act u) =ᵐ[μ] fun z => A.val z * u z :=
  (show MemLp (A.val * ⇑u) 2 μ from A.bounded.mul (Lp.memLp u)).coeFn_toLp

/-- Multiplication by the real coefficient can be moved across the L² pairing. -/
public theorem inner_act (u v : SpaceTimeL2 U T) :
    ⟪A.act u, v⟫ = ⟪u, A.act v⟫ := by
  rw [pairing (A.act_ae u) (b := v) EventuallyEq.rfl,
    pairing (a := u) EventuallyEq.rfl (A.act_ae v)]
  exact integral_congr_ae (.of_forall fun _ => by ring)

/-- The L² norm of the product is bounded by the essential supremum of the coefficient
times the L² norm of the field. -/
public theorem norm_act (u : SpaceTimeL2 U T) : ‖A.act u‖ ≤ A.bound * ‖u‖ := by
  have hp : 0 ≤ A.bound := lpNorm_nonneg
  rw [← abs_of_nonneg hp, ← Real.norm_eq_abs, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [A.act_ae u, ae_le_lpNorm_exponent_top A.bounded,
    Lp.coeFn_smul A.bound u] with z hz hb hs
  rw [hz, hs, Pi.smul_apply, norm_smul, Real.norm_eq_abs A.bound, abs_of_nonneg hp, norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

variable (G : Grid T)

/-- The cell average of the product of the coefficient and a spatial datum,
extended by zero for indices beyond the grid. -/
public def onCell (i : ℕ) (x : ScalarL2 U) : ScalarL2 U :=
  if i < G.count then G.average i (A.act (G.block i x)) else 0

/-- The cell action has the same upper bound on its L² norm as multiplication
on the cylinder, uniformly in the cell and the grid. -/
public theorem norm_onCell (i : ℕ) (x : ScalarL2 U) :
    ‖A.onCell G i x‖ ≤ A.bound * ‖x‖ := by
  have hp : 0 ≤ A.bound := lpNorm_nonneg
  unfold onCell
  split
  next hi =>
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ G.pos
    refine (G.norm_average_sq _ _).trans ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (A.norm_act (G.block i x)) 2).trans ?_
    rw [mul_pow, G.norm_block_sq hi, mul_pow]
    exact le_of_eq (by ring)
  next => simpa using mul_nonneg hp (norm_nonneg x)

private theorem act_local {u v : SpaceTimeL2 U T} (i : ℕ)
    (h : ∀ᵐ t ∂volume.restrict I, t ∈ G.cell i → slice u t = slice v t) :
    ∀ᵐ t ∂volume.restrict I, t ∈ G.cell i → slice (A.act u) t = slice (A.act v) t := by
  filter_upwards [h, slice_ae u, slice_ae v, slice_eq (A.act_ae u), slice_eq (A.act_ae v)]
    with t ht hu hv h₁ h₂
  intro hx
  rw [ht hx] at hu
  apply Lp.ext
  refine h₁.trans (EventuallyEq.trans ?_ h₂.symm)
  filter_upwards [hu.symm.trans hv] with x he
  exact congrArg (A.val (x, t) * ·) he

/-- The cell average of the product with a reconstructed field is the cell
action on the corresponding value. -/
public theorem average_act_piece {i : ℕ} (hi : i < G.count) (x : ℕ → ScalarL2 U) :
    G.average i (A.act (G.piece x)) = A.onCell G i (x i) := by
  apply ext_inner_right ℝ
  intro v
  apply mul_left_cancel₀ G.pos.ne'
  rw [onCell, ite_eq_left hi, G.average_inner hi, G.average_inner hi,
    G.inner_block, G.inner_block]
  refine integral_congr_ae ?_
  have he : ∀ᵐ t ∂volume.restrict I, t ∈ G.cell i →
      slice (G.piece x) t = slice (G.block i (x i)) t := by
    filter_upwards [G.slice_piece x, G.slice_block i (x i)] with t ht hb hx
    rw [ht _ hi hx, hb, indicator_of_mem hx]
  have hl := (ae_restrict_iff' (show MeasurableSet (G.cell i) from measurableSet_Ioc)).mpr
    (A.act_local G i he)
  filter_upwards [hl] with t ht
  rw [ht]

end Multiplier

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
