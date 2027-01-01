/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Isometry
public import MathlibExt.GroupTheory.SmallCriticalExponent.Orbit
public import MathlibExt.GroupTheory.SmallCriticalExponent.Patches
public import MathlibExt.GroupTheory.SmallCriticalExponent.Kernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Freeness for a torsion-free group acting on the hyperboloid

Use a different isometry to center space coordinates at each point. This gives a common
normalization of the summands in all charts, without a choice of smooth family of centers.
-/

open Set Filter Topology Real Metric MathlibExt.Hyperbolic
open scoped RealInnerProductSpace

namespace MathlibExt.OrbitPotential

open Hyperboloid

variable {n : ℕ} {G : Type*} [Group G]

private theorem smooth_isometry {f : Hyperboloid n → Hyperboloid n} (hf : Isometry f) :
    ContDiff ℝ 2 fun y => (spaceHomeomorph n) (f (ofSpace y)) := by
  let L := (extendIsometry hf).toContinuousLinearEquiv
  have h : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => (ofSpace y : Minkowski n)) := by
    change ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => (√(1 + ‖y‖ ^ 2), y))
    exact ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun y => by positivity)).prodMk
      contDiff_id
  have heq : (fun y => (spaceHomeomorph n) (f (ofSpace y))) =
      fun y => (L (ofSpace y : Minkowski n)).2 := by
    funext y
    exact congrArg Prod.snd (extendIsometry_apply hf (ofSpace y)).symm
  rw [heq]
  exact (L.contDiff.comp h).snd

private theorem space_ratio (p : Hyperboloid n) :
    ‖(p : Minkowski n).1⁻¹ • (p : Minkowski n).2‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.fst_pos.le), inv_mul_le_one₀ p.fst_pos]
  exact p.norm_snd_le_fst

private theorem normalized_term (p : Hyperboloid n) (y : EuclideanSpace ℝ (Fin n)) :
    cosh (dist (ofSpace y) p) ^ (-(1 / 2) : ℝ) =
      (p : Minkowski n).1 ^ (-(1 / 2) : ℝ) *
        kernel ((p : Minkowski n).1⁻¹ • (p : Minkowski n).2) y := by
  have h := p.fst_pos
  have hn := space_ratio p
  have hq : 0 ≤ √(1 + ‖y‖ ^ 2) - ⟪y, (p : Minkowski n).1⁻¹ • (p : Minkowski n).2⟫ := by
    apply sub_nonneg.mpr
    exact ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hn))).trans
        (Real.lt_sqrt_of_sq_lt (by linarith)).le
  rw [kernel, ← Real.mul_rpow h.le hq, cosh_dist, lorentzForm_apply, coe_ofSpace,
    real_inner_smul_right]
  congr 1
  dsimp
  field_simp
  ring

variable [MulAction G (Hyperboloid n)]

private theorem centered (o : Hyperboloid n)
    (hs : ∀ x, Summable fun g : G => cosh (dist x (g • o)) ^ (-(1 / 2) : ℝ))
    (e : Hyperboloid n ≃ᵢ Hyperboloid n) :
    let f := fun y => potential G o (e (ofSpace y))
    ContDiff ℝ 2 f ∧ ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫ = 0 →
      fderiv ℝ (fderiv ℝ f) 0 v v + fderiv ℝ (fderiv ℝ f) 0 w w < 0 := by
  let p (g : G) := e.symm (g • o)
  let b (g : G) := (p g : Minkowski n).1⁻¹ • (p g : Minkowski n).2
  let w (g : G) := (p g : Minkowski n).1 ^ (-(1 / 2) : ℝ)
  have hb (g) : ‖b g‖ ≤ 1 := space_ratio (p g)
  have hw (g) : 0 < w g := Real.rpow_pos_of_pos (p g).fst_pos _
  have he (x) (g : G) : dist (e x) (g • o) = dist x (p g) := by
    rw [← e.dist_eq x (p g)]
    simp [p]
  have hw' : Summable w := by
    simpa only [he, cosh_dist_origin, w] using hs (e (origin n))
  have heq : (fun y => potential G o (e (ofSpace y))) = fun y => ∑' g, w g * kernel (b g) y := by
    funext y
    exact tsum_congr fun g => by rw [he]; exact normalized_term (p g) y
  rw [heq]
  exact kernel_series hb hw hw'

/-- A torsion-free group acting isometrically on the hyperboloid is free if its Poincaré
series at some point converges at `1/8`. -/
public theorem isFreeGroup_of_summable [IsMulTorsionFree G] [IsIsometricSMul G (Hyperboloid n)]
    (o : Hyperboloid n)
    (hs : Summable fun g : G => exp (-(1 / 8) * dist o (g • o))) : IsFreeGroup G := by
  classical
  have : ProperlyDiscontinuousSMul G (Hyperboloid n) := properlyDiscontinuous hs
  choose e he using fun x : Hyperboloid n => exists_isometryEquiv_apply_eq (origin n) x
  let chart (x) := (spaceHomeomorph n).symm.trans (e x).toHomeomorph
  obtain ⟨hterm, hp, hb⟩ := bounds hs
  refine LocalIncrement.free_of_negative_trace (G := G) chart o he ?_ ?_ ?_ hp
    (fun g x => invariant g x) hb (representatives hs)
    (fun x => (centered o hterm (e x)).1) (fun x => (centered o hterm (e x)).2)
  · intro x y g
    exact smooth_isometry ((e x).symm.isometry.comp
      ((isometry_smul (Hyperboloid n) g).comp (e y).isometry))
  · intro K hK y
    have hf := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (Hyperboloid.isCompact_closedBall y 1) hK
    refine ⟨hf.toFinset, ?_⟩
    filter_upwards [closedBall_mem_nhds y zero_lt_one] with z hz g hg hgz
    exact hg (hf.mem_toFinset.mpr ⟨_, ⟨z, hz, rfl⟩, hgz⟩)
  · intro x
    obtain ⟨U, hu, h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G x
    refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu, ?_⟩
    intro y g k hg hk
    have hm : g * k⁻¹ ∈ MulAction.stabilizer G x := h _
      ⟨g • y, ⟨k • y, interior_subset hk, by simp [mul_smul]⟩, interior_subset hg⟩
    have : Finite (MulAction.stabilizer G x) :=
      (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := G) x).to_subtype
    exact mul_inv_eq_one.mp ((isOfFinOrder_iff_eq_one _).mp
      ((MulAction.stabilizer G x).subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨_, hm⟩)))

end MathlibExt.OrbitPotential
