/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Hyperboloid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Poincaré ball model of hyperbolic space

The **Poincaré ball** `PoincareBall n` is the open unit ball `{x ∈ ℝⁿ | ‖x‖ < 1}` of Euclidean
space `EuclideanSpace ℝ (Fin n)`. The map
`toHyperboloid x = ((1 + ‖x‖²) / (1 - ‖x‖²), (2 / (1 - ‖x‖²)) • x)`
is a bijection onto the hyperboloid model `Hyperboloid n` (the upper sheet `x.1 > 0` of
`lorentzForm x x = -1` in Lorentzian space `ℝ × ℝⁿ`, time coordinate first, signature
`(−, +, …, +)`), with inverse `(t, y) ↦ y / (1 + t)` (stereographic projection from `(-1, 0)`).
We give the ball the metric making this bijection an isometry, and prove:

* `PoincareBall.cosh_dist`: `cosh (dist x y) = 1 + 2 ‖x - y‖² / ((1 - ‖x‖²) (1 - ‖y‖²))`;
* `PoincareBall.dist_origin`: `dist (origin n) x = log ((1 + ‖x‖) / (1 - ‖x‖))` (`origin n` is the
  centre `0`);
* `PoincareBall.topology_induced_hyperboloid`, `PoincareBall.isEmbedding_coe`: the topology of
  this metric is the subspace topology of the ball in `ℝⁿ` (the instance carries the subspace
  topology definitionally);
* the ball is a proper geodesic metric space, isometric to the hyperboloid
  (`PoincareBall.isometryEquivHyperboloid`).

## Main declarations

* `MathlibExt.Hyperbolic.PoincareBall`, `PoincareBall.instMetricSpace`.
* `PoincareBall.toHyperboloid`, `PoincareBall.ofHyperboloid`,
  `PoincareBall.isometryEquivHyperboloid`.
* `PoincareBall.cosh_dist`, `PoincareBall.dist_eq`, `PoincareBall.dist_origin`.
* `PoincareBall.isEmbedding_coe`, `PoincareBall.instProperSpace`, `PoincareBall.isGeodesicSpace`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, GTM 149, §4.5.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open Topology

namespace MathlibExt.Hyperbolic

/-- **The Poincaré ball model** of hyperbolic `n`-space: the open unit ball of `ℝⁿ`. Its metric
(`PoincareBall.instMetricSpace`) satisfies
`cosh (dist x y) = 1 + 2 ‖x - y‖² / ((1 - ‖x‖²) (1 - ‖y‖²))` (`PoincareBall.cosh_dist`). -/
def PoincareBall (n : ℕ) : Type := {x : EuclideanSpace ℝ (Fin n) // ‖x‖ < 1}

namespace PoincareBall

variable {n : ℕ}

/-- A point of the Poincaré ball as a vector of `ℝⁿ`. -/
@[coe] def toEuclidean (x : PoincareBall n) : EuclideanSpace ℝ (Fin n) := x.1

instance : CoeOut (PoincareBall n) (EuclideanSpace ℝ (Fin n)) := ⟨toEuclidean⟩

theorem coe_injective :
    Function.Injective ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) :=
  Subtype.val_injective

@[simp, norm_cast]
theorem coe_inj {x y : PoincareBall n} :
    (x : EuclideanSpace ℝ (Fin n)) = y ↔ x = y :=
  coe_injective.eq_iff

@[ext]
theorem ext {x y : PoincareBall n} (h : (x : EuclideanSpace ℝ (Fin n)) = y) : x = y :=
  coe_injective h

@[simp]
theorem coe_mk (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 1) :
    ((⟨x, hx⟩ : PoincareBall n) : EuclideanSpace ℝ (Fin n)) = x :=
  rfl

theorem norm_lt_one (x : PoincareBall n) : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1 := x.2

theorem one_sub_norm_sq_pos (x : PoincareBall n) :
    0 < 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  have h := x.norm_lt_one
  have h0 := norm_nonneg (x : EuclideanSpace ℝ (Fin n))
  nlinarith

/-- The centre `0` of the Poincaré ball. -/
def origin (n : ℕ) : PoincareBall n := ⟨0, by simp⟩

@[simp]
theorem coe_origin : (origin n : EuclideanSpace ℝ (Fin n)) = 0 := rfl

/-! ### The bijection with the hyperboloid -/

/-- The point `((1 + ‖x‖²) / (1 - ‖x‖²), (2 / (1 - ‖x‖²)) • x)` of the hyperboloid corresponding to
the point `x` of the ball. -/
def toHyperboloid (x : PoincareBall n) : Hyperboloid n :=
  ⟨((1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2),
    (2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) • (x : EuclideanSpace ℝ (Fin n))), by
    have h := x.one_sub_norm_sq_pos
    rw [lorentzForm_self, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos h)]
    field_simp
    ring, div_pos (by positivity) x.one_sub_norm_sq_pos⟩

theorem coe_toHyperboloid (x : PoincareBall n) :
    (x.toHyperboloid : Minkowski n) =
      ((1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2),
        (2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) • (x : EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- The point `y / (1 + t)` of `ℝⁿ` attached to a point `(t, y)` of the hyperboloid lies in the open
unit ball. -/
theorem norm_inv_one_add_fst_smul_snd_lt_one (p : Hyperboloid n) :
    ‖(1 + (p : Minkowski n).1)⁻¹ • (p : Minkowski n).2‖ < 1 := by
  have h1 := p.one_le_fst
  have h2 := p.norm_snd_le_fst
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_lt_iff₀
    (by linarith), mul_one]
  linarith

/-- The point `y / (1 + t)` of the ball corresponding to the point `(t, y)` of the hyperboloid
(stereographic projection from `(-1, 0)` to the hyperplane `t = 0`). -/
def ofHyperboloid (p : Hyperboloid n) : PoincareBall n :=
  ⟨(1 + (p : Minkowski n).1)⁻¹ • (p : Minkowski n).2, norm_inv_one_add_fst_smul_snd_lt_one p⟩

@[simp]
theorem coe_ofHyperboloid (p : Hyperboloid n) :
    (ofHyperboloid p : EuclideanSpace ℝ (Fin n)) =
      (1 + (p : Minkowski n).1)⁻¹ • (p : Minkowski n).2 :=
  rfl

theorem ofHyperboloid_toHyperboloid (x : PoincareBall n) :
    ofHyperboloid x.toHyperboloid = x := by
  ext1
  have h := x.one_sub_norm_sq_pos
  rw [coe_ofHyperboloid, coe_toHyperboloid, smul_smul]
  convert one_smul ℝ (x : EuclideanSpace ℝ (Fin n))
  field_simp
  ring

private theorem norm_sq_snd (p : Hyperboloid n) :
    ‖(p : Minkowski n).2‖ ^ 2 = (p : Minkowski n).1 ^ 2 - 1 := by
  have h := p.lorentzForm_self_eq_neg_one
  rw [lorentzForm_self] at h
  linarith

private theorem one_sub_norm_sq_ofHyperboloid (p : Hyperboloid n) :
    1 - ‖(ofHyperboloid p : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 2 / (1 + (p : Minkowski n).1) := by
  have h1 := p.one_le_fst
  rw [coe_ofHyperboloid, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_snd]
  field_simp
  ring

theorem toHyperboloid_ofHyperboloid (p : Hyperboloid n) :
    (ofHyperboloid p).toHyperboloid = p := by
  have h1 := p.one_le_fst
  have hsq : ‖(ofHyperboloid p : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      1 - 2 / (1 + (p : Minkowski n).1) := by
    linarith [one_sub_norm_sq_ofHyperboloid p]
  ext1
  rw [coe_toHyperboloid, one_sub_norm_sq_ofHyperboloid, hsq]
  refine Prod.ext ?_ ?_
  · change (1 + (1 - 2 / (1 + (p : Minkowski n).1))) / (2 / (1 + (p : Minkowski n).1)) = _
    field_simp
    ring
  · change (2 / (2 / (1 + (p : Minkowski n).1))) •
      ((1 + (p : Minkowski n).1)⁻¹ • (p : Minkowski n).2) = _
    rw [smul_smul]
    convert one_smul ℝ (p : Minkowski n).2
    field_simp

/-- The bijection between the Poincaré ball and the hyperboloid. -/
def hyperboloidEquiv (n : ℕ) : PoincareBall n ≃ Hyperboloid n where
  toFun := toHyperboloid
  invFun := ofHyperboloid
  left_inv := ofHyperboloid_toHyperboloid
  right_inv := toHyperboloid_ofHyperboloid

/-! ### The metric -/

/-- The topology of the metric transported from the hyperboloid is the subspace topology of the
ball in `ℝⁿ`, the topology induced by the inclusion. -/
theorem topology_induced_hyperboloid :
    TopologicalSpace.induced ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) inferInstance =
      (MetricSpace.induced (hyperboloidEquiv n) (hyperboloidEquiv n).injective
        inferInstance).toUniformSpace.toTopologicalSpace := by
  change _ = TopologicalSpace.induced (hyperboloidEquiv n) _
  let tB : TopologicalSpace (PoincareBall n) :=
    TopologicalSpace.induced ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) inferInstance
  let tH : TopologicalSpace (PoincareBall n) :=
    TopologicalSpace.induced (hyperboloidEquiv n) inferInstance
  have hcoe : Continuous[tB, _] ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) :=
    continuous_induced_dom
  have he : Continuous[tH, _] (fun x => ((hyperboloidEquiv n x : Hyperboloid n) : Minkowski n)) :=
    Hyperboloid.continuous_coe.comp continuous_induced_dom
  apply le_antisymm
  · apply continuous_iff_le_induced.mp
    let _ : TopologicalSpace (PoincareBall n) := tB
    refine (Hyperboloid.isEmbedding_coe.continuous_iff (f := ⇑(hyperboloidEquiv n))).mpr ?_
    change Continuous[tB, _] fun x : PoincareBall n =>
      (((1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2),
        (2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) • (x : EuclideanSpace ℝ (Fin n))) :
        Minkowski n)
    have hd : Continuous[tB, _] fun x : PoincareBall n =>
        1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
      (@continuous_const _ _ tB _ (1 : ℝ)).sub (hcoe.norm.pow 2)
    have hne : ∀ x : PoincareBall n, 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≠ 0 :=
      fun x => x.one_sub_norm_sq_pos.ne'
    exact (((@continuous_const _ _ tB _ (1 : ℝ)).add (hcoe.norm.pow 2)).div hd hne).prodMk
      (((@continuous_const _ _ tB _ (2 : ℝ)).div hd hne).smul hcoe)
  · apply continuous_iff_le_induced.mp
    have h : ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) =
        fun x => (1 + ((hyperboloidEquiv n x : Hyperboloid n) : Minkowski n).1)⁻¹ •
          ((hyperboloidEquiv n x : Hyperboloid n) : Minkowski n).2 := by
      funext x
      exact congrArg toEuclidean (ofHyperboloid_toHyperboloid x).symm
    change Continuous[tH, _] ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n))
    rw [h]
    refine Continuous.smul (Continuous.inv₀ ((@continuous_const _ _ tH _ (1 : ℝ)).add
      (continuous_fst.comp he)) fun x => ne_of_gt ?_) (continuous_snd.comp he)
    have := (hyperboloidEquiv n x).one_le_fst
    change (0 : ℝ) < 1 + ((hyperboloidEquiv n x : Hyperboloid n) : Minkowski n).1
    linarith

/-- **The hyperbolic metric on the Poincaré ball**, transported from the hyperboloid by
`toHyperboloid`, with the subspace topology of the ball in `ℝⁿ` (definitionally; it agrees with the
metric topology by `topology_induced_hyperboloid`). It satisfies
`cosh (dist x y) = 1 + 2 ‖x - y‖² / ((1 - ‖x‖²) (1 - ‖y‖²))` (`PoincareBall.cosh_dist`). -/
instance instMetricSpace (n : ℕ) : MetricSpace (PoincareBall n) :=
  @MetricSpace.replaceTopology _
    (TopologicalSpace.induced ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) inferInstance)
    (MetricSpace.induced (hyperboloidEquiv n) (hyperboloidEquiv n).injective inferInstance)
    topology_induced_hyperboloid

theorem dist_toHyperboloid (x y : PoincareBall n) :
    dist x.toHyperboloid y.toHyperboloid = dist x y :=
  rfl

theorem isometry_toHyperboloid : Isometry (toHyperboloid : PoincareBall n → Hyperboloid n) :=
  Isometry.of_dist_eq dist_toHyperboloid

/-- **The Poincaré ball is isometric to the hyperboloid.** -/
def isometryEquivHyperboloid (n : ℕ) : PoincareBall n ≃ᵢ Hyperboloid n where
  toEquiv := hyperboloidEquiv n
  isometry_toFun := isometry_toHyperboloid

@[simp]
theorem isometryEquivHyperboloid_apply (x : PoincareBall n) :
    isometryEquivHyperboloid n x = x.toHyperboloid :=
  rfl

@[simp]
theorem isometryEquivHyperboloid_symm_apply (p : Hyperboloid n) :
    (isometryEquivHyperboloid n).symm p = ofHyperboloid p :=
  rfl

private theorem neg_lorentzForm_toHyperboloid (x y : PoincareBall n) :
    -lorentzForm (x.toHyperboloid : Minkowski n) y.toHyperboloid =
      1 + 2 * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2 /
        ((1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) *
          (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2)) := by
  have hx := x.one_sub_norm_sq_pos
  have hy := y.one_sub_norm_sq_pos
  rw [coe_toHyperboloid, coe_toHyperboloid, lorentzForm_apply, real_inner_smul_left,
    real_inner_smul_right, ← real_inner_self_eq_norm_sq ((x : EuclideanSpace ℝ (Fin n)) - y),
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (y : EuclideanSpace ℝ (Fin n))]
  field_simp
  ring

/-- **Distance in the Poincaré ball.**
`cosh (dist x y) = 1 + 2 ‖x - y‖² / ((1 - ‖x‖²) (1 - ‖y‖²))`. -/
theorem cosh_dist (x y : PoincareBall n) :
    Real.cosh (dist x y) = 1 + 2 * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2 /
      ((1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) *
        (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2)) := by
  rw [← dist_toHyperboloid, Hyperboloid.cosh_dist, neg_lorentzForm_toHyperboloid]

/-- The distance in the Poincaré ball:
`dist x y = arcosh (1 + 2 ‖x - y‖² / ((1 - ‖x‖²) (1 - ‖y‖²)))`. -/
theorem dist_eq (x y : PoincareBall n) :
    dist x y = Real.arcosh (1 + 2 * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2 /
      ((1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) *
        (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2))) := by
  rw [← dist_toHyperboloid, Hyperboloid.dist_eq, neg_lorentzForm_toHyperboloid]

@[simp]
theorem toHyperboloid_origin : (origin n).toHyperboloid = Hyperboloid.origin n := by
  ext1
  simp [coe_toHyperboloid]

/-- **Distance to the centre.** `dist (origin n) x = log ((1 + ‖x‖) / (1 - ‖x‖))`, that is,
`2 artanh ‖x‖`. -/
theorem dist_origin (x : PoincareBall n) :
    dist (origin n) x = Real.log ((1 + ‖(x : EuclideanSpace ℝ (Fin n))‖) /
      (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖)) := by
  set r := ‖(x : EuclideanSpace ℝ (Fin n))‖ with hr
  have hr1 : r < 1 := x.norm_lt_one
  have hr0 : 0 ≤ r := norm_nonneg _
  have hpos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
  have hge : 1 ≤ (1 + r) / (1 - r) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hlog : 0 ≤ Real.log ((1 + r) / (1 - r)) := Real.log_nonneg hge
  have hm : 1 - r ≠ 0 := by linarith
  have hp : 1 + r ≠ 0 := by linarith
  have hsq : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hc : Real.cosh (dist (origin n) x) = Real.cosh (Real.log ((1 + r) / (1 - r))) := by
    rw [cosh_dist, Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, coe_origin, zero_sub, norm_neg,
      norm_zero, ← hr]
    field_simp
    ring
  have h1 := Real.cosh_le_cosh.mp hc.le
  have h2 := Real.cosh_le_cosh.mp hc.ge
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hlog] at h1 h2
  exact le_antisymm h1 h2

/-! ### Topology, properness and geodesics -/

/-- The inclusion into `ℝⁿ` is a topological embedding. -/
theorem isEmbedding_coe : IsEmbedding ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨rfl⟩, coe_injective⟩

theorem continuous_coe : Continuous ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) :=
  isEmbedding_coe.continuous

/-- The Poincaré ball is a proper metric space: closed balls are compact. -/
instance instProperSpace (n : ℕ) : ProperSpace (PoincareBall n) := by
  refine ⟨fun x r => ?_⟩
  have h := (isometryEquivHyperboloid n).symm.image_closedBall
    ((isometryEquivHyperboloid n) x) r
  rw [IsometryEquiv.symm_apply_apply] at h
  rw [← h]
  exact (isCompact_closedBall _ r).image (isometryEquivHyperboloid n).symm.continuous

/-- The Poincaré ball is a geodesic metric space (`Metric.IsGeodesicSpace`). -/
theorem isGeodesicSpace (n : ℕ) : Metric.IsGeodesicSpace (PoincareBall n) := by
  intro x y
  set e := isometryEquivHyperboloid n
  obtain ⟨γ, h0, h1, h⟩ := Hyperboloid.isGeodesicSpace n (e x) (e y)
  have hd : dist (e x) (e y) = dist x y := e.dist_eq x y
  rw [hd] at h1 h
  refine ⟨fun t => e.symm (γ t), ?_, ?_, fun s hs t ht => ?_⟩
  · simp only [h0, IsometryEquiv.symm_apply_apply]
  · simp only [h1, IsometryEquiv.symm_apply_apply]
  · rw [e.symm.dist_eq]
    exact h s hs t ht

end PoincareBall

end MathlibExt.Hyperbolic
