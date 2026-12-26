/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.SolidBoundaryWinding
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Boundary extensions into the torus and the solid torus -/
noncomputable section
open Set Metric Topology Function ContinuousMap
open scoped unitInterval

namespace SolidBoundary

local notation "T" => UnitAddCircle

local notation "D" => closedBall (0 : ℂ) 1

local notation "V" => T × D

local notation "B" => T × T

/-- **The compact-open space of strict extensions of fixed boundary data.**
A point is a continuous map from the closed solid torus into the specified target,
whose composite with the boundary parametrization agrees exactly with the prescribed map.
The topology is the subspace topology from the compact-open mapping space.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public abbrev Extensions {Y : Type*} [TopologicalSpace Y] (b : C(B, Y)) :=
  {F : C(V, Y) // F.comp rim = b}

private def clip : C(ℂ, D) := by
  let m (z : ℂ) : ℝ := max 1 ‖z‖
  have pos (z : ℂ) : 0 < m z := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let f (z : ℂ) := (m z)⁻¹ • z
  have h (z) : f z ∈ D := by
    rw [mem_closedBall_zero_iff]; change ‖(m z)⁻¹ • z‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pos z)), inv_mul_le_iff₀
      (pos z), mul_one]
    exact le_max_right ..
  have ct : Continuous m := continuous_const.max continuous_norm
  exact ⟨fun z ↦ ⟨f z, h z⟩, ((ct.inv₀ fun z ↦ (pos z).ne').smul continuous_id).subtype_mk _⟩

private lemma clip_disk (z : D) : clip (z : ℂ) = z := by
  apply Subtype.ext
  change (max 1 ‖(z : ℂ)‖)⁻¹ • (z : ℂ) = z.val
  simp [max_eq_left (mem_closedBall_zero_iff.mp z.2)]

private lemma fill_disk (b : C(B, D)) : Nonempty (Extensions b) := by
  have : TietzeExtension.{0, 0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  have : TietzeExtension.{0, 0} D :=
    TietzeExtension.of_retract (.subtypeVal _) clip (ContinuousMap.ext clip_disk)
  obtain ⟨F, hF⟩ := b.exists_extension rim_closedEmbedding
  exact ⟨⟨F, hF⟩⟩

/-- **Extension into the boundary torus tests both meridional windings.**
A map of the two-torus to the two-torus extends to a torus-valued map on the solid
torus exactly when the meridional winding vanishes in each output circle.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem torus_iff (b : C(B, B)) (x : T) : Nonempty (Extensions b) ↔
    meridian (ContinuousMap.fst.comp b) x = 0 ∧ meridian (ContinuousMap.snd.comp b) x = 0 := by
  constructor
  · rintro ⟨⟨F, rfl⟩⟩
    exact ⟨(circle_iff _ x).mp ⟨ContinuousMap.fst.comp F, rfl⟩,
      (circle_iff _ x).mp ⟨ContinuousMap.snd.comp F, rfl⟩⟩
  · rintro ⟨hc, hd⟩; obtain ⟨F, hF⟩ := (circle_iff _ x).mpr hc
    obtain ⟨G, hG⟩ := (circle_iff _ x).mpr hd
    exact ⟨⟨F.prodMk G, ContinuousMap.ext fun z ↦ Prod.ext (DFunLike.congr_fun hF z)
      (DFunLike.congr_fun hG z)⟩⟩

/-- **Extension into the solid torus tests only the longitudinal output.**
A map prescribed on the boundary with values in a solid torus extends over the solid
torus precisely when its circle component has zero meridional winding. The disk
component imposes no condition, including when all its boundary values lie on the rim.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem solid_iff (b : C(B, V)) (x : T) : Nonempty (Extensions b) ↔
    meridian (ContinuousMap.fst.comp b) x = 0 := by
  constructor
  · rintro ⟨⟨F, rfl⟩⟩; exact (circle_iff _ x).mp ⟨ContinuousMap.fst.comp F, rfl⟩
  · intro h; obtain ⟨F, hF⟩ := (circle_iff _ x).mpr h
    obtain ⟨⟨G, hG⟩⟩ := fill_disk (ContinuousMap.snd.comp b)
    exact ⟨⟨F.prodMk G, ContinuousMap.ext fun z ↦ Prod.ext (DFunLike.congr_fun hF z)
      (DFunLike.congr_fun hG z)⟩⟩

/-- **The closed solid torus does not retract onto its boundary torus.**
There is no continuous map to the subspace where the disk coordinate has norm one
that fixes every point of that subspace.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem no_retract : ¬ ∃ r : C(V,{z : V | ‖(z.2 : ℂ)‖ = 1}),
    ∀ z : {z : V | ‖(z.2 : ℂ)‖ = 1}, r z.val = z := by
  rw [← rim_range]; rintro ⟨r, hr⟩
  let e := rim_closedEmbedding.isEmbedding.toHomeomorph
  let F := e.symm.toContinuousMap.comp r
  have left : F.comp rim = ContinuousMap.id B := by
    apply ContinuousMap.ext; intro z
    exact (congrArg e.symm (hr (e z))).trans (e.symm_apply_apply z)
  exact one_ne_zero ((meridian_snd (0 : T)).symm.trans ((torus_iff _ 0).mp ⟨⟨F, left⟩⟩).2)

end SolidBoundary
end
