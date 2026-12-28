/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Unit secant directions of configurations

For a family of points `x : ι → E` in a real normed space, the unit secant
direction from `x i` to `x j` is the normalized difference `x j - x i`. This
module proves that these directions are antisymmetric in the two indices, have
norm one for distinct points, and that the same holds on the closure of the
set of position-and-direction data of configurations of pairwise distinct
points. Consequently no point of that closure can assign one common unit
vector to both orders of two distinct indices. For points listed in increasing
order along an affine line, the direction from an earlier point to a later one
is the unit vector of the line, and the reverse direction is its negative.
-/

@[expose] public noncomputable section

namespace ConfigurationSpace

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit secant direction from the point `x i` to the point `x j`, namely
`‖x j - x i‖⁻¹ • (x j - x i)`. It is the zero vector when the two points
coincide. -/
def unitSecant (x : ι → E) (i j : ι) : E :=
  ‖x j - x i‖⁻¹ • (x j - x i)

/-- Exchanging the two indices negates the unit secant direction. -/
lemma unitSecant_swap (x : ι → E) (i j : ι) :
    unitSecant x j i = -unitSecant x i j := by
  rw [unitSecant, unitSecant, ← neg_sub (x j) (x i), norm_neg, smul_neg]

/-- The unit secant direction between two distinct points has norm one. -/
lemma norm_unitSecant (x : ι → E) {i j : ι} (h : x i ≠ x j) :
    ‖unitSecant x i j‖ = 1 := by
  have hne : ‖x j - x i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [unitSecant, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]

/-- The positions of a family of points together with all its unit secant
directions. -/
def secantData (x : ι → E) : (ι → E) × (ι → ι → E) :=
  (x, unitSecant x)

/-- The position-and-direction data of all families of pairwise distinct
points. -/
def secantImage : Set ((ι → E) × (ι → ι → E)) :=
  secantData '' {x | Function.Injective x}

/-- Every point in the closure of the position-and-direction data of
configurations has antisymmetric direction coordinates. -/
lemma antisymm_of_mem_closure {p : (ι → E) × (ι → ι → E)}
    (hp : p ∈ closure (secantImage (ι := ι) (E := E))) (i j : ι) :
    p.2 j i = -p.2 i j := by
  have hclosed : IsClosed {q : (ι → E) × (ι → ι → E) | q.2 j i = -q.2 i j} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hclosed hp
  rintro _ ⟨x, -, rfl⟩
  exact unitSecant_swap x i j

/-- In the closure of the position-and-direction data of configurations, the
direction coordinate of two distinct indices is a unit vector. -/
lemma norm_eq_one_of_mem_closure {p : (ι → E) × (ι → ι → E)}
    (hp : p ∈ closure (secantImage (ι := ι) (E := E))) {i j : ι} (hij : i ≠ j) :
    ‖p.2 i j‖ = 1 := by
  have hclosed : IsClosed {q : (ι → E) × (ι → ι → E) | ‖q.2 i j‖ = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hclosed hp
  rintro _ ⟨x, hx, rfl⟩
  exact norm_unitSecant x (hx.ne hij)

/-- No point in the closure of the position-and-direction data of
configurations assigns the same vector to both orders of two distinct
indices. -/
lemma not_eq_and_eq_of_mem_closure {p : (ι → E) × (ι → ι → E)}
    (hp : p ∈ closure (secantImage (ι := ι) (E := E))) {i j : ι} (hij : i ≠ j)
    (v : E) : ¬ (p.2 i j = v ∧ p.2 j i = v) := by
  rintro ⟨h₁, h₂⟩
  have hanti := antisymm_of_mem_closure hp i j
  rw [h₁, h₂] at hanti
  have hv : v = 0 := by
    have h2v : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hanti]
      exact neg_add_cancel v
    exact (smul_eq_zero.mp h2v).resolve_left two_ne_zero
  have hnorm := norm_eq_one_of_mem_closure hp hij
  rw [h₁, hv, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- For points `a + t k • w` on an affine line, the unit secant direction from
an earlier parameter to a later one is `‖w‖⁻¹ • w`. -/
lemma unitSecant_affine_of_lt (a w : E) (t : ι → ℝ) {i j : ι} (h : t i < t j) :
    unitSecant (fun k ↦ a + t k • w) i j = ‖w‖⁻¹ • w := by
  have hpos : 0 < t j - t i := sub_pos.mpr h
  have hdiff : (a + t j • w) - (a + t i • w) = (t j - t i) • w := by
    rw [sub_smul]
    abel
  rw [unitSecant, hdiff, norm_smul, Real.norm_of_nonneg hpos.le, smul_smul, mul_inv,
    mul_comm (t j - t i)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- For points `a + t k • w` on an affine line, the unit secant direction from
a later parameter to an earlier one is `-(‖w‖⁻¹ • w)`. -/
lemma unitSecant_affine_of_gt (a w : E) (t : ι → ℝ) {i j : ι} (h : t j < t i) :
    unitSecant (fun k ↦ a + t k • w) i j = -(‖w‖⁻¹ • w) := by
  rw [unitSecant_swap, unitSecant_affine_of_lt a w t h]

end ConfigurationSpace
