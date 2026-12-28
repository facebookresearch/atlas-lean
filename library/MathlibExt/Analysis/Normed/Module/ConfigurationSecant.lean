/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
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
Along a strictly differentiable curve with nonzero velocity, the direction from
an earlier to a later parameter tends to the unit velocity as both parameters
tend to the same point, and the reverse direction tends to its negative.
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

/-- Scaling a vector by a positive real does not change its normalization
`‖v‖⁻¹ • v`. -/
lemma norm_smul_inv_smul_of_pos (v : E) {c : ℝ} (hc : 0 < c) :
    ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  rw [mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Along a curve `γ` with strict derivative `γ' ≠ 0` at `t`, the unit secant
direction from `γ s` to `γ u` with `s < u` tends to `‖γ'‖⁻¹ • γ'` as `s` and `u`
tend to `t`. -/
lemma tendsto_unitSecant_of_hasStrictDerivAt {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hγ : HasStrictDerivAt γ γ' t) (h0 : γ' ≠ 0) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ unitSecant γ p.1 p.2)
      (nhdsWithin (t, t) {p | p.1 < p.2}) (nhds (‖γ'‖⁻¹ • γ')) := by
  have hlin : Filter.Tendsto
      (fun p : ℝ × ℝ ↦ ‖p.2 - p.1‖⁻¹ * ‖γ p.2 - γ p.1 - (p.2 - p.1) • γ'‖)
      (nhdsWithin (t, t) {p | p.1 < p.2}) (nhds 0) := by
    have h := (hasDerivAtFilter_iff_tendsto.mp hγ).comp
      (continuous_swap.tendsto (t, t))
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Filter.Tendsto (fun p : ℝ × ℝ ↦ (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1))
      (nhdsWithin (t, t) {p | p.1 < p.2}) (nhds γ') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hne : p.2 - p.1 ≠ 0 := (sub_pos.mpr hp).ne'
    rw [show (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1) - γ' =
        (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1 - (p.2 - p.1) • γ') by
      rw [smul_sub _ (γ p.2 - γ p.1), smul_smul, inv_mul_cancel₀ hne, one_smul],
      norm_smul, norm_inv]
  have hcont : ContinuousAt (fun v : E ↦ ‖v‖⁻¹ • v) γ' :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h0)).smul continuousAt_id
  refine (hcont.tendsto.comp hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact norm_smul_inv_smul_of_pos (γ p.2 - γ p.1) (inv_pos.mpr (sub_pos.mpr hp))

/-- Along a curve `γ` with strict derivative `γ' ≠ 0` at `t`, the unit secant
direction from `γ s` to `γ u` with `u < s` tends to `-(‖γ'‖⁻¹ • γ')` as `s` and
`u` tend to `t`. -/
lemma tendsto_unitSecant_of_hasStrictDerivAt_of_gt {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hγ : HasStrictDerivAt γ γ' t) (h0 : γ' ≠ 0) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ unitSecant γ p.1 p.2)
      (nhdsWithin (t, t) {p | p.2 < p.1}) (nhds (-(‖γ'‖⁻¹ • γ'))) := by
  have h := ((tendsto_unitSecant_of_hasStrictDerivAt hγ h0).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Prod.swap
      ((continuous_swap.tendsto (t, t)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := {p : ℝ × ℝ | p.2 < p.1})
        fun p (hp : p.2 < p.1) ↦ show p.swap.1 < p.swap.2 from hp))).neg
  refine h.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [Function.comp, unitSecant_swap γ p.1 p.2]

end ConfigurationSpace
