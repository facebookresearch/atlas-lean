/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Unit secant directions of configurations

For a family of points `x : ι → E` in a real normed space, the unit secant
direction from `x i` to `x j` is the normalization `NormedSpace.normalize`
of the difference `x j - x i`. This module proves that these directions are
antisymmetric in the two indices, have norm one for distinct points, and that
the same holds on the closure of the set of position-and-direction data of
configurations of pairwise distinct points. Consequently no point of that
closure can assign one common unit vector to both orders of two distinct
indices. For points listed in increasing order along an affine line, the
direction from an earlier point to a later one is the unit vector of the line,
and the reverse direction is its negative. Along a strictly differentiable
curve with nonzero velocity, the direction from an earlier to a later parameter
tends to the unit velocity as both parameters tend to the same point, and the
reverse direction tends to its negative.

Finally, give finitely many labels distinct real parameters and place every
label at one point of such a curve, with the unit velocity as the direction
from a label of smaller parameter to one of larger parameter and its negative
in the reverse order. This configuration lies in the closure: it is the limit
of the data of the points of the curve at those parameters, rescaled towards
the common point.
-/

@[expose] public noncomputable section

namespace ConfigurationSpace

open NormedSpace

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit secant direction from the point `x i` to the point `x j`, namely
`NormedSpace.normalize (x j - x i) = ‖x j - x i‖⁻¹ • (x j - x i)`. It is the
zero vector when the two points coincide. -/
def unitSecant (x : ι → E) (i j : ι) : E :=
  normalize (x j - x i)

/-- The unit secant direction from a point to itself is zero. -/
@[simp]
lemma unitSecant_self (x : ι → E) (i : ι) : unitSecant x i i = 0 := by
  simp [unitSecant]

/-- Exchanging the two indices negates the unit secant direction. -/
lemma unitSecant_swap (x : ι → E) (i j : ι) :
    unitSecant x j i = -unitSecant x i j := by
  rw [unitSecant, unitSecant, ← normalize_neg, neg_sub]

/-- The unit secant direction between two distinct points has norm one. -/
lemma norm_unitSecant (x : ι → E) {i j : ι} (h : x i ≠ x j) :
    ‖unitSecant x i j‖ = 1 :=
  norm_normalize (sub_ne_zero.mpr h.symm)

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
an earlier parameter to a later one is `NormedSpace.normalize w`. -/
lemma unitSecant_affine_of_lt (a w : E) (t : ι → ℝ) {i j : ι} (h : t i < t j) :
    unitSecant (fun k ↦ a + t k • w) i j = normalize w := by
  have hdiff : (a + t j • w) - (a + t i • w) = (t j - t i) • w := by
    rw [sub_smul]
    abel
  rw [unitSecant, hdiff, normalize_smul_of_pos (sub_pos.mpr h)]

/-- For points `a + t k • w` on an affine line, the unit secant direction from
a later parameter to an earlier one is `-NormedSpace.normalize w`. -/
lemma unitSecant_affine_of_gt (a w : E) (t : ι → ℝ) {i j : ι} (h : t j < t i) :
    unitSecant (fun k ↦ a + t k • w) i j = -normalize w := by
  rw [unitSecant_swap, unitSecant_affine_of_lt a w t h]

/-- Along a curve `γ` with strict derivative `γ' ≠ 0` at `t`, the unit secant
direction from `γ s` to `γ u` with `s < u` tends to `NormedSpace.normalize γ'`
as `s` and `u` tend to `t`. -/
lemma tendsto_unitSecant_of_hasStrictDerivAt {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hγ : HasStrictDerivAt γ γ' t) (h0 : γ' ≠ 0) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ unitSecant γ p.1 p.2)
      (nhdsWithin (t, t) {p | p.1 < p.2}) (nhds (normalize γ')) := by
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
  have hcont : ContinuousAt (fun v : E ↦ normalize v) γ' :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h0)).smul continuousAt_id
  refine (hcont.tendsto.comp hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact normalize_smul_of_pos (inv_pos.mpr (sub_pos.mpr hp)) (γ p.2 - γ p.1)

/-- Along a curve `γ` with strict derivative `γ' ≠ 0` at `t`, the unit secant
direction from `γ s` to `γ u` with `u < s` tends to `-NormedSpace.normalize γ'`
as `s` and `u` tend to `t`. -/
lemma tendsto_unitSecant_of_hasStrictDerivAt_of_gt {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hγ : HasStrictDerivAt γ γ' t) (h0 : γ' ≠ 0) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ unitSecant γ p.1 p.2)
      (nhdsWithin (t, t) {p | p.2 < p.1}) (nhds (-normalize γ')) := by
  have h := ((tendsto_unitSecant_of_hasStrictDerivAt hγ h0).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Prod.swap
      ((continuous_swap.tendsto (t, t)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := {p : ℝ × ℝ | p.2 < p.1})
        fun p (hp : p.2 < p.1) ↦ show p.swap.1 < p.swap.2 from hp))).neg
  refine h.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [Function.comp, unitSecant_swap γ p.1 p.2]

/-- Let `γ` be a curve with strict derivative `γ' ≠ 0` at `t`, and give finitely
many labels pairwise distinct real parameters `r`. The configuration placing
every label at `γ t`, with direction `NormedSpace.normalize γ'` from a label of
smaller parameter to one of larger parameter and its negative in the reverse
order, lies in the closure of the position-and-direction data of
configurations of pairwise distinct points. It is the limit, as `ε` decreases
to `0`, of the data of the points `γ (t + ε * r k)`. -/
theorem mem_closure_secantImage_of_hasStrictDerivAt [Finite ι] {γ : ℝ → E} {γ' : E}
    {t : ℝ} (hγ : HasStrictDerivAt γ γ' t) (h0 : γ' ≠ 0) {r : ι → ℝ}
    (hr : Function.Injective r) :
    ((fun _ ↦ γ t), fun i j ↦ (SignType.sign (r j - r i) : ℝ) • normalize γ') ∈
      closure (secantImage (ι := ι) (E := E)) := by
  set x : ℝ → ι → E := fun ε k ↦ γ (t + ε * r k) with hx
  have hpar (k : ι) : Filter.Tendsto (fun ε : ℝ ↦ t + ε * r k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds t) := by
    have hc : Continuous (fun ε : ℝ ↦ t + ε * r k) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpair {i j : ι} (h : r i < r j) : Filter.Tendsto
      (fun ε : ℝ ↦ (t + ε * r i, t + ε * r j)) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (t, t) {p | p.1 < p.2}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hpar i).prodMk_nhds (hpar j)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    show t + ε * r i < t + ε * r j
    nlinarith
  have hsec (i j : ι) : Filter.Tendsto (fun ε ↦ unitSecant (x ε) i j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((SignType.sign (r j - r i) : ℝ) • normalize γ')) := by
    rcases lt_trichotomy (r i) (r j) with h | h | h
    · rw [sign_pos (sub_pos.mpr h), SignType.coe_one, one_smul]
      exact (tendsto_unitSecant_of_hasStrictDerivAt hγ h0).comp (hpair h)
    · rw [hr h, sub_self, sign_zero, SignType.coe_zero, zero_smul]
      simp
    · rw [sign_neg (sub_neg.mpr h), SignType.coe_neg, SignType.coe_one, neg_one_smul]
      have h' := ((tendsto_unitSecant_of_hasStrictDerivAt hγ h0).comp (hpair h)).neg
      refine h'.congr fun ε ↦ ?_
      rw [Function.comp_apply, ← unitSecant_swap]
      rfl
  have hlim : Filter.Tendsto (fun ε ↦ secantData (x ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((fun _ ↦ γ t), fun i j ↦ (SignType.sign (r j - r i) : ℝ) • normalize γ')) := by
    refine Filter.Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun k ↦ ?_)
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hsec i j)
    exact hγ.hasDerivAt.continuousAt.tendsto.comp (hpar k)
  refine mem_closure_of_tendsto hlim ?_
  have hne : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ i j, i ≠ j → x ε i ≠ x ε j := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
    have hsign : (SignType.sign (r j - r i) : ℝ) • normalize γ' ≠ 0 := by
      refine smul_ne_zero ?_ ((normalize_eq_zero_iff γ').not.mpr h0)
      rcases (sub_ne_zero.mpr (hr.ne (Ne.symm hij))).lt_or_gt with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    filter_upwards [(hsec i j).eventually (isOpen_ne.mem_nhds hsign)] with ε hε _ heq
    exact hε (by simp [unitSecant, heq])
  filter_upwards [hne] with ε hε
  exact ⟨x ε, fun i j h ↦ by_contra fun hij ↦ hε i j hij h, rfl⟩

end ConfigurationSpace
