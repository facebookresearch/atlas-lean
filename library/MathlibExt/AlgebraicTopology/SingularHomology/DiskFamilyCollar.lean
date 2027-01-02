/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DiskFamilyGluing
public import MathlibExt.Topology.Category.TopCat.OrderedTwoSetCover
public import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-! # An open neighbourhood deformation retracting onto the base in a family of attached disks -/

public noncomputable section
open Set Metric Topology Function
open scoped unitInterval ContinuousMap
namespace DiskFamily.Glued
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "B" => ball (0 : V) 1
variable {J Y : Type} [TopologicalSpace Y] (f : J → C(S, Y))

private def stretch (r : ℝ) := (max r (1 / 2))⁻¹
private lemma stretch_le (r : ℝ) : stretch r * r ≤ 1 := by
  have h : 0 < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  rw [stretch, inv_mul_eq_div, div_le_one h]; exact le_max_left _ _

private def move (z : D) (t : I) : D :=
  ⟨(1 - t.val + t.val * stretch ‖z.val‖) • z.val, by
    have hn := mem_closedBall_zero_iff.mp z.prop
    have ht := t.prop.1; have hT := t.prop.2
    have hs : 0 ≤ stretch ‖z.val‖ := by unfold stretch; positivity
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 1 - t.val + t.val * stretch ‖z.val‖)]
    nlinarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hT),
      mul_le_mul_of_nonneg_left (stretch_le ‖z.val‖) ht]⟩

private lemma move_cont : Continuous (fun x : D × I ↦ move x.1 x.2) := by
  apply Continuous.subtype_mk; unfold stretch
  have hn (x : D × I) : max ‖x.1.val‖ (1 / 2 : ℝ) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _))
  fun_prop (disch := exact hn)

private lemma move_zero (z : D) : move z 0 = z := by apply Subtype.ext; simp [move]
private lemma move_boundary (z : S) (t : I) : move (boundary z) t = boundary z := by
  apply Subtype.ext; change (1 - t.val + t.val * stretch ‖z.val‖) • z.val = z.val
  rw [mem_sphere_zero_iff_norm.mp z.prop]; norm_num [stretch]

private lemma move_norm (z : D) (t : I) : ‖z.val‖ ≤ ‖(move z t).val‖ := by
  have hn := mem_closedBall_zero_iff.mp z.prop
  have hp : 0 < max ‖z.val‖ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs : 1 ≤ stretch ‖z.val‖ := by rw [stretch, one_le_inv₀ hp]; exact max_le hn (by norm_num)
  have ht := t.prop.1; have ht' := t.prop.2
  have c : 1 ≤ 1 - t.val + t.val * stretch ‖z.val‖ := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hs)]
  change _ ≤ ‖(1 - t.val + t.val * stretch ‖z.val‖) • z.val‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact le_mul_of_one_le_left (norm_nonneg _) c

private lemma move_one (z : D) (h : 1 / 2 < ‖z.val‖) : ‖(move z 1).val‖ = 1 := by
  have hz : 0 < ‖z.val‖ := lt_trans (by norm_num) h
  change ‖(1 - (1 : ℝ) + 1 * stretch ‖z.val‖) • z.val‖ = 1
  rw [stretch, max_eq_left h.le]; simp [norm_smul, hz.ne']

def radius : C(Glued f, ℝ) := desc f (.const _ 1)
  (fun _ ↦ ⟨fun z ↦ ‖z.val‖, continuous_subtype_val.norm⟩)
  (fun _ z ↦ mem_sphere_zero_iff_norm.mp z.prop)

lemma radius_base (y : Y) : radius f (base y) = 1 := desc_base ..
lemma radius_param (j : J) (z : D) : radius f (param f j z) = ‖z.val‖ := desc_param ..
lemma radius_inside (j : J) (z : B) : radius f (inside j z) = ‖z.val‖ := by
  rw [← param_inside f j z, radius_param]

private def basePaths : C(Y, C(I, Glued f)) :=
  (⟨fun z : Y × I ↦ base z.1, (continuous_base f).comp continuous_fst⟩ : C(Y × I, Glued f)).curry
private def tilePaths (j : J) : C(D, C(I, Glued f)) :=
  (⟨fun z : D × I ↦ param f j (move z.1 z.2), (continuous_param f j).comp move_cont⟩ :
    C(D × I, Glued f)).curry
private def paths : C(Glued f, C(I, Glued f)) := desc f (basePaths f) (tilePaths f) (by
  intro j z; ext t; change param f j (move (boundary z) t) = base (f j z)
  rw [move_boundary, param_boundary])
private lemma paths_base (y : Y) (t : I) : paths f (base y) t = base y := by
  unfold paths; rw [desc_base]; rfl
private lemma paths_param (j : J) (z : D) (t : I) :
    paths f (param f j z) t = param f j (move z t) := by
  unfold paths; rw [desc_param]; rfl
private lemma paths_zero (x : Glued f) : paths f x 0 = x := by
  rcases reps f x with ⟨y, rfl⟩ | ⟨j, z, rfl⟩
  · rw [paths_base]
  · rw [paths_param, move_zero]

abbrev collar := {x : Glued f // (1 : ℝ) / 2 < radius f x}

@[expose]
def baseToCollar : C(Y, collar f) := by
  have h (y : Y) : (1 : ℝ) / 2 < radius f (base y) := by rw [radius_base]; norm_num
  exact ⟨fun y ↦ ⟨base y, h y⟩, (continuous_base f).subtype_mk h⟩

private lemma collar_stays (x : collar f) (t : I) : 1 / 2 < radius f (paths f x.val t) := by
  obtain ⟨x, hx⟩ := x; rcases reps f x with ⟨y, rfl⟩ | ⟨j, z, rfl⟩
  · simpa only [paths_base] using hx
  · rw [paths_param, radius_param]; rw [radius_param] at hx; exact hx.trans_le (move_norm z t)

private lemma reaches (x : collar f) : ∃ y : Y, base y = paths f x.val 1 := by
  obtain ⟨x, hx⟩ := x; rcases reps f x with ⟨y, rfl⟩ | ⟨j, z, rfl⟩
  · exact ⟨_, (paths_base ..).symm⟩
  · rw [paths_param]; rw [radius_param] at hx
    let u : S := ⟨(move z 1).val, mem_sphere_zero_iff_norm.mpr (move_one z hx)⟩
    exact ⟨_, (param_boundary f j u).symm⟩

private def backToBase : C(collar f, Y) := by
  let a (x : collar f) := (reaches f x).choose
  refine ⟨a, (base_closedEmbedding f).isEmbedding.continuous_iff.mpr ?_⟩
  have e (x : collar f) : base (a x) = paths f x.val 1 := (reaches f x).choose_spec
  change Continuous (fun x : collar f ↦ base (a x))
  simp_rw [e]
  exact (continuous_eval_const _).comp ((paths f).continuous.comp continuous_subtype_val)

private lemma back_read (x : collar f) : base (backToBase f x) = paths f x.val 1 :=
  (reaches f x).choose_spec

def collarEquiv : Y ≃ₕ collar f where
  toFun := baseToCollar f
  invFun := backToBase f
  left_inv := by
    have e : (backToBase f).comp (baseToCollar f) = ContinuousMap.id Y := by
      ext y; apply Glued.base.inj (f := f); exact (back_read f _).trans (paths_base f y 1)
    rw [e]
  right_inv := by
    apply Nonempty.intro; apply ContinuousMap.Homotopy.symm
    exact { toFun := fun z ↦ ⟨paths f z.2.val z.1, collar_stays f z.2 z.1⟩
            continuous_toFun := (continuous_eval.comp (((paths f).continuous.comp
              (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)).subtype_mk _
            map_zero_left := fun x ↦ Subtype.ext (paths_zero f x.val)
            map_one_left := fun x ↦ Subtype.ext (back_read f x).symm }

lemma collarEquiv_toFun : (collarEquiv f).toFun = baseToCollar f := by rfl

end DiskFamily.Glued
