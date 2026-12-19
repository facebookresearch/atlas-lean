/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.Cofibration
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The disk-cylinder deformation retraction

Projection from height two retracts the cylinder onto its bottom and side. This yields the
homotopy extension property for the boundary of a closed unit ball. The construction uses the
norm, not an inner product or a finite-dimensionality assumption.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  p. 14 (gluing extension data) and proof of Proposition 0.16, p. 15 (the disk-cylinder step).
  Page numbers here are those of that edition.
-/

@[expose] public section

open Metric Set ContinuousMap
open scoped unitInterval

universe u v

namespace Metric.UnitBallCylinder

variable {E : Type u} [NormedAddCommGroup E]

local notation "D" => Subtype (Membership.mem (closedBall (0 : E) 1))
local notation "S" => (Set.ofPred fun z : D ↦ ‖Subtype.val z‖ = 1)
local notation "B" => (Set.ofPred fun p : I × D ↦ Prod.fst p = 0 ∨ Prod.snd p ∈ S)

private noncomputable def scale (p : I × D) : ℝ := max (1 - (p.1 : ℝ) / 2) ‖p.2.val‖

private theorem scale_pos (p : I × D) : 0 < scale p :=
  lt_of_lt_of_le (by linarith [p.1.2.2] : 0 < 1 - (p.1 : ℝ) / 2) (le_max_left _ _)

private theorem scale_le_one (p : I × D) : scale p ≤ 1 :=
  max_le (by linarith [p.1.2.1]) (mem_closedBall_zero_iff.mp p.2.2)

private theorem continuous_scale : Continuous (scale (E := E)) := by unfold scale; fun_prop

variable [NormedSpace ℝ E]

private noncomputable def project : C(I × D, I × D) where
  toFun p := (⟨2 - (2 - (p.1 : ℝ)) / scale p, by
    constructor
    · apply sub_nonneg.mpr; apply (div_le_iff₀ (scale_pos p)).mpr
      linarith [show 1 - (p.1 : ℝ) / 2 ≤ scale p from le_max_left _ _]
    · have h : 1 ≤ (2 - (p.1 : ℝ)) / scale p := (le_div_iff₀ (scale_pos p)).mpr
        (by linarith [p.1.2.2, scale_le_one p])
      linarith⟩,
    ⟨(scale p)⁻¹ • p.2.val, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (scale_pos _)), ← div_eq_inv_mul, div_le_one (scale_pos _)]
      exact le_max_right _ _⟩)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.sub ((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).div continuous_scale (fun p ↦ (scale_pos p).ne'))
    · apply Continuous.subtype_mk
      exact (continuous_scale.inv₀ (fun p ↦ (scale_pos p).ne')).smul
        (continuous_subtype_val.comp continuous_snd)

private theorem project_mem (p : I × D) : project p ∈ B := by
  by_cases h : ‖p.2.val‖ ≤ 1 - (p.1 : ℝ) / 2
  · left; apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / scale p = 0
    have he : scale p = 1 - (p.1 : ℝ) / 2 := max_eq_left h
    have ep := scale_pos p
    rw [he] at ep ⊢
    apply sub_eq_zero.mpr
    apply Eq.symm
    exact (div_eq_iff ep.ne').mpr (by ring)
  · right
    have he : scale p = ‖p.2.val‖ := max_eq_right (le_of_not_ge h)
    change ‖(scale p)⁻¹ • p.2.val‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scale_pos p)), ← he]
    exact inv_mul_cancel₀ (scale_pos p).ne'

private theorem project_fixed (p : I × D) (h : p ∈ B) : project p = p := by
  have he : scale p = 1 := by
    rcases h with h | h
    · simp [scale, h, max_eq_left (mem_closedBall_zero_iff.mp p.2.2)]
    · change ‖p.2.val‖ = 1 at h
      rw [scale, h]; exact max_eq_right (by linarith [p.1.2.1])
  apply Prod.ext <;> apply Subtype.ext <;> simp [project, he]

-- Disk coordinate of the cylinder projection, also used for attaching neighborhoods.
@[no_expose] noncomputable def radialPath : C(I × D, D) := ContinuousMap.snd.comp project

lemma radialPath_zero (z : D) : radialPath (0, z) = z :=
  congrArg Prod.snd (project_fixed (0, z) (Or.inl rfl))

lemma radialPath_boundary (t : I) (z : D) (hz : ‖z.val‖ = 1) : radialPath (t, z) = z :=
  congrArg Prod.snd (project_fixed (t, z) (Or.inr hz))

lemma norm_radialPath (t : I) (z : D) :
    ‖(radialPath (t, z)).val‖ = ‖z.val‖ / max (1 - (t : ℝ) / 2) ‖z.val‖ := by
  change ‖(scale (t, z))⁻¹ • z.val‖ = ‖z.val‖ / scale (t, z)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (scale_pos _), div_eq_inv_mul]

variable (E)

/-- **Deforming the disk cylinder onto its bottom and side.** Let $D$ be the closed unit ball
of a real normed vector space, $S$ its unit sphere, and
$B=(\{0\}\times D)\cup([0,1]\times S)$. There is a continuous map $r:[0,1]\times D\to B$
whose restriction to $B$ is the identity, and the identity of the cylinder is homotopic to the
inclusion composed with $r$ through maps fixing $B$ pointwise.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, proof of Proposition 0.16, p. 15 (finite-dimensional disks).
The extension to the closed unit ball of an arbitrary real normed space is derived here. -/
theorem exists_deformationRetraction :
    ∃ r : C(I × D, B), Function.LeftInverse r Subtype.val ∧
      (ContinuousMap.id (I × D)).HomotopicRel ((subtypeVal B).comp r) B := by
  let r : C(I × D, B) := ⟨fun p ↦ ⟨project p, project_mem p⟩,
    project.continuous.subtype_mk _⟩
  let seg (t : I) (z w : D) : D := ⟨AffineMap.lineMap z.val w.val (t : ℝ),
    (convex_closedBall (0 : E) 1).lineMap_mem z.2 w.2 t.2⟩
  refine ⟨r, fun b ↦ Subtype.ext (project_fixed b.val b.2), ⟨{
    toFun := fun p ↦ (Set.Icc.convexComb p.2.1 (project p.2).1 p.1, seg p.1 p.2.2 (project p.2).2)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · apply Continuous.prodMk
    · exact Set.Icc.continuous_convexComb_prod.comp (continuous_snd.fst.prodMk
        (((project.continuous.comp continuous_snd).fst).prodMk continuous_fst))
    · apply Continuous.subtype_mk
      simp only [AffineMap.lineMap_apply_module]; fun_prop
  · intro z; apply Prod.ext; · simp
    apply Subtype.ext; simp [seg]
  · intro z; apply Prod.ext; · simp [r]
    apply Subtype.ext; simp [r, seg]
  · intro t z hz
    change (Set.Icc.convexComb z.1 (project z).1 t, seg t z.2 (project z).2) = z
    rw [project_fixed z hz]; apply Prod.ext; · simp
    apply Subtype.ext; simp [seg]

/-- **Homotopy extension for the boundary sphere of the ball.** In a real normed vector space,
the unit sphere, regarded as a subspace of the closed unit ball, has the homotopy extension
property: homotopies on the sphere starting at the restriction of a map on the ball extend to
homotopies of that map on the ball, for any target space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 14 and proof of Proposition 0.16, p. 15 (disk pairs).
The extension to the closed unit ball of an arbitrary real normed space is derived here. -/
theorem sphere_hasHomotopyExtensionProperty : Set.HasHomotopyExtensionProperty.{u, v} S := by
  classical
  intro Y _ f h h₀
  obtain ⟨r, hr, _⟩ := exists_deformationRetraction E
  let g (b : B) := if hs : b.val.2 ∈ S then h (b.val.1, ⟨b.val.2, hs⟩) else f b.val.2
  have gb (z : D) : g ⟨(0, z), Or.inl rfl⟩ = f z := by
    dsimp only [g]; split <;> first | exact h₀ _ | rfl
  have gs (t : I) (z : S) : g ⟨(t, z.val), Or.inr z.property⟩ = h (t, z) := by
    dsimp only [g]; split
    · rfl
    · rename_i hn; exact (hn z.2).elim
  let bot : Set B := {b | b.val.1 = 0}
  let side : Set B := {b | b.val.2 ∈ S}
  have hb : IsClosed bot :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hs : IsClosed side := isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp
    (continuous_snd.comp continuous_subtype_val))) continuous_const
  have hcover : bot ∪ side = univ := eq_univ_of_forall fun b ↦ b.2
  have hgc : Continuous g := by
    rw [← continuousOn_univ, ← hcover]
    apply ContinuousOn.union_of_isClosed _ _ hb hs
    · apply (f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      intro b hbot; rcases b with ⟨⟨t, z⟩, hp⟩; change t = 0 at hbot; subst t; exact gb z
    · apply continuousOn_iff_continuous_domRestrict.mpr
      let k : C(side, I × S) := ⟨fun b ↦ (b.val.val.1, ⟨b.val.val.2, b.property⟩), by fun_prop⟩
      exact (h.continuous.comp k.continuous).congr (fun b ↦ (gs _ ⟨_, b.2⟩).symm)
  refine ⟨⟨g ∘ r, hgc.comp r.continuous⟩, ?_, ?_⟩
  · intro z; exact (congrArg g (hr ⟨(0, z), Or.inl rfl⟩)).trans (gb z)
  · intro t z; exact (congrArg g (hr ⟨(t, z.val), Or.inr z.2⟩)).trans (gs t z)

end Metric.UnitBallCylinder
