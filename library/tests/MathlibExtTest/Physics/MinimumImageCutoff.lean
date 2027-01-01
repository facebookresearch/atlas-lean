/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.MinimumImageCutoff
public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Tests for the cut-off restriction of the minimum image convention

The `1 × 2` rectangular lattice in the plane has first minimum `1`; at cut-off radius
`2 / 5 < 1 / 2`, at most one periodic image lies in the ball, and any such image is
strictly the nearest. The general-lattice case also establishes positivity, attainment,
and the relative radius bound. With both particles at the origin, the zero image is
the only image in the cut-off ball, and the unit generator is strictly farther away
at distance `1 > 2 / 5`.
-/

namespace MathlibExtTest.Physics.MinimumImageCutoff

local notation "Λ₂" => Submodule.span ℤ (Set.range (fun i : Fin 2 =>
  WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i))))

/-- The edge lengths `![1, 2]` are positive. -/
private theorem edge_pos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> simp

/-- The range of `![1, 2]` is `{1, 2}`. -/
private theorem edge_range : Set.range (![1, 2] : Fin 2 → ℝ) = {1, 2} := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- The least edge length of `![1, 2]` is `1`. -/
private theorem edge_sInf : sInf (Set.range (![1, 2] : Fin 2 → ℝ)) = 1 := by
  rw [edge_range, csInf_pair]
  exact min_eq_left (by norm_num)

/-- The first minimum of the `1 × 2` rectangular lattice is `1`. -/
public theorem firstMinimum_two_one_two :
    ZLattice.firstMinimum (Submodule.span ℤ (Set.range (fun i : Fin 2 =>
      WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i))))) = 1 := by
  have hmain := (MathlibExt.Physics.minimumImage_cutoffRestriction 2 (by norm_num)).2
    ![1, 2] edge_pos
  obtain ⟨heq, _⟩ := hmain
  rw [edge_sInf] at heq
  exact heq

/-- At most one image of the `1 × 2` lattice lies within `2 / 5` of `x`. -/
public theorem unique_image_two_one_two (x y : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2))
    (hv : v ∈ Submodule.span ℤ (Set.range (fun i : Fin 2 =>
      WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i)))))
    (w : EuclideanSpace ℝ (Fin 2))
    (hw : w ∈ Submodule.span ℤ (Set.range (fun i : Fin 2 =>
      WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i)))))
    (h1 : dist x (y + v) ≤ 2 / 5) (h2 : dist x (y + w) ≤ 2 / 5) : v = w := by
  have hmain := (MathlibExt.Physics.minimumImage_cutoffRestriction 2 (by norm_num)).2
    ![1, 2] edge_pos
  obtain ⟨_, hcut⟩ := hmain
  have hrc : (2 / 5 : ℝ) < sInf (Set.range (![1, 2] : Fin 2 → ℝ)) / 2 := by
    rw [edge_sInf]
    norm_num
  have h := hcut (2 / 5) (by norm_num) hrc
  exact (h x y).1 v hv w hw h1 h2

/-- An image of the `1 × 2` lattice within `2 / 5` of `x` is strictly the nearest. -/
public theorem strict_image_two_one_two (x y : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2))
    (hv : v ∈ Submodule.span ℤ (Set.range (fun i : Fin 2 =>
      WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i)))))
    (h1 : dist x (y + v) ≤ 2 / 5)
    (w : EuclideanSpace ℝ (Fin 2))
    (hw : w ∈ Submodule.span ℤ (Set.range (fun i : Fin 2 =>
      WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i)))))
    (hne : w ≠ v) : dist x (y + v) < dist x (y + w) := by
  have hmain := (MathlibExt.Physics.minimumImage_cutoffRestriction 2 (by norm_num)).2
    ![1, 2] edge_pos
  obtain ⟨_, hcut⟩ := hmain
  have hrc : (2 / 5 : ℝ) < sInf (Set.range (![1, 2] : Fin 2 → ℝ)) / 2 := by
    rw [edge_sInf]
    norm_num
  have h := hcut (2 / 5) (by norm_num) hrc
  exact (h x y).2 v hv h1 w hw hne

/-- The coordinate basis scaled by the positive edge lengths `![1, 2]`. -/
private noncomputable def box_basis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (PiLp.basisFun 2 ℝ (Fin 2)).isUnitSMul
    (w := (![1, 2] : Fin 2 → ℝ)) (fun i => (ne_of_gt (edge_pos i)).isUnit)

/-- The scaled basis consists of the rectangular generators. -/
private theorem box_basis_apply (i : Fin 2) : box_basis i =
    WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i)) := by
  ext j
  simp only [box_basis, Module.Basis.isUnitSMul_apply, PiLp.basisFun_apply,
    PiLp.smul_apply, PiLp.single_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private instance box_discrete : DiscreteTopology Λ₂ := by
  have hb : ⇑box_basis = fun i : Fin 2 =>
      WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i)) := funext box_basis_apply
  rw [← hb]
  infer_instance

private instance box_full : IsZLattice ℝ Λ₂ := by
  have hb : ⇑box_basis = fun i : Fin 2 =>
      WithLp.toLp 2 (Pi.single i ((![1, 2] : Fin 2 → ℝ) i)) := funext box_basis_apply
  refine ⟨?_⟩
  rw [← hb]
  exact ZSpan.span_top box_basis

/-- The general-lattice case gives positivity, attainment and relative radius below `1 / 2`
for the `1 × 2` lattice with cut-off `2 / 5`. -/
public theorem lattice_two_one_two :
    0 < ZLattice.firstMinimum Λ₂ ∧
    (∃ v ∈ Λ₂, v ≠ 0 ∧ ‖v‖ = ZLattice.firstMinimum Λ₂) ∧
    (2 / 5 : ℝ) / 1 < 1 / 2 := by
  have hmain := (MathlibExt.Physics.minimumImage_cutoffRestriction 2 (by norm_num)).1 Λ₂
  have hrc : (2 / 5 : ℝ) < ZLattice.firstMinimum Λ₂ / 2 := by
    rw [firstMinimum_two_one_two]
    norm_num
  obtain ⟨hdiv, _⟩ := hmain.2.2 (2 / 5) (by norm_num) hrc
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  simpa only [firstMinimum_two_one_two] using hdiv

/-- With both particles at the origin, the general-lattice case selects the zero image;
the unit generator is strictly farther away and lies beyond the cut-off `2 / 5`. -/
public theorem zero_image_two_one_two :
    (∀ w ∈ Λ₂, dist (0 : EuclideanSpace ℝ (Fin 2)) (0 + w) ≤ 2 / 5 → w = 0) ∧
    dist (0 : EuclideanSpace ℝ (Fin 2)) (0 + 0) <
      dist (0 : EuclideanSpace ℝ (Fin 2)) (0 + WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))) ∧
    (2 / 5 : ℝ) <
      dist (0 : EuclideanSpace ℝ (Fin 2)) (0 + WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))) := by
  have hmain := (MathlibExt.Physics.minimumImage_cutoffRestriction 2 (by norm_num)).1 Λ₂
  have hrc : (2 / 5 : ℝ) < ZLattice.firstMinimum Λ₂ / 2 := by
    rw [firstMinimum_two_one_two]
    norm_num
  obtain ⟨_, hcut⟩ := hmain.2.2 (2 / 5) (by norm_num) hrc
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))
  have hg : g ∈ Λ₂ := by
    simpa [g] using (Submodule.subset_span (Set.mem_range_self (0 : Fin 2)) :
      WithLp.toLp 2 (Pi.single (0 : Fin 2) ((![1, 2] : Fin 2 → ℝ) 0)) ∈ Λ₂)
  have hnorm : ‖g‖ = 1 := by
    change ‖(PiLp.single 2 (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [PiLp.norm_single]
    norm_num
  have hne : g ≠ 0 := by
    intro heq
    rw [heq, norm_zero] at hnorm
    norm_num at hnorm
  have hzero : dist (0 : EuclideanSpace ℝ (Fin 2)) (0 + 0) ≤ (2 / 5 : ℝ) := by
    norm_num
  refine ⟨?_, (hcut 0 0).2 0 (Submodule.zero_mem _) hzero g hg hne, ?_⟩
  · intro w hw hdist
    exact (hcut 0 0).1 w hw 0 (Submodule.zero_mem _) hdist hzero
  · change (2 / 5 : ℝ) < dist 0 (0 + g)
    rw [zero_add, dist_zero_left, hnorm]
    norm_num

end MathlibExtTest.Physics.MinimumImageCutoff
