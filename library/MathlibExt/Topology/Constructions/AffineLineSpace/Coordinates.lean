/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.AffineLineSpace.Normals
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Geometry.Euclidean.Projection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Natural topology on the space of affine plane lines
-/

public noncomputable section
open Set Metric Complex Function
namespace Topology.AffineLineSpace
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}

@[instance_reducible]
def lineTopology : TopologicalSpace Lines := .coinduced normalLine inferInstance
attribute [local instance] lineTopology

lemma normal_quotient : IsQuotientMap normalLine := ⟨⟨rfl⟩, onto_lines⟩

private def raw (p : Circle × ℝ) : Circle × ℂ := (p.1 ^ 2, (p.2:ℂ) * p.1)
private lemma raw_cont : Continuous raw := by unfold raw; fun_prop
private lemma factors : FactorsThrough raw normalLine := by
  rintro ⟨u, t⟩ ⟨v, s⟩ h; rcases (same_line ..).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simp [raw]

def marking : Lines → Circle × ℂ := Function.extend normalLine raw (fun _ => (1, 0))
lemma marking_read (u : Circle) (t : ℝ) : marking (normalLine (u, t)) = (u ^ 2, (t : ℂ) * u) :=
  factors.extend_apply _ _

private lemma mark_inj : Injective marking := by
  intro A B; obtain ⟨⟨u, t⟩, rfl⟩ := onto_lines A; obtain ⟨⟨v, s⟩, rfl⟩ := onto_lines B
  rw [marking_read, marking_read]; intro e
  have h1 : (u : ℂ) ^ 2 = (v : ℂ) ^ 2 := congrArg (fun p : Circle × ℂ => (p.1:ℂ)) e
  have h2 : (t : ℂ) * u = (s:ℂ) * v := congrArg Prod.snd e
  apply (same_line ..).mpr; rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
  · obtain rfl : v = u := Subtype.ext h.symm
    exact Or.inl ⟨rfl, Complex.ofReal_injective (mul_right_cancel₀ (Circle.coe_ne_zero _) h2.symm)⟩
  · obtain rfl : u = -v := Subtype.ext h
    right; simp only [neg_neg, true_and]; apply Complex.ofReal_injective
    apply mul_right_cancel₀ (Circle.coe_ne_zero v); simp only [Circle.coe_neg] at h2
    push_cast; linear_combination -h2

private lemma proper_raw : IsProperMap raw := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨raw_cont, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).mp (hK.image continuous_snd).isBounded
  apply (isCompact_univ (X := Circle) |>.prod (isCompact_closedBall (0 : ℝ) R)).of_isClosed_subset
    (hK.isClosed.preimage raw_cont)
  intro p hp; refine ⟨trivial, ?_⟩
  have H := hR (mem_image_of_mem Prod.snd hp)
  simpa [raw, mem_closedBall_zero_iff] using H

/-- **Unoriented normal direction and closest point give closed coordinates on plane-line space.**
Give the real affine lines the quotient topology of unit normals and real offsets. Recording the
squared unit normal and closest point to the origin gives a closed embedding in
$S^1\times\mathbb C$.

Source: Derived here for the natural topology posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(a, b), printed p. 128. -/
theorem marking_embedding : IsClosedEmbedding marking := by
  have e : marking ∘ normalLine = raw := funext fun ⟨u, t⟩ => marking_read u t
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨normal_quotient.continuous_iff.mpr (e ▸ raw_cont), mark_inj, ?_⟩
  intro C hc; have h := proper_raw.isClosedMap _ (hc.preimage normal_quotient.continuous)
  rwa [← e, image_comp, image_preimage_eq _ onto_lines] at h

lemma normal_proper : IsProperMap normalLine :=
  isProperMap_of_comp_of_inj normal_quotient.continuous marking_embedding.continuous
    (by convert proper_raw using 1; exact funext fun ⟨u, t⟩ => marking_read u t)
    marking_embedding.injective

lemma distance_read (A : Lines) : infDist 0 (A.val : Set ℂ) = ‖(marking A).2‖ := by
  obtain ⟨⟨u, t⟩, rfl⟩ := onto_lines A; rw [offset, marking_read]; simp

lemma closest (A : Lines) : (marking A).2 ∈ A.val ∧ ∀ z ∈ A.val,
    ‖(marking A).2‖ ≤ ‖z‖ ∧ (‖z‖ = ‖(marking A).2‖ ↔ z = (marking A).2) := by
  obtain ⟨⟨u, t⟩, rfl⟩ := onto_lines A; rw [marking_read]
  refine ⟨foot_mem u t, fun z hz => ?_⟩
  simpa using And.intro (least_norm u hz) (unique_nearest u hz)

lemma projection_read (A : Lines) [Nonempty A.val] :
    (EuclideanGeometry.orthogonalProjection A.val 0).val = (marking A).2 := by
  apply (EuclideanGeometry.dist_orthogonalProjection_eq_dist_iff_eq_of_mem (closest A).1).mp
  rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist, distance_read, dist_zero_left]

open Filter Topology in
lemma line_convergence {J : Type*} {l : Filter J} (f : J → Lines) (A : Lines) :
    Tendsto f l (𝓝 A) ↔ Tendsto (fun j => (marking (f j)).1) l (𝓝 (marking A).1) ∧
      Tendsto (fun j => (marking (f j)).2) l (𝓝 (marking A).2) :=
  by rw [marking_embedding.isEmbedding.tendsto_nhds_iff, nhds_prod_eq]; exact tendsto_prod_iff'

end Topology.AffineLineSpace
