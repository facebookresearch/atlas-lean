/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.AffineLineSpace.Projective
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Escaping lines and the missing projective point
-/

public noncomputable section
open Set Complex Function Filter Topology OnePoint Metric
open scoped LinearAlgebra.Projectivization
namespace Topology.AffineLineSpace
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}
local notation "P" => ℙ ℝ (ℂ × ℝ)
attribute [local instance] lineTopology

private def coefficients (A : Lines) : P := (projective A).val
private lemma image_coeff : range coefficients = ({missing}ᶜ : Set P) := by
  change range (Subtype.val ∘ projective) = _; rw [range_comp, projective.surjective.range_eq,
    image_univ, Subtype.range_coe]; rfl

/-- **Adding the missing dual projective point is the one-point compactification of line space.**
The one-point compactification of the space of unoriented affine plane lines is homeomorphic to
the real projective plane of line equations. Finite lines retain their homogeneous coefficients;
the point at infinity corresponds to $[0:0:1]$.

Source: Derived here for the punctured-projective-plane identification posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(a), printed p. 128. -/
def compactified : OnePoint Lines ≃ₜ P :=
  OnePoint.equivOfIsEmbeddingOfRangeEq missing coefficients
    (IsEmbedding.subtypeVal.comp projective.isEmbedding) image_coeff

lemma finite_read (A : Lines) : compactified (OnePoint.some A) = (projective A).val := by
  exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe ..
lemma infinity_read : compactified ∞ = missing :=
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty ..

private lemma foot_proper : IsProperMap (fun A : Lines => (marking A).2) :=
  isProperMap_snd_of_compactSpace.comp marking_embedding.isProperMap

lemma escapes {J : Type*} (l : Filter J) (f : J → Lines) :
    Tendsto (fun j => OnePoint.some (f j)) l (𝓝 ∞) ↔
      Tendsto (fun j => infDist (0 : ℂ) ((f j).val : Set ℂ)) l atTop := by
  have : T2Space Lines := marking_embedding.isEmbedding.t2Space
  let foot := fun A : Lines => (marking A).2
  have cp : cocompact Lines = comap foot (cocompact ℂ) :=
    le_antisymm (isProperMap_iff_tendsto_cocompact.mp foot_proper).2.le_comap
      (comap_cocompact_le foot_proper.continuous)
  calc
    _ ↔ Tendsto f l (comap (OnePoint.some : Lines → OnePoint Lines) (𝓝 ∞)) := tendsto_comap_iff.symm
    _ ↔ Tendsto f l (comap foot (cocompact ℂ)) := by
      rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, cp]
    _ ↔ Tendsto (fun j => ‖foot (f j)‖) l atTop := by
      rw [tendsto_comap_iff, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      rfl
    _ ↔ _ := by simp only [distance_read, foot]

/-- **A family of affine lines approaches the missing point exactly when its distance diverges.**
Along any filter, the homogeneous line coefficients converge to $[0:0:1]$ if and only if the
distance from the origin to the corresponding lines tends to $+\infty$.

Source: Derived here for the identification posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(a), printed p. 128. -/
theorem projective_escape {J : Type*} (l : Filter J) (f : J → Lines) :
    Tendsto (fun j => (projective (f j)).val) l (𝓝 missing) ↔
      Tendsto (fun j => infDist (0 : ℂ) ((f j).val : Set ℂ)) l atTop := by
  have h := compactified.isEmbedding.tendsto_nhds_iff (f := fun j => OnePoint.some (f j))
    (y := (∞ : OnePoint Lines)) (l := l)
  simpa only [Function.comp_def, finite_read, infinity_read] using h.symm.trans (escapes l f)

end Topology.AffineLineSpace
