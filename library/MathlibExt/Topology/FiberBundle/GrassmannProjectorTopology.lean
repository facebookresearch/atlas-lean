/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.FiberBundle.GrassmannFrameSpan
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic

/-! # Orthogonal projectors recover the graph topology on real planes -/
noncomputable section
open Set Function Module Topology RealGrassmannian Submodule
open scoped Matrix

namespace GrassmannFrame
variable {k n : ℕ}
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "V" k:arg n:arg => {v : Fin k → E n // Orthonormal ℝ v}

private def forget (n : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toLinearEquiv

public def carrier (P : RealGrassmannian k n) : Submodule ℝ (E n) :=
  (P : Submodule ℝ (Fin n → ℝ)).map (forget n).symm.toLinearMap

public theorem carrier_mem (P : RealGrassmannian k n) (x : E n) : x ∈ carrier P ↔ x.ofLp ∈
    (P : Submodule ℝ (Fin n → ℝ)) := by
  change x ∈ (P : Submodule ℝ _).map (forget n).symm.toLinearMap ↔ _
  rw [← Submodule.comap_equiv_eq_map_symm]; rfl

public theorem carrier_rank (P : RealGrassmannian k n) : finrank ℝ (carrier P) = k :=
  ((forget n).symm.finrank_map_eq _).trans P.2

public theorem carrier_injective : Injective (carrier (k := k) (n := n)) := by
  intro P Q h; apply RealGrassmannian.ext; ext x
  exact (carrier_mem P (WithLp.toLp 2 x)).symm.trans ((SetLike.ext_iff.mp h _).trans
    (carrier_mem Q _))

public theorem carrier_plane (v : V k n) : carrier (plane v) = span ℝ (range v.val) := by
  unfold carrier; rw [plane_span, Submodule.map_span, ← Set.range_comp]; congr 2; funext i; ext a
  exact columns_apply v a i

private lemma col_mem (v : V k n) (i : Fin k) : v.val i ∈ carrier (plane v) := by
  rw [carrier_plane]; exact subset_span (mem_range_self i)

public theorem plane_onto : Surjective (plane (k := k) (n := n)) := by
  intro P
  let b := (stdOrthonormalBasis ℝ (carrier P)).reindex (finCongr (carrier_rank P))
  let v : V k n := ⟨fun i ↦ (b i).val, b.orthonormal.comp_linearIsometry (carrier P).subtypeₗᵢ⟩
  refine ⟨v, carrier_injective ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq _ ((carrier_rank _).trans (carrier_rank _).symm)
  rw [carrier_plane]; exact span_le.mpr (by rintro x ⟨i, rfl⟩; exact (b i).property)

private lemma compact_frames : CompactSpace (V k n) := by
  let S : Set (Fin k → E n) := {v | Orthonormal ℝ v}
  apply (isCompact_iff_compactSpace (s := S)).mp
  have eq : S = ⋂ i : Fin k, ⋂ j : Fin k, {v | inner ℝ (v i) (v j) = if i = j then 1 else 0} := by
    ext v; simp [S, orthonormal_iff_ite]
  have closed : IsClosed S := by
    rw [eq]; apply isClosed_iInter; intro i; apply isClosed_iInter; intro j
    exact isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  apply (isCompact_univ_pi (fun i : Fin k ↦ isCompact_sphere (0 : E n) 1)).of_isClosed_subset closed
  intro v hv i _; exact mem_sphere_zero_iff_norm.mpr (hv.1 i)

/-- **The frame quotient gives the existing topology on the real Grassmannian.**
The map taking an ordered orthonormal frame to its span is a quotient map onto the real
Grassmannian with its graph-chart topology.

Source: Derived here for the real frame bundle in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem quotient_plane : IsQuotientMap (plane (k := k) (n := n)) := by
  have := compact_frames (k := k) (n := n)
  exact IsQuotientMap.of_surjective_continuous plane_onto continuous_plane

public def projector (P : RealGrassmannian k n) : E n →L[ℝ] E n := (carrier P).starProjection

public theorem projector_eq (P : RealGrassmannian k n) : projector P =
    (carrier P).starProjection := by rfl

private def frameBasis (v : V k n) : OrthonormalBasis (Fin k) ℝ (carrier (plane v)) := by
  let b (i : Fin k) : carrier (plane v) := ⟨v.val i, col_mem v i⟩
  have hb := (carrier (plane v)).subtypeₗᵢ.orthonormal_comp_iff (v := b) |>.mp v.property
  apply OrthonormalBasis.mk hb; apply le_of_eq; symm; apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hb.linearIndependent, carrier_rank, Fintype.card_fin]

private lemma basis_val (v : V k n) (i : Fin k) : ((frameBasis v i).val) = v.val i := by
  simp [frameBasis]

public theorem projector_frame (v : V k n) : projector
    (plane v) = ∑ i, InnerProductSpace.rankOne ℝ (v.val i) (v.val i) := by
  simpa only [projector, basis_val] using (frameBasis v).starProjection_eq_sum_rankOne

/-- **The orthogonal-projector topology equals the real Grassmann graph topology.**
Sending a $k$-plane to its Euclidean orthogonal projection is a closed embedding into the
space of endomorphisms with the operator norm. Thus the topology induced by distances
between these projectors agrees with the existing Grassmann graph-chart topology.

Source: Derived here for the real frame bundle in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem projector_embedding : IsClosedEmbedding (projector (k := k) (n := n)) := by
  have := compact_frames (k := k) (n := n)
  have : CompactSpace (RealGrassmannian k n) :=
    Function.Surjective.compactSpace continuous_plane plane_onto
  have c : Continuous (projector (k := k) (n := n)) := by
    apply quotient_plane.continuous_iff.mpr
    simp only [comp_def, projector_frame]; apply continuous_finsetSum; intro i _
    have h : Continuous (fun v : V k n ↦ v.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact ((InnerProductSpace.rankOne ℝ).continuous.comp h).clm_apply h
  apply c.isClosedEmbedding; intro P Q eq; apply carrier_injective
  simpa only [projector, Submodule.range_starProjection] using congrArg
    (fun a : E n →L[ℝ] E n ↦ a.toLinearMap.range) eq

end GrassmannFrame
end
