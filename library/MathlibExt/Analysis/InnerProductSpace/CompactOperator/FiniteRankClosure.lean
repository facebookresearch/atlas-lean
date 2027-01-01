/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.InnerProductSpace.CompactOperator

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Compact Hilbert-space operators as the closure of finite-rank operators

For real or complex inner-product spaces with a complete codomain, compact
continuous linear maps are exactly the operator-norm closure of the span of
rank-one maps; the classical statement for complete Hilbert spaces is the
special case in which the domain is also complete.  The approximation direction
needs no completeness at all: the range of the operator is approximated by the
orthogonal projection onto the span of a finite net of the image of the unit
ball, that projection is expanded in an orthonormal basis, and each coefficient
functional is approximated by an inner product with a vector of the domain
(represented first in the completion of the domain).  Completeness of the
codomain is used only for the converse direction.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Topology

namespace InnerProductSpace

universe u𝕜 uE uF

variable {𝕜 : Type u𝕜} [RCLike 𝕜]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Let `𝕜` be a real or complex scalar field and let `E` and `F` be normed
inner-product spaces over `𝕜`. The finite-rank submodule of `E →L[𝕜] F` is
the `𝕜`-linear span of the maps `z ↦ ⟪y, z⟫_𝕜 • x`, with `x : F` and `y : E`. -/
def finiteRankSubmodule : Submodule 𝕜 (E →L[𝕜] F) :=
  Submodule.span 𝕜
    (Set.range fun p : F × E => rankOne 𝕜 p.1 p.2)

/-- Let `𝕜` be a real or complex scalar field, let `E` and `F` be normed
inner-product spaces over `𝕜`, and let `x : F` and `y : E`. The rank-one map
`z ↦ ⟪y, z⟫_𝕜 • x` belongs to the finite-rank submodule of `E →L[𝕜] F`. -/
theorem rankOne_mem_finiteRankSubmodule (x : F) (y : E) :
    rankOne 𝕜 x y ∈ finiteRankSubmodule (𝕜 := 𝕜) (E := E) (F := F) :=
  Submodule.subset_span ⟨(x, y), rfl⟩

/-- Let `𝕜` be a real or complex scalar field and let `E` and `F` be normed
inner-product spaces over `𝕜`. Every continuous `𝕜`-linear map `T : E →L[𝕜] F`
in the linear span of Hilbert-space rank-one maps is a compact operator. -/
theorem finiteRankSubmodule_isCompactOperator
    {T : E →L[𝕜] F}
    (hT : T ∈ finiteRankSubmodule (𝕜 := 𝕜) (E := E) (F := F)) :
    IsCompactOperator T := by
  change T ∈ Submodule.span 𝕜
    (Set.range fun p : F × E => rankOne 𝕜 p.1 p.2) at hT
  refine Submodule.span_induction
    (p := fun (S : E →L[𝕜] F) _ => IsCompactOperator S)
    ?_ (isCompactOperator_zero : IsCompactOperator (0 : E →L[𝕜] F))
    ?_ ?_ hT
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    have hSpan :
        (ContinuousLinearMap.toSpanSingleton 𝕜 x).toLinearMap.HasFiniteRange :=
      LinearMap.HasFiniteRange.of_finite_dom
    have hRange : (rankOne 𝕜 x y).toLinearMap.HasFiniteRange := by
      rw [rankOne_def', ContinuousLinearMap.toLinearMap_comp]
      exact hSpan.comp_right (innerSL 𝕜 y).toLinearMap
    exact hRange.isCompactOperator
  · intro S T _ _ hS hT
    exact hS.add hT
  · intro c T _ hT
    exact hT.smul c

/-- Let `𝕜` be a real or complex scalar field, let `E` be a normed
inner-product space over `𝕜`, and let `F` be a complete inner-product space
over `𝕜`. If `T : E →L[𝕜] F` belongs to the operator-norm closure of the
linear span of rank-one maps, then `T` is a compact operator. -/
theorem topologicalClosure_finiteRankSubmodule_isCompactOperator
    [CompleteSpace F] {T : E →L[𝕜] F}
    (hT : T ∈
      (finiteRankSubmodule (𝕜 := 𝕜) (E := E) (F := F)).topologicalClosure) :
    IsCompactOperator T := by
  change T ∈ closure
    (finiteRankSubmodule (𝕜 := 𝕜) (E := E) (F := F) :
      Set (E →L[𝕜] F)) at hT
  have hsubset :
      closure
          (finiteRankSubmodule (𝕜 := 𝕜) (E := E) (F := F) :
            Set (E →L[𝕜] F)) ⊆
        {S : E →L[𝕜] F | IsCompactOperator S} :=
    closure_minimal
      (fun _ h => finiteRankSubmodule_isCompactOperator h)
      isClosed_setOfPred_isCompactOperator
  exact hsubset hT

/-- Let `𝕜` be a real or complex scalar field, let `E` be a normed
inner-product space over `𝕜`, and let `φ : E →L[𝕜] 𝕜` be a continuous
functional. For every `δ > 0` there is `y : E` with
`‖⟪y, z⟫_𝕜 - φ z‖ ≤ δ * ‖z‖` for all `z : E`; no completeness of `E` is
needed. -/
private theorem exists_inner_sub_le (φ : E →L[𝕜] 𝕜) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : E, ∀ z : E, ‖⟪y, z⟫_𝕜 - φ z‖ ≤ δ * ‖z‖ := by
  let e : E →L[𝕜] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hdense : DenseRange e := UniformSpace.Completion.denseRange_coe
  have hind : IsUniformInducing e := UniformSpace.Completion.isUniformInducing_coe E
  let φ' : UniformSpace.Completion E →L[𝕜] 𝕜 := φ.extend e
  have hφ' : ∀ z : E, φ' (z : UniformSpace.Completion E) = φ z := fun z =>
    ContinuousLinearMap.extend_eq φ hdense hind z
  let a : UniformSpace.Completion E := (toDual 𝕜 (UniformSpace.Completion E)).symm φ'
  obtain ⟨y, hy⟩ := hdense.exists_dist_lt a hδ
  refine ⟨y, fun z => ?_⟩
  have h1 : ⟪y, z⟫_𝕜 = ⟪(y : UniformSpace.Completion E), (z : UniformSpace.Completion E)⟫_𝕜 :=
    (UniformSpace.Completion.inner_coe y z).symm
  have h2 : φ z = ⟪a, (z : UniformSpace.Completion E)⟫_𝕜 := by
    rw [← hφ' z]
    exact (toDual_symm_apply).symm
  rw [h1, h2, ← inner_sub_left]
  calc ‖⟪(y : UniformSpace.Completion E) - a, (z : UniformSpace.Completion E)⟫_𝕜‖
      ≤ ‖(y : UniformSpace.Completion E) - a‖ * ‖(z : UniformSpace.Completion E)‖ :=
        norm_inner_le_norm _ _
    _ ≤ δ * ‖z‖ := by
        rw [UniformSpace.Completion.norm_coe]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← dist_eq_norm, dist_comm]
        exact hy.le

/-- Let `𝕜` be a real or complex scalar field and let `E` and `F` be normed
inner-product spaces over `𝕜`; neither needs to be complete. Every compact
continuous linear map `T : E →L[𝕜] F` lies in the operator-norm closure of the
`𝕜`-linear span of rank-one maps `z ↦ ⟪y, z⟫_𝕜 • x` from `E` to `F`. The
classical statement for complete Hilbert spaces `E` and `F` is the special
case. -/
theorem _root_.IsCompactOperator.mem_topologicalClosure_finiteRankSubmodule
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    T ∈ (finiteRankSubmodule
      (𝕜 := 𝕜) (E := E) (F := F)).topologicalClosure := by
  change T ∈ closure
    (finiteRankSubmodule (𝕜 := 𝕜) (E := E) (F := F) :
      Set (E →L[𝕜] F))
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  -- Step 1: project the range onto the span of a finite `ε/4`-net.
  have hImage : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) :=
    hT.isCompact_closure_image_closedBall 1
  obtain ⟨t, _htSub, htFinite, htCover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hImage hε4
  let U : Submodule 𝕜 F := Submodule.span 𝕜 t
  have hU : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 htFinite
  have hApprox : ‖T - U.starProjection ∘L T‖ ≤ ε / 4 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hε4.le
    intro x hx
    have hKx : T x ∈ T '' Metric.closedBall (0 : E) 1 :=
      ⟨x, mem_closedBall_zero_iff.mpr hx.le, rfl⟩
    have hcover := htCover hKx
    rw [Set.mem_iUnion] at hcover
    obtain ⟨z, hcover⟩ := hcover
    rw [Set.mem_iUnion] at hcover
    obtain ⟨hzt, hzball⟩ := hcover
    have hzU : z ∈ U := Submodule.subset_span hzt
    have hproj : ‖T x - U.starProjection (T x)‖ ≤ ‖T x - z‖ := by
      rw [U.starProjection_minimal]
      exact ciInf_le
        ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
        (⟨z, hzU⟩ : U)
    have happly : (T - U.starProjection ∘L T) x = T x - U.starProjection (T x) := by
      simp only [ContinuousLinearMap.comp_apply, sub_apply]
    rw [happly]
    exact hproj.trans (by
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hzball).le)
  -- Step 2: expand the projection and replace each functional by an inner product.
  let b : OrthonormalBasis (Fin (Module.finrank 𝕜 U)) 𝕜 U := stdOrthonormalBasis 𝕜 U
  set n : ℕ := Module.finrank 𝕜 U with hn
  have hδ : 0 < ε / (4 * ((n : ℝ) + 1)) := by positivity
  choose y hy using fun i : Fin n =>
    exists_inner_sub_le ((innerSL 𝕜 (b i : F)).comp T) hδ
  let B : E →L[𝕜] F := ∑ i, rankOne 𝕜 (b i : F) (y i)
  have hB_mem : B ∈ finiteRankSubmodule (𝕜 := 𝕜) (E := E) (F := F) :=
    Submodule.sum_mem _ fun i _ => rankOne_mem_finiteRankSubmodule (b i : F) (y i)
  have hPT : U.starProjection ∘L T = ∑ i, rankOne 𝕜 (b i : F) (b i : F) ∘L T := by
    rw [b.starProjection_eq_sum_rankOne]
    ext x
    simp
  have hterm : ∀ i : Fin n,
      ‖rankOne 𝕜 (b i : F) (b i : F) ∘L T - rankOne 𝕜 (b i : F) (y i)‖ ≤
        ε / (4 * ((n : ℝ) + 1)) := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun z => ?_
    have hbi : ‖(b i : F)‖ = 1 := by
      exact b.orthonormal.1 i
    have happ : (rankOne 𝕜 (b i : F) (b i : F) ∘L T - rankOne 𝕜 (b i : F) (y i)) z =
        (⟪(b i : F), T z⟫_𝕜 - ⟪y i, z⟫_𝕜) • (b i : F) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        rankOne_apply, sub_smul]
    rw [happ, norm_smul, hbi, mul_one, norm_sub_rev]
    simpa using hy i z
  have hPB : ‖U.starProjection ∘L T - B‖ ≤ ε / 4 := by
    rw [hPT, ← Finset.sum_sub_distrib]
    calc ‖∑ i, (rankOne 𝕜 (b i : F) (b i : F) ∘L T - rankOne 𝕜 (b i : F) (y i))‖
        ≤ ∑ i : Fin n, ‖rankOne 𝕜 (b i : F) (b i : F) ∘L T - rankOne 𝕜 (b i : F) (y i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ε / (4 * ((n : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (n : ℝ) * (ε / (4 * ((n : ℝ) + 1))) := by simp
      _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  refine ⟨B, hB_mem, ?_⟩
  rw [dist_eq_norm]
  calc ‖T - B‖ = ‖(T - U.starProjection ∘L T) + (U.starProjection ∘L T - B)‖ := by
        congr 1; abel
    _ ≤ ‖T - U.starProjection ∘L T‖ + ‖U.starProjection ∘L T - B‖ := norm_add_le _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add hApprox hPB
    _ < ε := by linarith

/-- Let `𝕜` be a real or complex scalar field, let `E` be a normed
inner-product space over `𝕜`, and let `F` be a complete inner-product space
over `𝕜`. A continuous linear map `T : E →L[𝕜] F` is compact if and only if it
belongs to the operator-norm closure of the `𝕜`-linear span of rank-one maps
`z ↦ ⟪y, z⟫_𝕜 • x`. The classical statement for complete Hilbert spaces `E`
and `F` is the special case. -/
theorem isCompactOperator_iff_mem_topologicalClosure_finiteRankSubmodule
    [CompleteSpace F] (T : E →L[𝕜] F) :
    IsCompactOperator T ↔
      T ∈ (finiteRankSubmodule
        (𝕜 := 𝕜) (E := E) (F := F)).topologicalClosure :=
  ⟨IsCompactOperator.mem_topologicalClosure_finiteRankSubmodule,
    topologicalClosure_finiteRankSubmodule_isCompactOperator⟩

/-- Let `𝕜` be a real or complex scalar field, let `E` be a normed
inner-product space over `𝕜`, and let `F` be a complete inner-product space
over `𝕜`. In the operator-norm space `E →L[𝕜] F`, the submodule of compact
operators equals the closure of the `𝕜`-linear span of rank-one maps
`z ↦ ⟪y, z⟫_𝕜 • x` from `E` to `F`. The classical statement for complete
Hilbert spaces `E` and `F` is the special case. -/
theorem compactOperator_eq_topologicalClosure_finiteRankSubmodule
    [CompleteSpace F] :
    compactOperator (RingHom.id 𝕜) E F =
      (finiteRankSubmodule
        (𝕜 := 𝕜) (E := E) (F := F)).topologicalClosure := by
  ext T
  exact isCompactOperator_iff_mem_topologicalClosure_finiteRankSubmodule T

end InnerProductSpace
