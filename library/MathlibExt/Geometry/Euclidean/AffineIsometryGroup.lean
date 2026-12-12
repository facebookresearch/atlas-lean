/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Hom.ContinuousEval
public import Mathlib.Topology.MetricSpace.IsometricSMul

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The topological group of isometries of a Euclidean space

Let `E` be a real normed space. This file equips the group `E ≃ᵃⁱ[ℝ] E` of affine isometries of `E`
with the topology of pointwise convergence, induced by the coercion to functions `E → E`
(`AffineIsometryEquiv.isInducing_coeFn`), and studies its discrete subgroups when `E` is
finite-dimensional.

* `AffineIsometryEquiv.instIsTopologicalGroup`, `AffineIsometryEquiv.instContinuousEval`: since
  isometries form an equicontinuous family, composition, inversion and evaluation
  `(f, x) ↦ f x` are jointly continuous.
* `AffineIsometryEquiv.isInducing_toContinuousMap`: the topology is also induced by the
  compact-open topology of `C(E, E)`; pointwise convergence of isometries is uniform on compact
  sets.
* `AffineIsometryEquiv.isClosedEmbedding_toTranslationLinear`: for finite-dimensional `E`, an
  affine isometry `f` is `x ↦ f 0 + A x` for a linear isometry `A`, and `f ↦ (f 0, A)` is a closed
  embedding into `E × (E →L[ℝ] E)` whose image is the set of pairs `(v, A)` with `A`
  norm-preserving. Hence `E ≃ᵃⁱ[ℝ] E` is locally compact.
* `AffineIsometryEquiv.isCompact_setOf_dist_le`: for finite-dimensional `E`, the isometries moving
  a given point by at most `r` form a compact set.
* `AffineIsometryEquiv.discreteTopology_iff_finite_dist_le`: for finite-dimensional `E`, a subgroup
  `Γ` is discrete if and only if, for every point `x` and radius `r`, only finitely many elements
  of `Γ` move `x` by at most `r`.
* `AffineIsometryEquiv.discreteTopology_iff_properlyDiscontinuousSMul`: for finite-dimensional
  `E`, a subgroup `Γ` is discrete if and only if it acts properly discontinuously on `E`.

The action of affine isometries on their space is `AffineIsometryEquiv.applyMulAction`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, Chapter 5 (groups of isometries and discrete groups).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology Metric

noncomputable section

namespace AffineIsometryEquiv

section Action

variable {𝕜 V P : Type*} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [PseudoMetricSpace P] [NormedAddTorsor V P]

/-- The group of affine isometries of `P` acts on `P` by evaluation. -/
instance applyMulAction : MulAction (P ≃ᵃⁱ[𝕜] P) P where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
protected theorem smul_def (f : P ≃ᵃⁱ[𝕜] P) (x : P) : f • x = f x :=
  rfl

/-- The action of the group of affine isometries of `P` on `P` is faithful. -/
instance applyFaithfulSMul : FaithfulSMul (P ≃ᵃⁱ[𝕜] P) P :=
  ⟨fun h ↦ AffineIsometryEquiv.ext h⟩

/-- The group of affine isometries of `P` acts on `P` by isometries. -/
instance instIsIsometricSMul : IsIsometricSMul (P ≃ᵃⁱ[𝕜] P) P :=
  ⟨fun f ↦ f.isometry⟩

end Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The topology of pointwise convergence -/

/-- The topology of pointwise convergence on the group of affine isometries of a real normed
space `E`, induced by the coercion to functions `E → E`. It is also induced by the compact-open
topology of `C(E, E)` (`AffineIsometryEquiv.isInducing_toContinuousMap`). -/
instance instTopologicalSpace : TopologicalSpace (E ≃ᵃⁱ[ℝ] E) :=
  TopologicalSpace.induced (fun f ↦ (f : E → E)) inferInstance

theorem isInducing_coeFn : Topology.IsInducing fun f : E ≃ᵃⁱ[ℝ] E ↦ (f : E → E) :=
  ⟨rfl⟩

theorem isEmbedding_coeFn : Topology.IsEmbedding fun f : E ≃ᵃⁱ[ℝ] E ↦ (f : E → E) :=
  ⟨isInducing_coeFn, DFunLike.coe_injective⟩

/-- A family of affine isometries converges to `f` if and only if it converges to `f`
pointwise. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {u : ι → E ≃ᵃⁱ[ℝ] E} {f : E ≃ᵃⁱ[ℝ] E} :
    Tendsto u l (𝓝 f) ↔ ∀ x, Tendsto (fun i ↦ u i x) l (𝓝 (f x)) := by
  rw [isInducing_coeFn.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

instance instContinuousEvalConst : ContinuousEvalConst (E ≃ᵃⁱ[ℝ] E) E E :=
  ⟨fun x ↦ (_root_.continuous_apply x).comp isInducing_coeFn.continuous⟩

/-- Evaluation `(f, x) ↦ f x` is jointly continuous, as isometries are equicontinuous. -/
instance instContinuousEval : ContinuousEval (E ≃ᵃⁱ[ℝ] E) E E where
  continuous_eval := by
    refine continuous_iff_continuousAt.2 fun ⟨f, x⟩ ↦ ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun p : (E ≃ᵃⁱ[ℝ] E) × E ↦ dist p.2 x) (𝓝 (f, x)) (𝓝 0) := by
      have := (continuous_snd.dist
        (continuous_const : Continuous fun _ : (E ≃ᵃⁱ[ℝ] E) × E ↦ x)).tendsto (f, x)
      simpa using this
    have h2 : Tendsto (fun p : (E ≃ᵃⁱ[ℝ] E) × E ↦ dist (p.1 x) (f x)) (𝓝 (f, x)) (𝓝 0) := by
      have := (((continuous_eval_const (F := E ≃ᵃⁱ[ℝ] E) x).comp continuous_fst).dist
        (continuous_const : Continuous fun _ : (E ≃ᵃⁱ[ℝ] E) × E ↦ f x)).tendsto (f, x)
      simpa using this
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) (by simpa using h1.add h2)
    calc dist (p.1 p.2) (f x) ≤ dist (p.1 p.2) (p.1 x) + dist (p.1 x) (f x) := dist_triangle _ _ _
      _ = dist p.2 x + dist (p.1 x) (f x) := by rw [p.1.dist_map]

instance instContinuousSMul : ContinuousSMul (E ≃ᵃⁱ[ℝ] E) E :=
  ⟨continuous_eval⟩

/-- The group of affine isometries of a real normed space is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (E ≃ᵃⁱ[ℝ] E) where
  continuous_mul := by
    refine isInducing_coeFn.continuous_iff.2 (continuous_pi fun x ↦ ?_)
    change Continuous fun p : (E ≃ᵃⁱ[ℝ] E) × (E ≃ᵃⁱ[ℝ] E) ↦ p.1 (p.2 x)
    exact Continuous.eval (F := E ≃ᵃⁱ[ℝ] E) continuous_fst
      ((continuous_eval_const (F := E ≃ᵃⁱ[ℝ] E) x).comp continuous_snd)
  continuous_inv := by
    refine isInducing_coeFn.continuous_iff.2 (continuous_pi fun x ↦ ?_)
    refine continuous_iff_continuousAt.2 fun f ↦ ?_
    change Tendsto (fun g : E ≃ᵃⁱ[ℝ] E ↦ g.symm x) (𝓝 f) (𝓝 (f.symm x))
    rw [tendsto_iff_dist_tendsto_zero]
    have h : ∀ g : E ≃ᵃⁱ[ℝ] E, dist (g.symm x) (f.symm x) = dist (f (f.symm x)) (g (f.symm x)) := by
      intro g
      rw [← g.dist_map, apply_symm_apply, apply_symm_apply]
    simp_rw [h]
    have := ((continuous_const : Continuous fun _ : E ≃ᵃⁱ[ℝ] E ↦ f (f.symm x)).dist
      (continuous_eval_const (F := E ≃ᵃⁱ[ℝ] E) (f.symm x))).tendsto f
    simpa using this

/-- The group of affine isometries of a real normed space is Hausdorff. -/
instance instT2Space : T2Space (E ≃ᵃⁱ[ℝ] E) :=
  isEmbedding_coeFn.t2Space

/-! ### The compact-open topology -/

/-- An affine isometry as a continuous map. -/
def toContinuousMap (f : E ≃ᵃⁱ[ℝ] E) : C(E, E) :=
  ⟨f, f.continuous⟩

@[simp]
theorem coe_toContinuousMap (f : E ≃ᵃⁱ[ℝ] E) : ⇑(toContinuousMap f) = f :=
  rfl

/-- The topology of pointwise convergence on the group of affine isometries is induced by the
compact-open topology of `C(E, E)`: since isometries are equicontinuous, pointwise convergence of
isometries is uniform on compact sets. -/
theorem isInducing_toContinuousMap :
    Topology.IsInducing (toContinuousMap : (E ≃ᵃⁱ[ℝ] E) → C(E, E)) := by
  refine Topology.IsInducing.of_comp ?_ continuous_coeFun isInducing_coeFn
  refine continuous_iff_continuousAt.2 fun f ↦ ?_
  rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, htK, htfin, hcover⟩ := finite_cover_balls_of_compact hK (show 0 < ε / 3 by positivity)
  have hev : ∀ᶠ g in 𝓝 f, ∀ c ∈ t, dist (f c) (g c) < ε / 3 := by
    refine (htfin.eventually_all).2 fun c _ ↦ ?_
    have := (continuous_eval_const c).tendsto f
    rw [tendsto_iff_dist_tendsto_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))] with g hg
    rwa [dist_comm]
  filter_upwards [hev] with g hg x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcover hx)
  rw [mem_ball] at hxc
  change dist (f x) (g x) < ε
  calc dist (f x) (g x) ≤ dist (f x) (f c) + dist (f c) (g c) + dist (g c) (g x) :=
        dist_triangle4 _ _ _ _
    _ = dist x c + dist (f c) (g c) + dist c x := by rw [f.dist_map, g.dist_map]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact hg c hc
        · rwa [dist_comm]
    _ = ε := by ring

/-! ### Finite dimension: translation and linear parts -/

/-- An affine isometry of `E` is `x ↦ f 0 + A x`, with `A` its linear part. -/
theorem apply_eq_add (f : E ≃ᵃⁱ[ℝ] E) (x : E) : f x = f 0 + f.linearIsometryEquiv x := by
  have h := f.map_vadd 0 x
  rw [vadd_eq_add, add_zero, vadd_eq_add] at h
  rw [h, add_comm]

/-- An affine isometry `f` of `E` as the pair of `f 0` and its linear part, viewed as a continuous
linear map. -/
def toTranslationLinear (f : E ≃ᵃⁱ[ℝ] E) : E × (E →L[ℝ] E) :=
  (f 0, (f.linearIsometryEquiv : E →L[ℝ] E))

@[simp]
theorem toTranslationLinear_fst (f : E ≃ᵃⁱ[ℝ] E) : (toTranslationLinear f).1 = f 0 :=
  rfl

@[simp]
theorem toTranslationLinear_snd_apply (f : E ≃ᵃⁱ[ℝ] E) (x : E) :
    (toTranslationLinear f).2 x = f.linearIsometryEquiv x :=
  rfl

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A continuous linear map on a finite-dimensional space, recovered from its values on a basis
by a continuous linear map. -/
private theorem exists_continuous_reconstruct [FiniteDimensional ℝ E] :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → E) (Ψ : (ι → E) → E →L[ℝ] E),
      Continuous Ψ ∧ ∀ A : E →L[ℝ] E, Ψ (fun i ↦ A (b i)) = A := by
  let b := Module.finBasis ℝ E
  let Ψ : (Fin (Module.finrank ℝ E) → E) ≃ₗ[ℝ] (E →L[ℝ] E) :=
    (b.constr ℝ).trans LinearMap.toContinuousLinearMap
  refine ⟨Fin (Module.finrank ℝ E), inferInstance, b, Ψ,
    LinearMap.continuous_of_finiteDimensional Ψ.toLinearMap, fun A ↦ ?_⟩
  apply ContinuousLinearMap.coe_injective
  exact b.ext fun i ↦ by simp [Ψ]


/-- For finite-dimensional `E`, the translation part `f 0` and the linear part of an affine
isometry depend continuously on it. -/
theorem continuous_toTranslationLinear :
    Continuous (toTranslationLinear : (E ≃ᵃⁱ[ℝ] E) → E × (E →L[ℝ] E)) := by
  obtain ⟨ι, _, b, Ψ, hΨ, hΨA⟩ := exists_continuous_reconstruct (E := E)
  refine (continuous_eval_const 0).prodMk ?_
  have h : (fun f : E ≃ᵃⁱ[ℝ] E ↦ (toTranslationLinear f).2) =
      fun f ↦ Ψ fun i ↦ f (b i) - f 0 := by
    funext f
    rw [← hΨA (toTranslationLinear f).2]
    congr 1
    funext i
    rw [toTranslationLinear_snd_apply, apply_eq_add f (b i), add_sub_cancel_left]
  change Continuous fun f : E ≃ᵃⁱ[ℝ] E ↦ (toTranslationLinear f).2
  rw [h]
  exact hΨ.comp (continuous_pi fun i ↦ (continuous_eval_const _).sub (continuous_eval_const _))

/-- For finite-dimensional `E`, the linear part of an affine isometry depends continuously on
it. -/
theorem continuous_linearIsometryEquiv :
    Continuous fun f : E ≃ᵃⁱ[ℝ] E ↦ (f.linearIsometryEquiv : E →L[ℝ] E) :=
  continuous_snd.comp continuous_toTranslationLinear

/-- For finite-dimensional `E`, the map `f ↦ (f 0, A)` is an embedding. -/
theorem isEmbedding_toTranslationLinear :
    Topology.IsEmbedding (toTranslationLinear : (E ≃ᵃⁱ[ℝ] E) → E × (E →L[ℝ] E)) := by
  let Φ : E × (E →L[ℝ] E) → E → E := fun p x ↦ p.1 + p.2 x
  have hΦ : Continuous Φ :=
    continuous_pi fun x ↦ continuous_fst.add (continuous_snd.clm_apply continuous_const)
  have hcomp : Φ ∘ toTranslationLinear = fun f : E ≃ᵃⁱ[ℝ] E ↦ (f : E → E) := by
    funext f x
    exact (apply_eq_add f x).symm
  exact Topology.IsEmbedding.of_comp continuous_toTranslationLinear hΦ
    (hcomp ▸ isEmbedding_coeFn)

/-- For finite-dimensional `E`, the image of `toTranslationLinear` is the set of pairs `(v, A)`
with `A` norm-preserving. -/
theorem range_toTranslationLinear :
    range (toTranslationLinear : (E ≃ᵃⁱ[ℝ] E) → E × (E →L[ℝ] E)) =
      univ ×ˢ {A : E →L[ℝ] E | ∀ x, ‖A x‖ = ‖x‖} := by
  ext ⟨v, A⟩
  simp only [mem_range, mem_prod, mem_univ, mem_ofPred_eq, true_and]
  constructor
  · rintro ⟨f, hf⟩ x
    rw [← congrArg (fun p : E × (E →L[ℝ] E) ↦ p.2 x) hf]
    exact f.linearIsometryEquiv.norm_map x
  · intro hA
    let Li : E →ₗᵢ[ℝ] E := ⟨A.toLinearMap, hA⟩
    let Le : E ≃ₗᵢ[ℝ] E := Li.toLinearIsometryEquiv rfl
    refine ⟨Le.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E v), ?_⟩
    refine Prod.ext ?_ ?_
    · change v + Le 0 = v
      simp
    · ext x
      change Le x = A x
      rfl

/-- For finite-dimensional `E`, the map `f ↦ (f 0, A)` is a closed embedding of `E ≃ᵃⁱ[ℝ] E` into
`E × (E →L[ℝ] E)`. -/
theorem isClosedEmbedding_toTranslationLinear :
    Topology.IsClosedEmbedding (toTranslationLinear : (E ≃ᵃⁱ[ℝ] E) → E × (E →L[ℝ] E)) := by
  refine ⟨isEmbedding_toTranslationLinear, ?_⟩
  rw [range_toTranslationLinear]
  refine isClosed_univ.prod ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_eq ((continuous_id.clm_apply continuous_const).norm)
    continuous_const

/-- The group of affine isometries of a finite-dimensional real normed space is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (E ≃ᵃⁱ[ℝ] E) :=
  isClosedEmbedding_toTranslationLinear.locallyCompactSpace

/-- For finite-dimensional `E`, the affine isometries moving a point `x` by at most `r` form a
compact set. -/
theorem isCompact_setOf_dist_le (x : E) (r : ℝ) :
    IsCompact {f : E ≃ᵃⁱ[ℝ] E | dist (f x) x ≤ r} := by
  let S : Set (E × (E →L[ℝ] E)) :=
    {p | ‖p.1 + p.2 x - x‖ ≤ r} ∩ (closedBall 0 (r + 2 * ‖x‖) ×ˢ closedBall 0 1)
  have hS : IsCompact S := by
    refine (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _)).inter_left ?_
    exact isClosed_le (((continuous_fst.add (continuous_snd.clm_apply continuous_const)).sub
      continuous_const).norm) continuous_const
  have hpre : {f : E ≃ᵃⁱ[ℝ] E | dist (f x) x ≤ r} = toTranslationLinear ⁻¹' S := by
    ext f
    simp only [mem_ofPred_eq, mem_preimage, S, mem_inter_iff, mem_prod, mem_closedBall,
      dist_zero_right, toTranslationLinear_fst]
    rw [dist_eq_norm, apply_eq_add f x]
    constructor
    · intro h
      refine ⟨h, ?_, ?_⟩
      · have e : f 0 = (f 0 + f.linearIsometryEquiv x - x) + x - f.linearIsometryEquiv x := by
          abel
        calc ‖f 0‖ = ‖(f 0 + f.linearIsometryEquiv x - x) + x - f.linearIsometryEquiv x‖ := by
              rw [← e]
          _ ≤ ‖(f 0 + f.linearIsometryEquiv x - x) + x‖ + ‖f.linearIsometryEquiv x‖ :=
              norm_sub_le _ _
          _ ≤ ‖f 0 + f.linearIsometryEquiv x - x‖ + ‖x‖ + ‖f.linearIsometryEquiv x‖ := by
              gcongr
              exact norm_add_le _ _
          _ ≤ r + 2 * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]; linarith
      · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
          rw [toTranslationLinear_snd_apply, LinearIsometryEquiv.norm_map, one_mul]
    · exact fun h ↦ h.1
  rw [hpre]
  exact isClosedEmbedding_toTranslationLinear.isCompact_preimage hS

/-! ### Discrete subgroups -/

/-- A subgroup `Γ` of the group of affine isometries of a finite-dimensional real normed
space is discrete if and only if, for every point `x` and radius `r`, only finitely many elements
of `Γ` move `x` by at most `r`. -/
theorem discreteTopology_iff_finite_dist_le (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) :
    DiscreteTopology Γ ↔ ∀ (x : E) (r : ℝ), {f | f ∈ Γ ∧ dist (f x) x ≤ r}.Finite := by
  constructor
  · intro _ x r
    have hΓ : IsClosed (Γ : Set (E ≃ᵃⁱ[ℝ] E)) := Subgroup.isClosed_of_discreteTopology
    have hK := (hΓ.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_setOf_dist_le x r)).finite_of_discrete
    have : {f | f ∈ Γ ∧ dist (f x) x ≤ r} =
        Subtype.val '' (Subtype.val ⁻¹' {f : E ≃ᵃⁱ[ℝ] E | dist (f x) x ≤ r} : Set Γ) := by
      ext f
      simp only [mem_ofPred_eq, mem_image, mem_preimage]
      exact ⟨fun h ↦ ⟨⟨f, h.1⟩, h.2, rfl⟩, by rintro ⟨g, hg, rfl⟩; exact ⟨g.2, hg⟩⟩
    rw [this]
    exact hK.image _
  · intro h
    rw [discreteTopology_iff_isOpen_singleton_one]
    obtain hF := h 0 1
    let V : Set (E ≃ᵃⁱ[ℝ] E) := {f | dist (f 0) 0 < 1} ∩
      ⋂ g ∈ {f | f ∈ Γ ∧ dist (f 0) 0 ≤ 1} \ {1}, {g}ᶜ
    have hV : IsOpen V := by
      refine (isOpen_lt ((continuous_eval_const 0).dist continuous_const) continuous_const).inter ?_
      exact (hF.sdiff).isOpen_biInter fun g _ ↦ isOpen_compl_singleton
    refine ⟨V, hV, ?_⟩
    ext ⟨g, hg⟩
    simp only [mem_preimage, mem_singleton_iff, V, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      Set.mem_sdiff, mem_compl_iff, Subgroup.mk_eq_one]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h2 g ⟨⟨hg, h1.le⟩, hne⟩ rfl
    · rintro rfl
      refine ⟨by simp, fun f hf ↦ ?_⟩
      exact fun h ↦ hf.2 h.symm

/-- A subgroup of the group of affine isometries of a finite-dimensional real normed space
is discrete if and only if it acts properly discontinuously on the space. -/
theorem discreteTopology_iff_properlyDiscontinuousSMul (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) :
    DiscreteTopology Γ ↔ ProperlyDiscontinuousSMul Γ E := by
  rw [discreteTopology_iff_finite_dist_le]
  constructor
  · intro h
    refine ⟨fun {K L} hK hL ↦ ?_⟩
    obtain ⟨R, hR⟩ := (hK.isBounded.union hL.isBounded).subset_closedBall 0
    refine ((h 0 (3 * R)).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨g, hg⟩ ⟨_, ⟨k, hk, rfl⟩, hkL⟩
    refine ⟨hg, ?_⟩
    have hk' := hR (Or.inl hk)
    have hl' := hR (Or.inr hkL)
    rw [mem_closedBall, dist_zero_right] at hk' hl'
    change dist (g 0) 0 ≤ 3 * R
    have hgk : dist (g 0) (g k) = ‖k‖ := by rw [g.dist_map, dist_zero_left]
    have h1 := dist_triangle (g 0) (g k) 0
    have h2 : dist (g k) 0 ≤ R := by
      change dist (g • k) 0 ≤ R at *
      rw [dist_zero_right]; exact hl'
    linarith [norm_nonneg k]
  · intro h x r
    have hfin := h.finite_disjoint_inter_image (isCompact_singleton (x := x))
      (isCompact_closedBall x r)
    refine (hfin.image Subtype.val).subset ?_
    rintro f ⟨hf, hfr⟩
    exact ⟨⟨f, hf⟩, ⟨f x, ⟨x, rfl, rfl⟩, hfr⟩, rfl⟩

end AffineIsometryEquiv
