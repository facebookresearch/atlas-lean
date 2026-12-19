/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Semicontinuity.Basic

import MathlibExt.Analysis.Normed.Module.RankLowerSemicontinuous
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Lower semicontinuity of the rank of a map between manifolds

The rank of a map `f : M → N` between manifolds at a point `p` is the dimension of the range of its
manifold derivative `mfderiv I J f p`. This file shows that for a `C^1` map into a
finite-dimensional manifold the rank can only jump up near a point: if the rank at `p` is at least
`r`, then so is the rank at every point near `p`. In particular surjectivity of the derivative,
and injectivity of the derivative when the source is finite-dimensional, persist on a neighbourhood
of `p`, so
the points where `f` is a submersion (respectively an immersion), in the sense of a surjective
(respectively injective) derivative, form an open set. The manifolds may have boundary or corners.

The rank is written out as `Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap)`.

## Main results

* `finrank_range_mfderiv_le_finrank_source`, `finrank_range_mfderiv_le_finrank_target`,
  `finrank_range_mfderiv_le_min`: the rank is at most the dimension of each model space.
* `surjective_mfderiv_iff_finrank_range_eq`, `injective_mfderiv_iff_finrank_range_eq`: the
  derivative is surjective (respectively injective) exactly when the rank is the dimension of the
  target (respectively source).
* `eventually_le_finrank_range_mfderiv`: lower semicontinuity of the rank at a point, for a map
  that is `C^1` near that point.
* `ContMDiff.isOpen_setOf_le_finrank_range_mfderiv`,
  `ContMDiff.lowerSemicontinuous_finrank_range_mfderiv`: for a `C^1` map, the points of rank at
  least `r` form an open set, and the rank is lower semicontinuous.
* `eventually_surjective_mfderiv`, `eventually_injective_mfderiv`: a surjective (respectively
  injective) derivative stays so near the point.
* `ContMDiff.isOpen_setOf_surjective_mfderiv`, `ContMDiff.isOpen_setOf_injective_mfderiv`: the
  corresponding regular loci of a `C^1` map are open.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 4.1, under weaker
  hypotheses (`C^1` near the point, corners allowed, over any complete nontrivially normed field,
  the source of any dimension for the surjective case and the target of any dimension for the
  injective case), with immersions and
  submersions read as maps with injective, respectively surjective, differential, not as
  Mathlib's normal-form `Manifold.IsImmersion` and `Manifold.IsSubmersion`; and the rank of a
  smooth map as defined at the beginning of Chapter 4.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter
open scoped Topology Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {f : M → N}

section Bounds

/-- **The rank is at most the dimension of the source.** If the model space `E` of `M` is
finite-dimensional, the range of the manifold derivative of any map `f : M → N` at any point has
dimension at most the dimension of `E`. -/
theorem finrank_range_mfderiv_le_finrank_source [FiniteDimensional 𝕜 E] (f : M → N) (p : M) :
    Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) ≤ Module.finrank 𝕜 E :=
  LinearMap.finrank_range_le (mfderiv I J f p : E →L[𝕜] F).toLinearMap

/-- **The rank is at most the dimension of the target.** If the model space `F` of `N` is
finite-dimensional, the range of the manifold derivative of any map `f : M → N` at any point has
dimension at most the dimension of `F`. -/
theorem finrank_range_mfderiv_le_finrank_target [FiniteDimensional 𝕜 F] (f : M → N) (p : M) :
    Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) ≤ Module.finrank 𝕜 F :=
  Submodule.finrank_le (LinearMap.range (mfderiv I J f p : E →L[𝕜] F).toLinearMap)

/-- **The rank is at most the smaller dimension.** If the model spaces `E` of `M` and `F` of `N`
are finite-dimensional, the range of the manifold derivative of any map `f : M → N` at any point
has dimension at most the minimum of the dimensions of `E` and `F`. -/
theorem finrank_range_mfderiv_le_min [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (f : M → N) (p : M) :
    Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) ≤
      min (Module.finrank 𝕜 E) (Module.finrank 𝕜 F) :=
  le_min (finrank_range_mfderiv_le_finrank_source f p)
    (finrank_range_mfderiv_le_finrank_target f p)

/-- **Surjective derivative in terms of the rank.** If the model space `F` of `N` is
finite-dimensional, the manifold derivative of `f : M → N` at `p` is surjective if and only if its
range has dimension equal to the dimension of `F`. -/
theorem surjective_mfderiv_iff_finrank_range_eq [FiniteDimensional 𝕜 F] (f : M → N) (p : M) :
    Function.Surjective (mfderiv I J f p) ↔
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = Module.finrank 𝕜 F :=
  ContinuousLinearMap.surjective_iff_finrank_range_eq (E := E) (F := F) (mfderiv I J f p)

/-- **Injective derivative in terms of the rank.** If the model space `E` of `M` is
finite-dimensional, the manifold derivative of `f : M → N` at `p` is injective if and only if its
range has dimension equal to the dimension of `E`. -/
theorem injective_mfderiv_iff_finrank_range_eq [FiniteDimensional 𝕜 E] (f : M → N) (p : M) :
    Function.Injective (mfderiv I J f p) ↔
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = Module.finrank 𝕜 E :=
  ContinuousLinearMap.injective_iff_finrank_range_eq (E := E) (F := F) (mfderiv I J f p)

end Bounds

/-- Composing on both sides with continuous linear equivalences does not change the rank. -/
private theorem rank_range_equiv_comp_comp.{u} {V V' : Type*} {W W' : Type u}
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [AddCommGroup V'] [Module 𝕜 V'] [TopologicalSpace V']
    [AddCommGroup W'] [Module 𝕜 W'] [TopologicalSpace W']
    (A : W ≃L[𝕜] W') (L : V →L[𝕜] W) (C : V' ≃L[𝕜] V) :
    Module.rank 𝕜 (LinearMap.range (((A : W →L[𝕜] W').comp L).comp
      (C : V' →L[𝕜] V)).toLinearMap) = Module.rank 𝕜 (LinearMap.range L.toLinearMap) := by
  have h1 : LinearMap.range (((A : W →L[𝕜] W').comp L).comp (C : V' →L[𝕜] V)).toLinearMap =
      LinearMap.range ((A : W →L[𝕜] W').comp L).toLinearMap :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr C.surjective)
  have h2 : LinearMap.range ((A : W →L[𝕜] W').comp L).toLinearMap =
      (LinearMap.range L.toLinearMap).map A.toLinearEquiv.toLinearMap :=
    LinearMap.range_comp _ _
  rw [h1, h2, LinearEquiv.rank_map_eq]

/-- In the extended charts at `p` and `f p`, the derivative of the coordinate expression of `f`
at the image of a point `y` has the same rank as the manifold derivative of `f` at `y`. -/
private theorem rank_range_fderivWithin_writtenInExtChartAt [IsManifold I 1 M]
    [IsManifold J 1 N] {p y : M} (hy : y ∈ (chartAt H p).source)
    (hfy : f y ∈ (chartAt G (f p)).source) (hf : MDifferentiableAt I J f y) :
    Module.rank 𝕜 (LinearMap.range (fderivWithin 𝕜 (writtenInExtChartAt I J p f) (range I)
      (extChartAt I p y)).toLinearMap) =
      Module.rank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) := by
  have hysrc : y ∈ (extChartAt I p).source := by rwa [extChartAt_source]
  have hfysrc : f y ∈ (extChartAt J (f p)).source := by rwa [extChartAt_source]
  have hz : extChartAt I p y ∈ (extChartAt I p).target := (extChartAt I p).map_source hysrc
  have hsymm : (extChartAt I p).symm (extChartAt I p y) = y := (extChartAt I p).left_inv hysrc
  -- The three derivatives, viewed as maps between the model spaces.
  let L : E →L[𝕜] F := mfderiv I J f y
  let A : F →L[𝕜] F := mfderiv J 𝓘(𝕜, F) (extChartAt J (f p)) (f y)
  let C : E →L[𝕜] E :=
    mfderivWithin 𝓘(𝕜, E) I (extChartAt I p).symm (range I) (extChartAt I p y)
  have hA : HasMFDerivAt J 𝓘(𝕜, F) (extChartAt J (f p)) (f y) A :=
    (mdifferentiableAt_extChartAt (I := J) hfy).hasMFDerivAt
  have hC : HasMFDerivWithinAt 𝓘(𝕜, E) I (extChartAt I p).symm (range I) (extChartAt I p y) C :=
    (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt
  have hAf : HasMFDerivAt I 𝓘(𝕜, F) (extChartAt J (f p) ∘ f)
      ((extChartAt I p).symm (extChartAt I p y)) (A.comp L) := by
    rw [hsymm]
    exact hA.comp y hf.hasMFDerivAt
  have hD : HasFDerivWithinAt (writtenInExtChartAt I J p f) ((A.comp L).comp C) (range I)
      (extChartAt I p y) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (hAf.comp_hasMFDerivWithinAt _ hC)
  rw [hD.fderivWithin (I.uniqueDiffOn _ (extChartAt_target_subset_range p hz))]
  obtain ⟨eA, heA⟩ := isInvertible_mfderiv_extChartAt (I := J) hfysrc
  obtain ⟨eC, heC⟩ := isInvertible_mfderivWithin_extChartAt_symm hz
  let eA' : F ≃L[𝕜] F := eA
  let eC' : E ≃L[𝕜] E := eC
  have hA' : (eA' : F →L[𝕜] F) = A := heA
  have hC' : (eC' : E →L[𝕜] E) = C := heC
  rw [← hA', ← hC']
  exact rank_range_equiv_comp_comp eA' L eC'

/-- Lower semicontinuity of the rank at a point, with the cardinal-valued rank, for a map that is
`C^1` near the point. -/
private theorem eventually_le_rank_range_mfderiv [CompleteSpace 𝕜] [IsManifold I 1 M]
    [IsManifold J 1 N] {p : M} {r : ℕ} (hfn : ∀ᶠ y in 𝓝 p, ContMDiffAt I J 1 f y)
    (hr : (r : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap)) :
    ∀ᶠ y in 𝓝 p,
      (r : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) := by
  set e := extChartAt I p
  set g := writtenInExtChartAt I J p f
  set D : E → E →L[𝕜] F := fun z ↦ fderivWithin 𝕜 g (range I) z
  have hfp : ContinuousAt f p := hfn.self_of_nhds.continuousAt
  have hgood : ∀ᶠ y in 𝓝 p, ContMDiffAt I J 1 f y ∧ y ∈ (chartAt H p).source ∧
      f y ∈ (chartAt G (f p)).source := by
    filter_upwards [hfn, chart_source_mem_nhds H p,
      hfp.preimage_mem_nhds (chart_source_mem_nhds G (f p))] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hrank : ∀ y, ContMDiffAt I J 1 f y → y ∈ (chartAt H p).source →
      f y ∈ (chartAt G (f p)).source →
      Module.rank 𝕜 (LinearMap.range (D (e y)).toLinearMap) =
        Module.rank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) :=
    fun y h1 h2 h3 ↦ rank_range_fderivWithin_writtenInExtChartAt h2 h3
      (h1.mdifferentiableAt one_ne_zero)
  -- The coordinate expression is `C^1` within `range I` near the image of `p`.
  have hsmooth : ∀ᶠ z in 𝓝[range I] (e p), ContDiffWithinAt 𝕜 1 g (range I) z := by
    have hpre : e.symm ⁻¹' {y | ContMDiffAt I J 1 f y ∧ y ∈ (chartAt H p).source ∧
        f y ∈ (chartAt G (f p)).source} ∈ 𝓝 (e p) :=
      (continuousAt_extChartAt_symm p).preimage_mem_nhds (by rwa [extChartAt_to_inv])
    filter_upwards [extChartAt_target_mem_nhdsWithin p, mem_nhdsWithin_of_mem_nhds hpre]
      with z hz hzgood
    obtain ⟨h1, h2, h3⟩ := hzgood
    have h := ((contMDiffAt_iff_of_mem_source h2 h3).mp h1).2
    rwa [e.right_inv hz] at h
  -- Hence its derivative within `range I` is continuous within `range I` there.
  obtain ⟨V, hVo, hpV, hV⟩ := mem_nhdsWithin.mp hsmooth
  have hcd : ContDiffOn 𝕜 1 g (range I ∩ V) := fun z hz ↦ (hV ⟨hz.2, hz.1⟩).mono inter_subset_left
  have hcont := hcd.continuousOn_fderivWithin (I.uniqueDiffOn.inter hVo) le_rfl
    (e p) ⟨extChartAt_target_subset_range p (mem_extChartAt_target p), hpV⟩
  have heq : fderivWithin 𝕜 g (range I ∩ V) =ᶠ[𝓝 (e p)] D := by
    filter_upwards [hVo.mem_nhds hpV] with z hz
    exact fderivWithin_inter (hVo.mem_nhds hz)
  have hDcont : Tendsto D (𝓝[range I] (e p)) (𝓝 (D (e p))) := by
    have h := hcont.congr_of_eventuallyEq (heq.symm.filter_mono nhdsWithin_le_nhds)
      heq.eq_of_nhds.symm
    rwa [ContinuousWithinAt, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (hVo.mem_nhds hpV))] at h
  -- Lower semicontinuity of the rank of continuous linear maps, pulled back by the chart.
  have hD0 : (r : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range (D (e p)).toLinearMap) := by
    rw [hrank p hgood.self_of_nhds.1 (mem_chart_source H p) (mem_chart_source G (f p))]
    exact hr
  have hev : ∀ᶠ z in 𝓝[range I] (e p),
      (r : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range (D z).toLinearMap) :=
    hDcont.eventually ((isOpen_setOfPred_nat_le_rank r).mem_nhds hD0)
  rw [← map_extChartAt_nhds] at hev
  filter_upwards [hgood, hev] with y ⟨h1, h2, h3⟩ hy
  rwa [← hrank y h1 h2 h3]

/-- **Lower semicontinuity of the rank at a point.** Let `𝕜` be a complete nontrivially normed
field and let `M` and `N` be `C^1` manifolds over `𝕜`, possibly with boundary or corners, `N`
modelled on a finite-dimensional space. If `f : M → N` is `C^1` at every point of a neighbourhood
of `p` and the range of its manifold derivative at `p` has dimension at least `r`, then the range
of its manifold derivative at every point near `p` has dimension at least `r`. -/
theorem eventually_le_finrank_range_mfderiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [IsManifold I 1 M] [IsManifold J 1 N] {p : M} {r : ℕ}
    (hfn : ∀ᶠ y in 𝓝 p, ContMDiffAt I J 1 f y)
    (hr : r ≤ Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap)) :
    ∀ᶠ y in 𝓝 p, r ≤ Module.finrank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) := by
  have key : ∀ y, r ≤ Module.finrank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) ↔
      (r : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) := by
    intro y
    let L : E →L[𝕜] F := mfderiv I J f y
    change r ≤ Module.finrank 𝕜 (LinearMap.range (L : E →ₗ[𝕜] F)) ↔
      (r : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range (L : E →ₗ[𝕜] F))
    rw [← Module.finrank_eq_rank, Nat.cast_le]
  exact (eventually_le_rank_range_mfderiv hfn ((key p).mp hr)).mono fun y hy ↦ (key y).mpr hy

/-- **The points of rank at least `r` form an open set.** Let `𝕜` be a complete nontrivially
normed field and let `M` and `N` be `C^1` manifolds over `𝕜`, possibly with boundary or corners,
`N` modelled on a finite-dimensional space. If `f : M → N` is `C^1`, then for every natural number
`r` the set of points `p` at which the range of the manifold derivative of `f` has dimension at
least `r` is open. -/
theorem ContMDiff.isOpen_setOf_le_finrank_range_mfderiv [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] [IsManifold I 1 M] [IsManifold J 1 N] (hf : ContMDiff I J 1 f)
    (r : ℕ) :
    IsOpen {p : M | r ≤ Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap)} :=
  isOpen_iff_mem_nhds.mpr fun _ hp ↦
    eventually_le_finrank_range_mfderiv (Eventually.of_forall hf) hp

/-- **The rank of a `C^1` map is lower semicontinuous.** Let `𝕜` be a complete nontrivially
normed field and let `M` and `N` be `C^1` manifolds over `𝕜`, possibly with boundary or corners,
`N` modelled on a finite-dimensional space. If `f : M → N` is `C^1`, the function sending a point
to the dimension of the range of the manifold derivative of `f` there is lower semicontinuous. -/
theorem ContMDiff.lowerSemicontinuous_finrank_range_mfderiv [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] [IsManifold I 1 M] [IsManifold J 1 N] (hf : ContMDiff I J 1 f) :
    LowerSemicontinuous fun p ↦
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) :=
  fun _ _ hr ↦ eventually_le_finrank_range_mfderiv (Eventually.of_forall hf)
    (Nat.succ_le_of_lt hr)

/-- **A surjective derivative stays surjective nearby.** Let `𝕜` be a complete nontrivially
normed field and let `M` and `N` be `C^1` manifolds over `𝕜`, possibly with boundary or corners,
`N` modelled on a finite-dimensional space. If `f : M → N` is `C^1` at every point of a
neighbourhood of `p` and its manifold derivative at `p` is surjective, then its manifold derivative
is surjective at every point near `p`. -/
theorem eventually_surjective_mfderiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [IsManifold I 1 M] [IsManifold J 1 N] {p : M} (hfn : ∀ᶠ y in 𝓝 p, ContMDiffAt I J 1 f y)
    (h : Function.Surjective (mfderiv I J f p)) :
    ∀ᶠ y in 𝓝 p, Function.Surjective (mfderiv I J f y) := by
  filter_upwards [eventually_le_finrank_range_mfderiv hfn
    ((surjective_mfderiv_iff_finrank_range_eq f p).mp h).ge] with y hy
  exact (surjective_mfderiv_iff_finrank_range_eq f y).mpr
    (le_antisymm (finrank_range_mfderiv_le_finrank_target f y) hy)

/-- **An injective derivative stays injective nearby.** Let `𝕜` be a complete nontrivially normed
field and let `M` and `N` be `C^1` manifolds over `𝕜`, possibly with boundary or corners, `M`
modelled on a finite-dimensional space. If `f : M → N` is `C^1` at every point of a neighbourhood
of `p` and its manifold derivative at `p` is injective, then its manifold derivative is injective
at every point near `p`. -/
theorem eventually_injective_mfderiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    [IsManifold I 1 M] [IsManifold J 1 N] {p : M}
    (hfn : ∀ᶠ y in 𝓝 p, ContMDiffAt I J 1 f y) (h : Function.Injective (mfderiv I J f p)) :
    ∀ᶠ y in 𝓝 p, Function.Injective (mfderiv I J f y) := by
  have key : ∀ y, Function.Injective (mfderiv I J f y) ↔ (Module.finrank 𝕜 E : Cardinal) ≤
      Module.rank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) := by
    intro y
    let L : E →L[𝕜] F := mfderiv I J f y
    change Function.Injective L ↔
      (Module.finrank 𝕜 E : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range (L : E →ₗ[𝕜] F))
    rw [← Module.finrank_eq_rank, Nat.cast_le, ContinuousLinearMap.injective_iff_finrank_range_eq]
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (LinearMap.finrank_range_le _) h⟩
  exact (eventually_le_rank_range_mfderiv hfn ((key p).mp h)).mono fun y hy ↦ (key y).mpr hy

/-- **The submersion locus is open.** Let `𝕜` be a complete nontrivially normed field and let `M`
and `N` be `C^1` manifolds over `𝕜`, possibly with boundary or corners, `N` modelled on a
finite-dimensional space. If `f : M → N` is `C^1`, the set of points at which its manifold
derivative is surjective is open. -/
theorem ContMDiff.isOpen_setOf_surjective_mfderiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [IsManifold I 1 M] [IsManifold J 1 N] (hf : ContMDiff I J 1 f) :
    IsOpen {p : M | Function.Surjective (mfderiv I J f p)} :=
  isOpen_iff_mem_nhds.mpr fun _ hp ↦ eventually_surjective_mfderiv (Eventually.of_forall hf) hp

/-- **The immersion locus is open.** Let `𝕜` be a complete nontrivially normed field and let `M`
and `N` be `C^1` manifolds over `𝕜`, possibly with boundary or corners, `M` modelled on a
finite-dimensional space. If `f : M → N` is `C^1`, the set of points at which its manifold
derivative is injective is open. -/
theorem ContMDiff.isOpen_setOf_injective_mfderiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    [IsManifold I 1 M] [IsManifold J 1 N] (hf : ContMDiff I J 1 f) :
    IsOpen {p : M | Function.Injective (mfderiv I J f p)} :=
  isOpen_iff_mem_nhds.mpr fun _ hp ↦ eventually_injective_mfderiv (Eventually.of_forall hf) hp
