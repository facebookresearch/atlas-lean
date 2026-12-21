/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Riemannian metrics from smooth pairings of sections

Let `V → M` be a `C^n` real vector bundle of finite rank, with `n ≤ ∞`, over a Hausdorff `C^∞`
manifold `M` with a finite-dimensional model, and let `g x` be a symmetric positive definite
bilinear form on the fiber `V x` for every `x`. This file shows that `g` is a `C^n` Riemannian
metric on `V`, in the sense of Mathlib's `Bundle.ContMDiffRiemannianMetric`, as soon as the
function `x ↦ g x (X x) (Y x)` is `C^n` for every pair of global `C^n` sections `X` and `Y`
(`Bundle.ContMDiffRiemannianMetric.ofContMDiffPairing`), and that this condition is also
necessary (`Bundle.exists_contMDiffRiemannianMetric_inner_eq_iff`). The tangent bundle is the
case `V = TangentSpace I`.

On the way, the same condition gives that `x ↦ g x (s x) (t x)` is `C^n` on any open set on which
the sections `s` and `t` are `C^n` (`Bundle.contMDiffOn_pairing_of_forall_contMDiffSection`): near
each point, a local section agrees with a global one obtained by multiplying it by a bump function.
The smoothness of `g` as a section of the bundle of bilinear forms is then read in a local frame
of the bundle, where its coefficients are pairings of local sections. The boundedness condition
required of each fiber comes from `ContinuousLinearMap.isBounded_setOf_apply_self_lt_one`: on a
finite-dimensional real normed space, the vectors `u` with `B u u < 1` for a positive definite
continuous bilinear form `B` form a bounded set. Conversely, inner products of `C^m` sections for
a `C^m` metric are `C^m` (`Bundle.ContMDiffRiemannianMetric.contMDiff_inner_apply`, with `Within`,
`At` and `On` versions), for any `m`, including `ω`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 2 (the definition of a Riemannian metric and its local description).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle Filter Module Set

open scoped Topology Bundle Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞}

/-- On a finite-dimensional real normed space, the set where a positive definite continuous
bilinear form takes values less than one on the diagonal is bounded. -/
theorem ContinuousLinearMap.isBounded_setOf_apply_self_lt_one {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] (B : G →L[ℝ] G →L[ℝ] ℝ)
    (hB : ∀ u, u ≠ 0 → 0 < B u u) : Bornology.IsBounded {u : G | B u u < 1} := by
  rcases subsingleton_or_nontrivial G with hG | hG
  · exact (Metric.isBounded_closedBall (x := (0 : G)) (r := 0)).subset fun u _ ↦ by
      simp [Subsingleton.elim u 0]
  -- `B u u` has a positive minimum `c` on the unit sphere.
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq G (zero_le_one' ℝ)
  have hcont : Continuous fun u : G ↦ B u u := B.continuous.clm_apply continuous_id
  obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere (0 : G) 1).exists_isMinOn
    ⟨u₀, by simpa using hu₀⟩ hcont.continuousOn
  have hu₁0 : u₁ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u₁, hu₁⟩
  have hc : 0 < B u₁ u₁ := hB u₁ hu₁0
  -- Hence `B u u ≥ c ‖u‖ ^ 2`.
  have key (u : G) : B u₁ u₁ * ‖u‖ ^ 2 ≤ B u u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hnorm : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : G) 1 := by
      simp [norm_smul, hnorm.ne']
    have h : B u₁ u₁ ≤ B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := hmin hmem
    simp only [map_smul, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply] at h
    have h' : B u₁ u₁ * (‖u‖ ^ 2) ≤ ‖u‖⁻¹ * (‖u‖⁻¹ * B u u) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have h'' : ‖u‖⁻¹ * (‖u‖⁻¹ * B u u) * ‖u‖ ^ 2 = B u u := by
      field_simp
    linarith
  refine (Metric.isBounded_closedBall (x := (0 : G)) (r := Real.sqrt (B u₁ u₁)⁻¹)).subset ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg u) (by positivity)]
  have h1 : B u₁ u₁ * ‖u‖ ^ 2 < 1 := (key u).trans_lt hu
  calc ‖u‖ ^ 2 = (B u₁ u₁)⁻¹ * (B u₁ u₁ * ‖u‖ ^ 2) := by field_simp
    _ ≤ (B u₁ u₁)⁻¹ * 1 := by gcongr
    _ = (B u₁ u₁)⁻¹ := mul_one _

namespace Bundle

/-! ### Pairings of local sections -/

section Local

variable [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- A section that is `C^n` on an open set `U` agrees near each point of `U` with a global `C^n`
section, namely its product with a smooth bump function supported in `U`. -/
private theorem exists_contMDiffSection_eventuallyEq {s : (x : M) → V x} {U : Set M}
    (hU : IsOpen U) (hs : CMDiff[U] n (T% s)) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ S : Cₛ^n⟮I; F, V⟯, ∀ᶠ y in 𝓝 x₀, S y = s y := by
  obtain ⟨f, -, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 (hU.mem_nhds hx₀)
  refine ⟨⟨(f : M → ℝ) • s, ((f.contMDiff).of_le (by exact_mod_cast le_top)).contMDiffOn
    |>.smul_section_of_tsupport hU hf hs⟩, ?_⟩
  filter_upwards [f.eventuallyEq_one] with y hy
  change f y • s y = s y
  rw [hy, Pi.one_apply, one_smul]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- Let `V` be a real vector bundle over a Hausdorff `C^∞` manifold `M` with a finite-dimensional
model, let `n ≤ ∞`, and let `g x` be a bilinear form on `V x` for every `x`. Suppose that
`x ↦ g x (X x) (Y x)` is `C^n` for all global `C^n` sections `X` and `Y` of `V`. Then for every
open set `U` and all sections `s` and `t` that are `C^n` on `U`, the function `x ↦ g x (s x) (t x)`
is `C^n` on `U`. -/
theorem contMDiffOn_pairing_of_forall_contMDiffSection {g : ∀ x, LinearMap.BilinForm ℝ (V x)}
    (hg : ∀ X Y : Cₛ^n⟮I; F, V⟯, CMDiff n (fun x ↦ g x (X x) (Y x))) {U : Set M}
    (hU : IsOpen U) {s t : (x : M) → V x} (hs : CMDiff[U] n (T% s)) (ht : CMDiff[U] n (T% t)) :
    CMDiff[U] n (fun x ↦ g x (s x) (t x)) := by
  intro y hy
  obtain ⟨S, hS⟩ := exists_contMDiffSection_eventuallyEq (I := I) hU hs hy
  obtain ⟨T, hT⟩ := exists_contMDiffSection_eventuallyEq (I := I) hU ht hy
  refine ((hg S T y).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hS, hT] with z hzS hzT
  rw [hzS, hzT]

end Local

section Inner

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

variable {m : WithTop ℕ∞} (g : ContMDiffRiemannianMetric I m F V) {X Y : (x : M) → V x}
  {s : Set M} {x : M}

/-- Let `g` be a `C^m` Riemannian metric on a real vector bundle `V`. If two sections `X` and `Y`
of `V` are `C^m` within a set `s` at `x`, then so is `x ↦ g.inner x (X x) (Y x)`. -/
theorem ContMDiffRiemannianMetric.contMDiffWithinAt_inner_apply
    (hX : CMDiffAt[s] m (T% X) x) (hY : CMDiffAt[s] m (T% Y) x) :
    CMDiffAt[s] m (fun x ↦ g.inner x (X x) (Y x)) x := by
  have h : ContMDiffWithinAt I (I.prod 𝓘(ℝ)) m
      (fun y ↦ TotalSpace.mk' ℝ (E := Trivial M ℝ) y (g.inner y (X y) (Y y))) s x :=
    ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F) (g.contMDiff x).contMDiffWithinAt
      hX hY
  simp only [contMDiffWithinAt_totalSpace_iff] at h
  exact h.2

/-- Let `g` be a `C^m` Riemannian metric on a real vector bundle `V`. If two sections `X` and `Y`
of `V` are `C^m` at `x`, then so is `x ↦ g.inner x (X x) (Y x)`. -/
theorem ContMDiffRiemannianMetric.contMDiffAt_inner_apply (hX : CMDiffAt m (T% X) x)
    (hY : CMDiffAt m (T% Y) x) : CMDiffAt m (fun x ↦ g.inner x (X x) (Y x)) x :=
  g.contMDiffWithinAt_inner_apply hX hY

/-- Let `g` be a `C^m` Riemannian metric on a real vector bundle `V`. If two sections `X` and `Y`
of `V` are `C^m` on a set `s`, then so is `x ↦ g.inner x (X x) (Y x)`. -/
theorem ContMDiffRiemannianMetric.contMDiffOn_inner_apply (hX : CMDiff[s] m (T% X))
    (hY : CMDiff[s] m (T% Y)) : CMDiff[s] m (fun x ↦ g.inner x (X x) (Y x)) :=
  fun x hx ↦ g.contMDiffWithinAt_inner_apply (hX x hx) (hY x hx)

/-- Let `g` be a `C^m` Riemannian metric on a real vector bundle `V`. Then the inner product
`x ↦ g.inner x (X x) (Y x)` of two `C^m` sections `X` and `Y` of `V` is a `C^m` function. -/
theorem ContMDiffRiemannianMetric.contMDiff_inner_apply (hX : CMDiff m (T% X))
    (hY : CMDiff m (T% Y)) : CMDiff m (fun x ↦ g.inner x (X x) (Y x)) :=
  fun x ↦ g.contMDiffAt_inner_apply (hX x) (hY x)

end Inner

/-! ### Fiberwise continuity and boundedness -/

variable [FiniteDimensional ℝ F]

/-- The continuous bilinear map on the fiber `V x` defined by a bilinear form on it. -/
private noncomputable def fiberCLM (g : ∀ x, LinearMap.BilinForm ℝ (V x)) (x : M) :
    V x →L[ℝ] V x →L[ℝ] ℝ :=
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  (g x).toContinuousBilinearMap

private theorem fiberCLM_apply (g : ∀ x, LinearMap.BilinForm ℝ (V x)) (x : M) (v w : V x) :
    fiberCLM (F := F) g x v w = g x v w :=
  rfl

/-- The set of vectors of a fiber on which a positive definite bilinear form takes values less
than one on the diagonal is von Neumann bounded. -/
private theorem isVonNBounded_fiberCLM (g : ∀ x, LinearMap.BilinForm ℝ (V x))
    (hpos : ∀ x v, v ≠ 0 → 0 < g x v v) (x : M) :
    Bornology.IsVonNBounded ℝ {v : V x | fiberCLM (F := F) g x v v < 1} := by
  let e := VectorBundle.continuousLinearEquivAt ℝ F V x
  let B : F →L[ℝ] F →L[ℝ] ℝ :=
    ((g x).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).toContinuousBilinearMap
  have hB (u : F) (hu : u ≠ 0) : 0 < B u u := hpos x _ (by simpa using hu)
  have hS : {v : V x | fiberCLM (F := F) g x v v < 1} = e.symm '' {u | B u u < 1} := by
    ext v
    constructor
    · intro hv
      exact ⟨e v, by simpa [B, fiberCLM_apply] using hv, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [B, fiberCLM_apply] using hu
  rw [hS]
  exact (NormedSpace.isVonNBounded_of_isBounded ℝ
    (B.isBounded_setOf_apply_self_lt_one hB)).image (e.symm : F →L[ℝ] V x)

/-! ### Smoothness of the family of bilinear forms -/

variable [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ContMDiffVectorBundle n F V I]

/-- If the pairings of global `C^n` sections are `C^n`, then the family of continuous bilinear
maps defined by `g` is a `C^n` section of the bundle of bilinear forms on `V`. It is read in the
frame given by a trivialization of the bundle's atlas, where its coefficients are pairings of the
frame sections. -/
private theorem contMDiff_fiberCLM {g : ∀ x, LinearMap.BilinForm ℝ (V x)}
    (hg : ∀ X Y : Cₛ^n⟮I; F, V⟯, CMDiff n (fun x ↦ g x (X x) (Y x))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (fiberCLM (F := F) g x)) := by
  classical
  let : SMul ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  set e := trivializationAt F V x₀ with he
  let b := Module.finBasis ℝ F
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  -- The constant bilinear forms `(a, a') ↦ aᵢ a'ⱼ` on `F`, in the coordinates of `b`.
  let c : Fin (finrank ℝ F) → F →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  let B : Fin (finrank ℝ F) → Fin (finrank ℝ F) → F →L[ℝ] F →L[ℝ] ℝ := fun i j ↦
    (c i).smulRight (c j)
  have hB (i j : Fin (finrank ℝ F)) (a a' : F) : B i j a a' = b.repr a i * b.repr a' j := by
    simp [B, c]
  -- The pairings of the frame sections are `C^n` near `x₀`.
  have hG (i j : Fin (finrank ℝ F)) :
      CMDiffAt n (fun x ↦ g x (e.localFrame b i x) (e.localFrame b j x)) x₀ :=
    (contMDiffOn_pairing_of_forall_contMDiffSection (I := I) hg e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet (n := n) b i)
      (e.contMDiffOn_localFrame_baseSet (n := n) b j)).contMDiffAt
      (e.open_baseSet.mem_nhds hx₀)
  -- Read in the trivialization, `g` is the combination of the `B i j` with these coefficients.
  have hexp (x : M) (hx : x ∈ e.baseSet) (a : F) :
      e.symm x a = ∑ i, b.repr a i • e.localFrame b i x := by
    rw [← e.linearEquivAt_symm_apply (R := ℝ) x hx]
    conv_lhs => rw [← b.sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, e.localFrame_apply_of_mem_baseSet b hx]
    rfl
  have hR (x : M) (hx : x ∈ e.baseSet) (a a' : F) :
      ContinuousLinearMap.inCoordinates F V (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] ℝ) x₀ x x₀ x
        (fiberCLM (F := F) g x) a a' = g x (e.symm x a) (e.symm x a') := by
    rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ _)]
    simp [fiberCLM_apply, he]
  have hEq : (fun x ↦ ContinuousLinearMap.inCoordinates F V (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] ℝ) x₀ x x₀ x (fiberCLM (F := F) g x)) =ᶠ[𝓝 x₀]
      (fun x ↦ ∑ i, ∑ j, g x (e.localFrame b i x) (e.localFrame b j x) • B i j) := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    ext a a'
    rw [hR x hx a a', hexp x hx a, hexp x hx a']
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    simp only [sum_apply, smul_apply, smul_eq_mul, hB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hEq
  exact contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦
    (hG i j).smul contMDiffAt_const

/-! ### The metric -/

/-- Let `V` be a `C^n` real vector bundle of finite rank, with `n ≤ ∞`, over a Hausdorff `C^∞`
manifold `M` with a finite-dimensional model, and let `g x` be a symmetric positive definite
bilinear form on `V x` for every `x`, such that `x ↦ g x (X x) (Y x)` is `C^n` for all global
`C^n` sections `X` and `Y` of `V`. This is the `C^n` Riemannian metric on `V` whose inner product
on `V x` is `g x`. -/
@[no_expose] noncomputable def ContMDiffRiemannianMetric.ofContMDiffPairing
    (g : ∀ x, LinearMap.BilinForm ℝ (V x)) (hsymm : ∀ x v w, g x v w = g x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < g x v v)
    (hg : ∀ X Y : Cₛ^n⟮I; F, V⟯, CMDiff n (fun x ↦ g x (X x) (Y x))) :
    ContMDiffRiemannianMetric I n F V where
  inner := fiberCLM g
  symm x v w := hsymm x v w
  pos x v hv := hpos x v hv
  isVonNBounded := isVonNBounded_fiberCLM g hpos
  contMDiff := contMDiff_fiberCLM hg

/-- The inner product of `ContMDiffRiemannianMetric.ofContMDiffPairing g` on the fiber `V x` is
`g x`. -/
@[simp]
theorem ContMDiffRiemannianMetric.ofContMDiffPairing_inner_apply
    (g : ∀ x, LinearMap.BilinForm ℝ (V x)) (hsymm : ∀ x v w, g x v w = g x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < g x v v)
    (hg : ∀ X Y : Cₛ^n⟮I; F, V⟯, CMDiff n (fun x ↦ g x (X x) (Y x))) (x : M) (v w : V x) :
    (ofContMDiffPairing g hsymm hpos hg).inner x v w = g x v w := by
  rfl

/-- Let `V` be a `C^n` real vector bundle of finite rank, with `n ≤ ∞`, over a Hausdorff `C^∞`
manifold `M` with a finite-dimensional model, and let `g x` be a bilinear form on `V x` for every
`x`. There is a `C^n` Riemannian metric on `V` whose inner product on each fiber `V x` is `g x` if
and only if every `g x` is symmetric and positive definite and `x ↦ g x (X x) (Y x)` is `C^n` for
all global `C^n` sections `X` and `Y` of `V`. -/
theorem exists_contMDiffRiemannianMetric_inner_eq_iff (g : ∀ x, LinearMap.BilinForm ℝ (V x)) :
    (∃ g' : ContMDiffRiemannianMetric I n F V, ∀ x v w, g'.inner x v w = g x v w) ↔
      (∀ x v w, g x v w = g x w v) ∧ (∀ x v, v ≠ 0 → 0 < g x v v) ∧
        ∀ X Y : Cₛ^n⟮I; F, V⟯, CMDiff n (fun x ↦ g x (X x) (Y x)) := by
  constructor
  · rintro ⟨g', hg'⟩
    refine ⟨fun x v w ↦ by rw [← hg', ← hg', g'.symm], fun x v hv ↦ ?_, fun X Y ↦ ?_⟩
    · rw [← hg']
      exact g'.pos x v hv
    · simpa only [hg'] using g'.contMDiff_inner_apply X.contMDiff Y.contMDiff
  · rintro ⟨hsymm, hpos, hg⟩
    exact ⟨_, ContMDiffRiemannianMetric.ofContMDiffPairing_inner_apply g hsymm hpos hg⟩

end Bundle
