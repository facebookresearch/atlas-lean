/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import MathlibExt.Analysis.SpecialFunctions.Elliptic.ArgumentPrincipleSteps
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial regularity of coefficients on a strip

Restrict a twice continuously differentiable function to a family of spatial lines.
Only continuity is required of the parameter selecting the line. Periodicity gives
uniform bounds by reduction to a compact rectangle, including for both derivatives.
-/

open Set Filter Topology

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

/-- Jointly continuous fields with two jointly continuous spatial derivatives on
the entire strip `[0,T] × ℝ`. -/
structure Spatial (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  value : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)
  first : ContinuousOn (fun p : ℝ × ℝ => deriv (u p.1) p.2) (Icc 0 T ×ˢ univ)
  second : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) (Icc 0 T ×ˢ univ)
  diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (u t)
  diff' : ∀ t ∈ Icc 0 T, Differentiable ℝ (deriv (u t))

/-- A common upper bound for the absolute values of the field and its first two
spatial derivatives at one time. -/
def SpatialBound (u : ℝ → ℝ → ℝ) (t M : ℝ) :=
  ∀ y, |u t y| ≤ M ∧ |deriv (u t) y| ≤ M ∧ |deriv (deriv (u t)) y| ≤ M

variable {T P : ℝ} {u v : ℝ → ℝ → ℝ}

private theorem line_derivative {G : (ℝ × ℝ) × ℝ → ℝ} (hG : Differentiable ℝ G)
    (p : ℝ × ℝ) (y : ℝ) :
    HasDerivAt (fun z => G (p, z)) (fderiv ℝ G (p, y) (0, 1)) y := by
  exact (hG (p, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y p).prodMk (hasDerivAt_id' y))

/-- A `C²` function of two parameters and one spatial variable, evaluated along any
continuous parameter curve, has jointly continuous spatial derivatives through order
two on `[0,T] × ℝ`. -/
theorem Spatial.family {G : (ℝ × ℝ) × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {p : ℝ → ℝ × ℝ} (hp : Continuous p) (T : ℝ) : Spatial T (fun t y => G (p t, y)) := by
  let F := fun q => fderiv ℝ G q (0, 1)
  have hF : ContDiff ℝ 1 F := (hG.fderiv_right (by norm_num)).clm_apply contDiff_const
  have e (t : ℝ) : deriv (fun y => G (p t, y)) = fun y => F (p t, y) :=
    funext fun _ => (line_derivative (hG.differentiable (by norm_num)) _ _).deriv
  have d (t) (y) := line_derivative (hF.differentiable one_ne_zero) (p t) y
  have hq : Continuous (fun q : ℝ × ℝ => (p q.1, q.2)) :=
    (hp.comp continuous_fst).prodMk continuous_snd
  refine ⟨(hG.continuous.comp hq).continuousOn, ?_, ?_, ?_, ?_⟩
  · simp_rw [e]
    exact (hF.continuous.comp hq).continuousOn
  · simp_rw [e, fun t y => (d t y).deriv]
    exact ((hF.continuous_fderiv_apply one_ne_zero).comp
      (hq.prodMk (continuous_const (y := ((0 : ℝ × ℝ), (1 : ℝ)))))).continuousOn
  · exact fun _ _ _ => (line_derivative (hG.differentiable (by norm_num)) _ _).differentiableAt
  · intro t _
    rw [e]
    exact fun y => (d t y).differentiableAt

private theorem bounded_periodic (hp : 0 < P)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (h : ∀ t ∈ Icc 0 T, Function.Periodic (u t) P) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, |u t y| ≤ M := by
  have hs : Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) P ⊆ Icc 0 T ×ˢ univ := fun _ h => ⟨h.1, trivial⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hu.mono hs)
  refine ⟨max M 0, le_max_right .., fun t ht y => ?_⟩
  have he : u t (toIcoMod hp 0 y) = u t y := by
    rw [← self_sub_toIcoDiv_zsmul hp 0 y]
    exact (h t ht).sub_zsmul_eq _
  rw [← he]
  exact (Real.norm_eq_abs _).symm.le.trans ((hM (t, toIcoMod hp 0 y)
    ⟨ht, Ico_subset_Icc_self (toIcoMod_mem_Ico' hp y)⟩).trans (le_max_left ..))

/-- For `Spatial T u` with a positive common spatial period, there is a single
nonnegative bound for all three orders on the strip. -/
theorem Spatial.periodic_bound (hu : Spatial T u) (hp : 0 < P)
    (h : ∀ t ∈ Icc 0 T, Function.Periodic (u t) P) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, SpatialBound u t M := by
  obtain ⟨A, hA, ha⟩ := bounded_periodic hp hu.value h
  obtain ⟨B, hB, hb⟩ := bounded_periodic (u := fun t => deriv (u t)) hp hu.first
    (fun t ht => (h t ht).deriv)
  obtain ⟨C, hC, hc⟩ := bounded_periodic (u := fun t => deriv (deriv (u t))) hp hu.second
    (fun t ht => (h t ht).deriv.deriv)
  exact ⟨A + B + C, by positivity, fun t ht y =>
    ⟨by linarith [ha t ht y], by linarith [hb t ht y], by linarith [hc t ht y]⟩⟩

/-- `deriv_fun_mul` along a spatial slice of two `Spatial` fields. -/
private theorem product_first (hu : Spatial T u) (hv : Spatial T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (fun x => u t x * v t x) = fun x =>
      deriv (u t) x * v t x + u t x * deriv (v t) x := by
  exact funext fun x => deriv_fun_mul (hu.diff t ht x) (hv.diff t ht x)

private theorem product_second (hu : Spatial T u) (hv : Spatial T v) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : ℝ) : HasDerivAt (deriv (fun y => u t y * v t y))
      (deriv (deriv (u t)) x * v t x + deriv (u t) x * deriv (v t) x +
        (deriv (u t) x * deriv (v t) x + u t x * deriv (deriv (v t)) x)) x := by
  rw [product_first hu hv ht]
  exact (((hu.diff' t ht x).hasDerivAt.mul (hv.diff t ht x).hasDerivAt).add
    ((hu.diff t ht x).hasDerivAt.mul (hv.diff' t ht x).hasDerivAt))

/-- The product of fields with two jointly continuous spatial derivatives again has
this property on the strip. -/
theorem Spatial.mul (hu : Spatial T u) (hv : Spatial T v) :
    Spatial T (fun t x => u t x * v t x) := by
  refine ⟨hu.value.mul hv.value, ?_, ?_, ?_, ?_⟩
  · apply ((hu.first.mul hv.value).add (hu.value.mul hv.first)).congr
    intro p hp
    exact congrFun (product_first hu hv hp.1) p.2
  · apply (((hu.second.mul hv.value).add (hu.first.mul hv.first)).add
      ((hu.first.mul hv.first).add (hu.value.mul hv.second))).congr
    intro p hp
    exact (product_second hu hv hp.1 p.2).deriv
  · exact fun t ht => (hu.diff t ht).mul (hv.diff t ht)
  · exact fun _ ht x => (product_second hu hv ht x).differentiableAt

/-- For two `Spatial` fields on `[0,T] × ℝ` and `t ∈ [0,T]`, if `A` and `B` bound
the respective fields and their first two spatial derivatives at `t`,
then `4 A B` bounds the product through order two at the same time. -/
theorem Spatial.mul_bound (hu : Spatial T u) (hv : Spatial T v) {t A B : ℝ} (ht : t ∈ Icc 0 T)
    (ha : SpatialBound u t A) (hb : SpatialBound v t B) :
    SpatialBound (fun t x => u t x * v t x) t (4 * A * B) := by
  intro x
  obtain ⟨a₀, a₁, a₂⟩ := ha x
  obtain ⟨b₀, b₁, b₂⟩ := hb x
  have hA := (abs_nonneg _).trans a₀
  have hB := (abs_nonneg _).trans b₀
  have h {z w : ℝ} (hz : |z| ≤ A) (hw : |w| ≤ B) : |z * w| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul hz hw (abs_nonneg _) hA
  refine ⟨(h a₀ b₀).trans ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hA hB]
  · rw [product_first hu hv ht]
    exact (abs_add_le ..).trans (by nlinarith [h a₁ b₀, h a₀ b₁, mul_nonneg hA hB])
  · rw [(product_second hu hv ht x).deriv]
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) (abs_add_le ..)).trans
    linarith [h a₂ b₀, h a₁ b₁, h a₀ b₂]

end

end Domains.Biology.CancerGenomics.DetectionDelay
