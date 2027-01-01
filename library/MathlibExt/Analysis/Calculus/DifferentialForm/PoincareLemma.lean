/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Poincaré lemma on star-shaped open sets

Let `E` and `F` be real normed spaces, `F` complete, and let `U ⊆ E` be an open set that is
star-shaped about a point `a` (`StarConvex ℝ a U`). Differential forms are Mathlib's: a `k`-form is
a map `E → E [⋀^Fin k]→L[ℝ] F`, and `extDeriv` is the exterior derivative. For a `(k + 1)`-form `ω`
define the *radial homotopy* `DifferentialForm.radialHomotopy a ω`, the `k`-form
`x ↦ ∫ t in 0..1, t ^ k • (ω (a + t • (x - a))).curryLeft (x - a)`. If `ω` is continuous on `U`
and `x ∈ U`, then by `StarConvex.radialHomotopy_apply`,
`(Kω)(x)(v₁, …, v_k) = ∫₀¹ t ^ k ω(a + t (x - a))(x - a, v₁, …, v_k) dt`.

We prove:

* if `ω` is `Cⁿ` on `U`, so is `radialHomotopy a ω` (`StarConvex.contDiffOn_radialHomotopy`);
* if `ω` is `C¹` on `U`, then on `U`,
  `extDeriv (radialHomotopy a ω) + radialHomotopy a (extDeriv ω) = ω`
  (`StarConvex.extDeriv_radialHomotopy_add_radialHomotopy_extDeriv`), with no closedness
  assumption; for `0`-forms `f` the corresponding identity is
  `radialHomotopy a (extDeriv f) x = f x - f a` (`StarConvex.radialHomotopy_extDeriv_eq_sub`);
* **the Poincaré lemma**: a `Cⁿ` (`n ≥ 1`) form of positive degree whose exterior derivative
  vanishes on `U` is, on `U`, the exterior derivative of a `Cⁿ` form, namely of its radial homotopy
  (`StarConvex.exists_contDiffOn_extDeriv_eq_of_extDeriv_eq_zero`).

On the whole space these give `DifferentialForm.extDeriv_radialHomotopy_add_radialHomotopy_extDeriv`
and `DifferentialForm.exists_contDiff_extDeriv_eq_of_extDeriv_eq_zero`.

The same statements hold for forms on the open set `U` itself, in the identity chart of
`MathlibExt/AlgebraicGeometry/ManifoldDifferentialForms.lean` (forms `RoughForm ℝ V V U p`,
smoothness `IsSmooth`, exterior derivative `exteriorDerivative`). For such a form,
`DifferentialForm.radialHomotopyOn a α` is the radial homotopy of its extension by zero
(`DifferentialForm.extendByZero`), restricted to `U`; only the values on `U` enter. Then:

* `StarConvex.isSmooth_radialHomotopyOn`: if `α` is smooth, so is `radialHomotopyOn a α`;
* `StarConvex.exteriorDerivative_radialHomotopyOn_add`: if `α` is `C¹` (its extension by zero is
  `C¹` on `U`; in particular, if `α` is smooth),
  `exteriorDerivative (radialHomotopyOn a α) + radialHomotopyOn a (exteriorDerivative α) = α`;
* `StarConvex.exteriorDerivative_radialHomotopyOn_of_exteriorDerivative_eq_zero`: if moreover
  `exteriorDerivative α = 0`, then `exteriorDerivative (radialHomotopyOn a α) = α`;
* `StarConvex.radialHomotopyOn_exteriorDerivative_eq_sub`: for a `C¹` (in particular, a smooth)
  `0`-form `f`, `radialHomotopyOn a (exteriorDerivative f) x = f x - f a`.

For a smooth form, the `C¹` hypothesis of the last three follows from
`DifferentialForm.isSmooth_iff_contDiffOn_extendByZero`.

Mathlib's `Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean` proves the degree-one case
on convex sets, for `1`-forms written as maps `E → E →L[𝕜] F` and closedness expressed by symmetry
of the derivative; here forms of every degree are Mathlib's alternating-map-valued forms with
`extDeriv`, and the domain is star-shaped.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Lemma B.14 (the Poincaré lemma).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set ContinuousAlternatingMap intervalIntegral
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}

namespace DifferentialForm

/-- The *radial homotopy* of a `(k + 1)`-form `ω` centred at `a`: the `k`-form
`x ↦ ∫ t in 0..1, t ^ k • (ω (a + t • (x - a))).curryLeft (x - a)`. For `x ∈ U`, when `U` is
star-shaped about `a` and `ω` is continuous on `U`, its value at `x` on vectors `v₁, …, v_k` is
`∫ t in 0..1, t ^ k • ω (a + t • (x - a)) (x - a, v₁, …, v_k)`
(`StarConvex.radialHomotopy_apply`). -/
def radialHomotopy (a : E) (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) (x : E) :
    E [⋀^Fin k]→L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, t ^ k • (ω (a + t • (x - a))).curryLeft (x - a)

end DifferentialForm

open DifferentialForm

/- The helpers below build `curryLeft` as a bounded linear map directly: going through
`ContinuousAlternatingMap.curryLeftLI` leaves instance paths on the space of continuous linear maps
that do not unify with the normed-space instances expected by the calculus lemmas used here. -/

omit [CompleteSpace F] in
/-- Currying the first argument is a bounded linear map. -/
private theorem isBoundedLinearMap_curryLeft :
    IsBoundedLinearMap ℝ fun W : E [⋀^Fin (k + 1)]→L[ℝ] F => W.curryLeft :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨1, one_pos, fun W => by simp⟩⟩

omit [CompleteSpace F] in
private theorem contDiff_curryLeft {n : ℕ∞} :
    ContDiff ℝ n fun W : E [⋀^Fin (k + 1)]→L[ℝ] F => W.curryLeft :=
  isBoundedLinearMap_curryLeft.contDiff

omit [CompleteSpace F] in
private theorem continuous_curryLeft :
    Continuous fun W : E [⋀^Fin (k + 1)]→L[ℝ] F => W.curryLeft :=
  (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := k)).continuous

omit [CompleteSpace F] in
/-- Inserting the first argument at the front, with the alternating sign. -/
private theorem sum_neg_one_pow_smul_map_vecCons_removeNth (W : E [⋀^Fin (k + 1)]→L[ℝ] F)
    (v : Fin (k + 1) → E) :
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • W (Matrix.vecCons (v i) (i.removeNth v)) =
      (k + 1) • W v := by
  have h : ∀ i : Fin (k + 1),
      (-1 : ℤ) ^ (i : ℕ) • W (Matrix.vecCons (v i) (i.removeNth v)) = W v := by
    intro i
    rw [← W.neg_one_pow_smul_map_insertNth i, Fin.insertNth_self_removeNth, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  simp [h]

omit [CompleteSpace F] in
/-- Expanding an `alternatizeUncurryFin` on a tuple with a prepended vector. -/
private theorem alternatizeUncurryFin_vecCons (D : E →L[ℝ] E [⋀^Fin (k + 1)]→L[ℝ] F) (r : E)
    (v : Fin (k + 1) → E) :
    alternatizeUncurryFin D (Matrix.vecCons r v) =
      D r v - ∑ i : Fin (k + 1),
        (-1 : ℤ) ^ (i : ℕ) • D (v i) (Matrix.vecCons r (i.removeNth v)) := by
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have h0 : Fin.removeNth (0 : Fin (k + 2)) (Matrix.vecCons r v) = v := by
    rw [Fin.removeNth_zero]; rfl
  have hs : ∀ i : Fin (k + 1), Fin.removeNth i.succ (Matrix.vecCons r v) =
      Matrix.vecCons r (i.removeNth v) := fun i => Fin.cons_comp_succ_succAbove r v i
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, h0, Fin.val_succ, pow_succ,
    Matrix.cons_val_succ, hs, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The map `W ↦ W.curryLeft r`, as a continuous linear map. -/
private def curryLeftAt (r : E) :
    (E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F :=
  (ContinuousLinearMap.apply ℝ _ r).comp isBoundedLinearMap_curryLeft.toContinuousLinearMap

omit [CompleteSpace F] in
private theorem curryLeftAt_apply (r : E) (W : E [⋀^Fin (k + 1)]→L[ℝ] F) :
    curryLeftAt r W = W.curryLeft r :=
  rfl

omit [CompleteSpace F] in
/-- The pointwise identity behind the homotopy formula: for the value `W` and derivative `D` of a
`(k + 1)`-form at a point, a vector `r` and a time `t`, the integrand of `d (K ω) + K (d ω)` is the
`t`-derivative of `t ^ (k + 1) • W v`. -/
private theorem homotopy_integrand_eq (W : E [⋀^Fin (k + 1)]→L[ℝ] F)
    (D : E →L[ℝ] E [⋀^Fin (k + 1)]→L[ℝ] F) (r : E) (v : Fin (k + 1) → E) (t : ℝ) :
    alternatizeUncurryFin (t ^ k • (W.curryLeft + t • (curryLeftAt r).comp D)) v +
        t ^ (k + 1) • alternatizeUncurryFin D (Matrix.vecCons r v) =
      ((k + 1 : ℕ) * t ^ k) • W v + t ^ (k + 1) • D r v := by
  rw [alternatizeUncurryFin_vecCons, alternatizeUncurryFin_apply]
  simp only [_root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, curryLeftAt_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    curryLeft_apply_apply, smul_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • t ^ k • W (Matrix.vecCons (v i) (i.removeNth v))
      = ((k + 1 : ℕ) * t ^ k) • W v := by
    simp_rw [smul_comm ((-1 : ℤ) ^ _) (t ^ k)]
    rw [← Finset.smul_sum, sum_neg_one_pow_smul_map_vecCons_removeNth, mul_smul]
    norm_cast
    exact smul_comm _ _ _
  rw [h1]
  simp_rw [smul_comm ((-1 : ℤ) ^ _) (t ^ k), smul_comm ((-1 : ℤ) ^ _) t, ← Finset.smul_sum,
    smul_sub, smul_smul, ← pow_succ]
  abel

namespace StarConvex

variable {a : E} {U : Set E} {ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem mapsTo_segment (hs : StarConvex ℝ a U) :
    MapsTo (fun p : E × ℝ => a + p.2 • (p.1 - a)) (U ×ˢ Icc 0 1) U :=
  fun _ hp => hs.add_smul_sub_mem hp.1 hp.2.1 hp.2.2

omit [CompleteSpace F] in
/-- The integrand of the radial homotopy is jointly `Cⁿ` on `U × [0, 1]`. -/
private theorem contDiffOn_integrand (hs : StarConvex ℝ a U) {n : ℕ∞}
    (hω : ContDiffOn ℝ n ω U) :
    ContDiffOn ℝ n (Function.uncurry fun (x : E) (t : ℝ) =>
      t ^ k • (ω (a + t • (x - a))).curryLeft (x - a)) (U ×ˢ Icc 0 1) := by
  have hφ : ContDiff ℝ n (fun p : E × ℝ => a + p.2 • (p.1 - a)) := by fun_prop
  have h1 : ContDiffOn ℝ n (fun p : E × ℝ => (ω (a + p.2 • (p.1 - a))).curryLeft)
      (U ×ˢ Icc 0 1) :=
    contDiff_curryLeft.comp_contDiffOn (hω.comp hφ.contDiffOn hs.mapsTo_segment)
  have h2 : ContDiffOn ℝ n (fun p : E × ℝ => p.1 - a) (U ×ˢ Icc 0 1) := by fun_prop
  have h3 : ContDiffOn ℝ n (fun p : E × ℝ => p.2 ^ k) (U ×ˢ Icc 0 1) := by fun_prop
  exact h3.smul (h1.clm_apply h2)

omit [CompleteSpace F] in
/-- **Smoothness of the radial homotopy.** Let `U` be an open subset of a real normed space `E`,
star-shaped about `a`. If a `(k + 1)`-form `ω` is `Cⁿ` on `U`, then so is the `k`-form
`radialHomotopy a ω`. -/
theorem contDiffOn_radialHomotopy (hU : IsOpen U) (hs : StarConvex ℝ a U) {n : ℕ∞}
    (hω : ContDiffOn ℝ n ω U) : ContDiffOn ℝ n (radialHomotopy a ω) U := by
  have h := hs.contDiffOn_integrand hω
  rw [← uIcc_of_le zero_le_one] at h
  exact h.parametric_intervalIntegral (μ := MeasureTheory.volume) hU

/-- Let `F` be complete. On a star-shaped `U`, the value of the radial homotopy of a form `ω` that
is continuous on `U` is the integral of the values: for `x ∈ U` and vectors `v`,
`radialHomotopy a ω x v = ∫ t in 0..1, t ^ k • ω (a + t • (x - a)) (Matrix.vecCons (x - a) v)`. -/
theorem radialHomotopy_apply (hs : StarConvex ℝ a U) (hω : ContinuousOn ω U) {x : E}
    (hx : x ∈ U) (v : Fin k → E) :
    radialHomotopy a ω x v =
      ∫ t in (0 : ℝ)..1, t ^ k • ω (a + t • (x - a)) (Matrix.vecCons (x - a) v) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ k • (ω (a + t • (x - a))).curryLeft (x - a))
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hφ : ContinuousOn (fun t : ℝ => a + t • (x - a)) (Icc 0 1) := by fun_prop
    have hmaps : MapsTo (fun t : ℝ => a + t • (x - a)) (Icc 0 1) U :=
      fun t ht => hs.add_smul_sub_mem hx ht.1 ht.2
    exact (continuousOn_pow k).smul
      ((continuous_curryLeft.comp_continuousOn (hω.comp hφ hmaps)).clm_apply
        continuousOn_const)
  have := (ContinuousAlternatingMap.apply ℝ E F v).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume))
  simpa [radialHomotopy] using this.symm

omit [CompleteSpace F] in
/-- The `x`-derivative of the integrand of the radial homotopy. -/
private theorem hasFDerivAt_integrand {x : E} {t : ℝ}
    (hd : HasFDerivAt ω (fderiv ℝ ω (a + t • (x - a))) (a + t • (x - a))) :
    HasFDerivAt (fun y => t ^ k • (ω (a + t • (y - a))).curryLeft (y - a))
      (t ^ k • ((ω (a + t • (x - a))).curryLeft +
        t • (curryLeftAt (x - a)).comp (fderiv ℝ ω (a + t • (x - a))))) x := by
  set B := (isBoundedLinearMap_curryLeft (E := E) (F := F) (k := k)).toContinuousLinearMap
  have hφ : HasFDerivAt (fun y : E => a + t • (y - a)) (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const a).const_smul t).const_add a
  have hc : HasFDerivAt (fun y => B (ω (a + t • (y - a))))
      (B.comp ((fderiv ℝ ω (a + t • (x - a))).comp (t • ContinuousLinearMap.id ℝ E))) x :=
    B.hasFDerivAt.comp x (hd.comp x hφ)
  have hu : HasFDerivAt (fun y : E => y - a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  refine (hc.clm_apply hu).const_smul (t ^ k) |>.congr_fderiv ?_
  ext w u
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, map_smul, curryLeftAt_apply]
  rfl

/-- **The radial homotopy formula.** Let `U` be an open subset of a real normed space `E`,
star-shaped about `a`, let `F` be a complete real normed space, and let `ω` be a `(k + 1)`-form
on `E` with values in `F` that is `C¹` on `U`. Then for every `x ∈ U`,
`extDeriv (radialHomotopy a ω) x + radialHomotopy a (extDeriv ω) x = ω x`. -/
theorem extDeriv_radialHomotopy_add_radialHomotopy_extDeriv (hU : IsOpen U)
    (hs : StarConvex ℝ a U) (hω : ContDiffOn ℝ 1 ω U) {x : E} (hx : x ∈ U) :
    extDeriv (radialHomotopy a ω) x + radialHomotopy a (extDeriv ω) x = ω x := by
  set r := x - a with hr
  set φ : ℝ → E := fun t => a + t • r with hφdef
  have hφU : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ U := fun t ht => hs.add_smul_sub_mem hx ht.1 ht.2
  have hφc : Continuous φ := by fun_prop
  have hd : ∀ y ∈ U, HasFDerivAt ω (fderiv ℝ ω y) y := fun y hy =>
    ((hω.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  have hcD : ContinuousOn (fderiv ℝ ω) U := hω.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcω : ContinuousOn (fun t => ω (φ t)) (Icc 0 1) :=
    hω.continuousOn.comp hφc.continuousOn hφU
  have hcDφ : ContinuousOn (fun t => fderiv ℝ ω (φ t)) (Icc 0 1) :=
    hcD.comp hφc.continuousOn hφU
  have hdω : ContinuousOn (extDeriv ω) U :=
    (alternatizeUncurryFinCLM ℝ E F).continuous.comp_continuousOn hcD
  -- The derivative of the radial homotopy at `x`.
  set T : ℝ → E →L[ℝ] E [⋀^Fin k]→L[ℝ] F := fun t =>
    t ^ k • ((ω (φ t)).curryLeft + t • (curryLeftAt r).comp (fderiv ℝ ω (φ t))) with hTdef
  have hTc : ContinuousOn T (Icc 0 1) := by
    refine (continuousOn_pow k).smul ((continuous_curryLeft.comp_continuousOn hcω).add
      (continuousOn_id.smul ?_))
    exact (continuous_const.clm_comp continuous_id).comp_continuousOn hcDφ
  have hint1 := hs.contDiffOn_integrand (n := 1) hω
  rw [← uIcc_of_le zero_le_one] at hint1
  have hKd : DifferentiableAt ℝ (radialHomotopy a ω) x :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (hU.mem_nhds hx) hint1).differentiableAt
  -- Directional derivatives of the radial homotopy, evaluated on a tuple.
  have hS : ∀ (w : Fin k → E) (u : E),
      fderiv ℝ (fun y => radialHomotopy a ω y w) x u = ∫ t in (0 : ℝ)..1, T t u w := by
    intro w u
    set h : E → ℝ → F := fun y t =>
      ContinuousAlternatingMap.apply ℝ E F w
        (t ^ k • (ω (a + t • (y - a))).curryLeft (y - a)) with hh
    have hloc : (fun y => radialHomotopy a ω y w) =ᶠ[𝓝 x]
        fun y => ∫ t in (0 : ℝ)..1, h y t := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hs.radialHomotopy_apply hω.continuousOn hy]
      rfl
    have hcd := (ContinuousAlternatingMap.apply ℝ E F w).contDiff.comp_contDiffOn hint1
    have hderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f := h)
      (μ := MeasureTheory.volume) (hU.mem_nhds hx) hcd
    have hSeq : ∀ t ∈ uIcc (0 : ℝ) 1,
        fderiv ℝ (fun y => h y t) x = (ContinuousAlternatingMap.apply ℝ E F w).comp (T t) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact ((ContinuousAlternatingMap.apply ℝ E F w).hasFDerivAt.comp x
        (hasFDerivAt_integrand (hd _ (hφU t ht)))).fderiv
    have hSc : ContinuousOn (fun t => (ContinuousAlternatingMap.apply ℝ E F w).comp (T t))
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.clm_comp hTc
    rw [hloc.fderiv_eq, hderiv.fderiv, integral_congr hSeq]
    have := (ContinuousLinearMap.apply ℝ F u).intervalIntegral_comp_comm
      (hSc.intervalIntegrable (μ := MeasureTheory.volume))
    simpa using this.symm
  ext v
  rw [ContinuousAlternatingMap.add_apply, extDeriv_apply hKd]
  simp only [hS]
  have hTvc : ∀ (u : E) (w : Fin k → E), ContinuousOn (fun t => T t u w) (uIcc 0 1) := by
    intro u w
    rw [uIcc_of_le zero_le_one]
    exact (continuous_eval_const w).comp_continuousOn
      ((continuous_eval_const u).comp_continuousOn hTc)
  have hA : ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        ∫ t in (0 : ℝ)..1, T t (v i) (i.removeNth v) =
      ∫ t in (0 : ℝ)..1, alternatizeUncurryFin (T t) v := by
    simp only [alternatizeUncurryFin_apply]
    rw [intervalIntegral.integral_finsetSum
      (f := fun (i : Fin (k + 1)) (t : ℝ) => (-1 : ℤ) ^ (i : ℕ) • T t (v i) (i.removeNth v))
      fun i _ => ((hTvc (v i) (i.removeNth v)).const_smul ((-1 : ℤ) ^ (i : ℕ))).intervalIntegrable]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Int.cast_smul_eq_zsmul ℝ ((-1 : ℤ) ^ (i : ℕ))]
    rw [intervalIntegral.integral_smul]
  have hAc : ContinuousOn (fun t => alternatizeUncurryFin (T t) v) (uIcc 0 1) := by
    simp only [alternatizeUncurryFin_apply]
    exact continuousOn_finsetSum _ fun i _ =>
      (hTvc (v i) (i.removeNth v)).const_smul ((-1 : ℤ) ^ (i : ℕ))
  have hB : radialHomotopy a (extDeriv ω) x v =
      ∫ t in (0 : ℝ)..1, t ^ (k + 1) • extDeriv ω (φ t) (Matrix.vecCons r v) :=
    hs.radialHomotopy_apply hdω hx v
  have hBc : ContinuousOn (fun t => t ^ (k + 1) • extDeriv ω (φ t) (Matrix.vecCons r v))
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_pow _).smul
      ((continuous_eval_const _).comp_continuousOn (hdω.comp hφc.continuousOn hφU))
  rw [hA, hB, ← integral_add hAc.intervalIntegrable hBc.intervalIntegrable]
  -- The integrand is the derivative of `t ↦ t ^ (k + 1) • ω (φ t) v`.
  set g' : ℝ → F := fun t => ((k + 1 : ℕ) * t ^ k) • ω (φ t) v +
    t ^ (k + 1) • fderiv ℝ ω (φ t) r v with hg'
  have hint : ∀ t ∈ uIcc (0 : ℝ) 1, alternatizeUncurryFin (T t) v +
      t ^ (k + 1) • extDeriv ω (φ t) (Matrix.vecCons r v) = g' t := fun t _ =>
    homotopy_integrand_eq _ _ _ _ _
  have hg : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ (k + 1) • ω (φ s) v) (g' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hφd : HasDerivAt φ r t := by
      change HasDerivAt (fun s : ℝ => a + s • r) r t
      simpa using ((hasDerivAt_id t).smul_const r).const_add a
    have hωφ : HasDerivAt (fun s => ω (φ s) v) (fderiv ℝ ω (φ t) r v) t := by
      exact (ContinuousAlternatingMap.apply ℝ E F v).hasFDerivAt.comp_hasDerivAt t
        ((hd _ (hφU t ht)).comp_hasDerivAt t hφd)
    have hp : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    convert hp.smul hωφ using 1
    simp only [hg', add_comm]
  have hg'c : ContinuousOn g' (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (continuousOn_const.mul (continuousOn_pow k)).smul
      ((continuous_eval_const v).comp_continuousOn hcω) |>.add
      ((continuousOn_pow _).smul ?_)
    exact (continuous_eval_const v).comp_continuousOn
      ((continuous_id.clm_apply continuous_const).comp_continuousOn hcDφ)
  rw [integral_congr hint, integral_eq_sub_of_hasDerivAt hg hg'c.intervalIntegrable]
  simp [hφdef, hr]

/-- **The radial homotopy in degree zero.** Let `U` be an open subset of a real normed space `E`,
star-shaped about `a`, and let `f` be a `0`-form on `E` with values in a complete real normed
space `F` (a map `E → E [⋀^Fin 0]→L[ℝ] F`) that is `C¹` on `U`. Then for every `x ∈ U`,
`radialHomotopy a (extDeriv f) x = f x - f a`. -/
theorem radialHomotopy_extDeriv_eq_sub {f : E → E [⋀^Fin 0]→L[ℝ] F} (hU : IsOpen U)
    (hs : StarConvex ℝ a U) (hf : ContDiffOn ℝ 1 f U) {x : E} (hx : x ∈ U) :
    radialHomotopy a (extDeriv f) x = f x - f a := by
  have hφU : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ U :=
    fun t ht => hs.add_smul_sub_mem hx ht.1 ht.2
  have hφc : Continuous fun t : ℝ => a + t • (x - a) := by fun_prop
  have hd : ∀ y ∈ U, HasFDerivAt f (fderiv ℝ f y) y := fun y hy =>
    ((hf.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  have hcD : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdf : ContinuousOn (extDeriv f) U :=
    (alternatizeUncurryFinCLM ℝ E F).continuous.comp_continuousOn hcD
  ext v
  rw [hs.radialHomotopy_apply hdf hx v, ContinuousAlternatingMap.sub_apply]
  have hval : ∀ t : ℝ, t ^ 0 • extDeriv f (a + t • (x - a)) (Matrix.vecCons (x - a) v) =
      fderiv ℝ f (a + t • (x - a)) (x - a) v := by
    intro t
    rw [pow_zero, one_smul, extDeriv, alternatizeUncurryFin_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
    congr 1
  simp only [hval]
  have hg : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (a + s • (x - a)) v)
      (fderiv ℝ f (a + t • (x - a)) (x - a) v) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hφd : HasDerivAt (fun s : ℝ => a + s • (x - a)) (x - a) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - a)).const_add a
    exact (ContinuousAlternatingMap.apply ℝ E F v).hasFDerivAt.comp_hasDerivAt t
      ((hd _ (hφU t ht)).comp_hasDerivAt t hφd)
  have hc : ContinuousOn (fun t : ℝ => fderiv ℝ f (a + t • (x - a)) (x - a) v) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuous_eval_const v).comp_continuousOn
      ((continuous_id.clm_apply continuous_const).comp_continuousOn
        (hcD.comp hφc.continuousOn hφU))
  rw [integral_eq_sub_of_hasDerivAt hg hc.intervalIntegrable]
  simp

/-- **The Poincaré lemma on star-shaped open sets.** Let `U` be an open subset of a real normed
space `E`, star-shaped about `a`, let `F` be a complete real normed space, let `1 ≤ n`, and let `ω`
be a `(k + 1)`-form on `E` with values in `F` that is `Cⁿ` on `U` and closed on `U`
(`extDeriv ω x = 0` for every `x ∈ U`). Then there is a `k`-form `η`, `Cⁿ` on `U`, with
`extDeriv η x = ω x` for every `x ∈ U`. The proof takes `η = radialHomotopy a ω`; see
`StarConvex.contDiffOn_radialHomotopy` and
`StarConvex.extDeriv_radialHomotopy_add_radialHomotopy_extDeriv`. -/
theorem exists_contDiffOn_extDeriv_eq_of_extDeriv_eq_zero (hU : IsOpen U)
    (hs : StarConvex ℝ a U) {n : ℕ∞} (hn : 1 ≤ n) (hω : ContDiffOn ℝ n ω U)
    (hdω : ∀ x ∈ U, extDeriv ω x = 0) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] F, ContDiffOn ℝ n η U ∧ ∀ x ∈ U, extDeriv η x = ω x := by
  refine ⟨radialHomotopy a ω, hs.contDiffOn_radialHomotopy hU hω, fun x hx => ?_⟩
  have h := hs.extDeriv_radialHomotopy_add_radialHomotopy_extDeriv hU
    (hω.of_le (by exact_mod_cast hn)) hx
  have h0 : radialHomotopy a (extDeriv ω) x = 0 := by
    rw [radialHomotopy, ← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1)
      (μ := MeasureTheory.volume) (E := E [⋀^Fin (k + 1)]→L[ℝ] F)]
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp [hdω _ (hs.add_smul_sub_mem hx ht.1 ht.2)]
  rwa [h0, add_zero] at h

end StarConvex

/-! ### The whole space -/

namespace DifferentialForm

/-- **The radial homotopy formula on the whole space.** Let `ω` be a `(k + 1)`-form on a real
normed space `E` with values in a complete real normed space `F`, and suppose `ω` is `C¹`. Then
for every centre `a`, `extDeriv (radialHomotopy a ω) + radialHomotopy a (extDeriv ω) = ω`. -/
theorem extDeriv_radialHomotopy_add_radialHomotopy_extDeriv {ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F}
    (hω : ContDiff ℝ 1 ω) (a : E) :
    extDeriv (radialHomotopy a ω) + radialHomotopy a (extDeriv ω) = ω :=
  funext fun x => (starConvex_univ a).extDeriv_radialHomotopy_add_radialHomotopy_extDeriv
    isOpen_univ hω.contDiffOn (mem_univ x)

/-- **The Poincaré lemma on the whole space.** Let `F` be a complete real normed space, let
`1 ≤ n`, and let `ω` be a `Cⁿ` closed `(k + 1)`-form on a real normed space `E` with values in `F`
(`extDeriv ω = 0`). Then `ω = extDeriv η` for some `Cⁿ` `k`-form `η`. -/
theorem exists_contDiff_extDeriv_eq_of_extDeriv_eq_zero {ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F}
    {n : ℕ∞} (hn : 1 ≤ n) (hω : ContDiff ℝ n ω) (hdω : extDeriv ω = 0) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] F, ContDiff ℝ n η ∧ extDeriv η = ω := by
  obtain ⟨η, hη, hdη⟩ := (starConvex_univ (0 : E)).exists_contDiffOn_extDeriv_eq_of_extDeriv_eq_zero
    isOpen_univ hn hω.contDiffOn fun x _ => congrFun hdω x
  exact ⟨η, contDiffOn_univ.mp hη, funext fun x => hdη x (mem_univ x)⟩

end DifferentialForm

/-! ### Forms on the open set, in the identity chart -/

section IdentityChart

open TopologicalSpace MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open scoped Manifold ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace DifferentialForm

open Classical in
/-- The extension by zero of a form `α` on an open set `U` of a real normed space `V`, in the
identity chart: the form on `V` equal to `α x` at `x ∈ U` and to `0` outside `U`. -/
def extendByZero {U : Opens V} {p : ℕ} (α : RoughForm ℝ V V U p) : V → V [⋀^Fin p]→L[ℝ] ℝ :=
  fun z => if h : z ∈ U then α ⟨z, h⟩ else 0

/-- On `U`, the extension by zero of a form `α` on `U` is `α`. -/
theorem extendByZero_of_mem {U : Opens V} {p : ℕ} (α : RoughForm ℝ V V U p) {z : V}
    (h : z ∈ U) : extendByZero α z = α ⟨z, h⟩ := by
  simp only [extendByZero, h, ↓reduceDIte]
  rfl

private theorem mfderiv_extChartAt_symm_model (a z : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) a).symm z = ContinuousLinearMap.id ℝ V := by
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
  exact mfderiv_id

private theorem mfderiv_extChartAt_model (a z : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) a) z = ContinuousLinearMap.id ℝ V := by
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe]
  exact mfderiv_id

private theorem chartDomain_model (U : Opens V) (a : V) : chartDomain ℝ V V U a = U := by
  simp [chartDomain]

private theorem chartForm_eq_extendByZero {U : Opens V} {p : ℕ} (α : RoughForm ℝ V V U p)
    (a : V) : chartForm ℝ V V α a = extendByZero α := by
  classical
  funext z
  by_cases h : z ∈ U
  · have h' : z ∈ chartDomain ℝ V V U a := by rwa [chartDomain_model]
    rw [chartForm, dite_eq_left h', extendByZero_of_mem α h, mfderiv_extChartAt_symm_model]
    rfl
  · have h' : z ∉ chartDomain ℝ V V U a := by rwa [chartDomain_model]
    rw [chartForm, dite_eq_right h']
    simp [extendByZero, h]

/-- In the identity chart, a form `α` on an open set `U` of `V` is smooth exactly when its
extension by zero is `C^∞` on `U`. -/
theorem isSmooth_iff_contDiffOn_extendByZero {U : Opens V} {p : ℕ} (α : RoughForm ℝ V V U p) :
    IsSmooth ℝ V V α ↔ ContDiffOn ℝ ∞ (extendByZero α) U := by
  simp only [IsSmooth, chartForm_eq_extendByZero, chartDomain_model]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- In the identity chart, the exterior derivative of a form `α` on an open set `U` of `V` is, at
each point of `U`, Mathlib's `extDeriv` of the extension by zero of `α`. -/
theorem exteriorDerivative_apply_eq_extDeriv {U : Opens V} {p : ℕ} (α : RoughForm ℝ V V U p)
    (x : U) : exteriorDerivative ℝ V V α x = extDeriv (extendByZero α) x.val := by
  ext v
  rw [exteriorDerivative, chartForm_eq_extendByZero, chartDomain_model, mfderiv_extChartAt_model]
  change (extDerivWithin (extendByZero α) U x.val) v = _
  rw [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds (U.isOpen.mem_nhds x.2)]
  rfl

/-- The radial homotopy, centred at `a`, of a `(k + 1)`-form `α` on an open set `U` of `V`, in the
identity chart: the `k`-form on `U` whose value at `x` is `radialHomotopy a (extendByZero α) x`.
When `U` is star-shaped about `a`, only the values of `α` on `U` enter
(`DifferentialForm.radialHomotopy` integrates over the segment from `a` to `x`). -/
def radialHomotopyOn {U : Opens V} (a : V) (α : RoughForm ℝ V V U (k + 1)) :
    RoughForm ℝ V V U k :=
  fun x => radialHomotopy (E := V) (F := ℝ) a (extendByZero α) x.val

private theorem extendByZero_radialHomotopyOn {U : Opens V} (a : V)
    (α : RoughForm ℝ V V U (k + 1)) :
    EqOn (extendByZero (radialHomotopyOn a α)) (radialHomotopy a (extendByZero α)) U :=
  fun x hx => by rw [extendByZero_of_mem _ hx]; rfl

private theorem radialHomotopy_congr {U : Set V} {a : V} {p : ℕ} (hs : StarConvex ℝ a U)
    {ω₁ ω₂ : V → V [⋀^Fin (p + 1)]→L[ℝ] ℝ} (h : EqOn ω₁ ω₂ U) {x : V} (hx : x ∈ U) :
    radialHomotopy a ω₁ x = radialHomotopy a ω₂ x := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [h (hs.add_smul_sub_mem hx ht.1 ht.2)]

private theorem radialHomotopyOn_exteriorDerivative_apply {U : Opens V} {a : V} {p : ℕ}
    (hs : StarConvex ℝ a U) (α : RoughForm ℝ V V U p) (x : U) :
    radialHomotopyOn a (exteriorDerivative ℝ V V α) x =
      radialHomotopy a (extDeriv (extendByZero α)) x.val := by
  change radialHomotopy a (extendByZero (exteriorDerivative ℝ V V α)) x.val = _
  exact radialHomotopy_congr hs (fun y hy => by
    rw [extendByZero_of_mem _ hy, exteriorDerivative_apply_eq_extDeriv]) x.2

end DifferentialForm

namespace StarConvex

open DifferentialForm

/-- **Smoothness of the radial homotopy, in the identity chart.** Let `U` be an open subset of a
real normed space `V`, star-shaped about `a`. If a `(k + 1)`-form `α` on `U` is smooth
(`IsSmooth`), then so is the `k`-form `radialHomotopyOn a α` on `U`. -/
theorem isSmooth_radialHomotopyOn {U : Opens V} {a : V} (hs : StarConvex ℝ a U)
    {α : RoughForm ℝ V V U (k + 1)} (hα : IsSmooth ℝ V V α) :
    IsSmooth ℝ V V (radialHomotopyOn a α) := by
  rw [isSmooth_iff_contDiffOn_extendByZero] at hα ⊢
  exact (hs.contDiffOn_radialHomotopy U.isOpen hα).congr (extendByZero_radialHomotopyOn a α)

/-- **The radial homotopy formula, in the identity chart.** Let `U` be an open subset of a real
normed space `V`, star-shaped about `a`, and let `α` be a `C¹` `(k + 1)`-form on `U` (its extension
by zero is `C¹` on `U`). Then, on the whole of `U`,
`exteriorDerivative (radialHomotopyOn a α) + radialHomotopyOn a (exteriorDerivative α) = α`.
The case of a smooth form (`IsSmooth`, see `DifferentialForm.isSmooth_iff_contDiffOn_extendByZero`)
is a special case. -/
theorem exteriorDerivative_radialHomotopyOn_add {U : Opens V} {a : V} (hs : StarConvex ℝ a U)
    {α : RoughForm ℝ V V U (k + 1)} (hα : ContDiffOn ℝ 1 (extendByZero α) U) :
    exteriorDerivative ℝ V V (radialHomotopyOn a α) +
      radialHomotopyOn a (exteriorDerivative ℝ V V α) = α := by
  funext x
  have h1 : exteriorDerivative ℝ V V (radialHomotopyOn a α) x =
      extDeriv (radialHomotopy a (extendByZero α)) x.val := by
    rw [exteriorDerivative_apply_eq_extDeriv]
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact extendByZero_radialHomotopyOn a α hy
  have h3 := hs.extDeriv_radialHomotopy_add_radialHomotopy_extDeriv U.isOpen hα x.2
  rw [extendByZero_of_mem _ x.2] at h3
  change exteriorDerivative ℝ V V (radialHomotopyOn a α) x +
    radialHomotopyOn a (exteriorDerivative ℝ V V α) x = α x
  rw [h1, radialHomotopyOn_exteriorDerivative_apply hs]
  exact h3

/-- **The Poincaré lemma, in the identity chart.** Let `U` be an open subset of a real normed
space `V`, star-shaped about `a`, and let `α` be a `C¹` `(k + 1)`-form on `U` (its extension by
zero is `C¹` on `U`) with `exteriorDerivative α = 0`. Then the `k`-form `radialHomotopyOn a α` is a
primitive of `α` on the whole of `U`: `exteriorDerivative (radialHomotopyOn a α) = α`. The case of
a smooth form, whose primitive is then smooth by `StarConvex.isSmooth_radialHomotopyOn`, is a
special case. -/
theorem exteriorDerivative_radialHomotopyOn_of_exteriorDerivative_eq_zero {U : Opens V} {a : V}
    (hs : StarConvex ℝ a U) {α : RoughForm ℝ V V U (k + 1)}
    (hα : ContDiffOn ℝ 1 (extendByZero α) U)
    (hdα : exteriorDerivative ℝ V V α = 0) :
    exteriorDerivative ℝ V V (radialHomotopyOn a α) = α := by
  have h := hs.exteriorDerivative_radialHomotopyOn_add hα
  have h0 : radialHomotopyOn a (exteriorDerivative ℝ V V α) = 0 := by
    funext x
    change radialHomotopy a (extendByZero (exteriorDerivative ℝ V V α)) x.val = 0
    have hz : extendByZero (exteriorDerivative ℝ V V α) = 0 := by
      funext z
      by_cases hz : z ∈ U
      · rw [extendByZero_of_mem _ hz, hdα]
        rfl
      · simp [extendByZero, hz]
    rw [hz]
    simp [radialHomotopy]
  rwa [h0, add_zero] at h

/-- **The radial homotopy in degree zero, in the identity chart.** Let `U` be an open subset of a
real normed space `V`, star-shaped about `a`, and let `f` be a `C¹` `0`-form on `U` (its extension
by zero is `C¹` on `U`). Then for every `x ∈ U`,
`radialHomotopyOn a (exteriorDerivative f) x = f x - f a`, the values being read through
`extendByZero f` (`a` lies in `U` since `U` is nonempty and star-shaped about `a`). The case of a
smooth `0`-form (`IsSmooth`) is a special case. -/
theorem radialHomotopyOn_exteriorDerivative_eq_sub {U : Opens V} {a : V}
    (hs : StarConvex ℝ a U) {f : RoughForm ℝ V V U 0} (hf : ContDiffOn ℝ 1 (extendByZero f) U)
    (x : U) :
    radialHomotopyOn a (exteriorDerivative ℝ V V f) x =
      extendByZero f x.val - extendByZero f a :=
  (radialHomotopyOn_exteriorDerivative_apply hs f x).trans
    (hs.radialHomotopy_extDeriv_eq_sub U.isOpen hf x.2)

end StarConvex

end IdentityChart
