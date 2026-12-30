/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import MathlibExt.Analysis.Matrix.TraceEigenvalues
import MathlibExt.Analysis.ODE.BoundedFlow
import MathlibExt.Analysis.ODE.SmoothDependence

/-!
# Synchronization of coupled limit cycles

For a regular periodic orbit with negative average transverse growth, sufficiently strong
separable coupling makes the synchronous cycle exponentially stable. The reduced network
must be strictly dissipative. For partial coupling, the proof also uses a negative average
growth bound on the coupling kernel.

The proof separates network differences from a weighted mean. A moving frame controls the
mean up to phase. Uniform estimates on the flow then give exponential decay of distance to
the orbit and forward existence for nearby initial states.
-/

@[expose] public section

namespace WantedExt.Biology.CoupledLimitCycleSynchronizationWanted

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-- Local states carry the Euclidean norm. -/
abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Network states carry the Euclidean norm on all oscillator coordinates. -/
abbrev NetworkState (N n : ℕ) := EuclideanSpace ℝ (Fin N × Fin n)

/-- The symmetric part of a real square matrix. -/
noncomputable def symmetricPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (M + M.transpose)

/-- The largest eigenvalue of the symmetric part, in a nonzero dimension.
Mathlib orders `eigenvalues₀` in decreasing order. -/
noncomputable def largestSymmetricEigenvalue {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ((Matrix.isHermitian_add_transpose_self M).smul
    (by simp : IsSelfAdjoint (1 / 2 : ℝ))).eigenvalues₀ ⟨0, by simpa using hm⟩

/-- The Jacobian `Df(u(t))` in the standard Euclidean coordinates. -/
noncomputable def orbitJacobian {n : ℕ} (f : State n → State n) (u : ℝ → State n)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (fderiv ℝ f (u t) (EuclideanSpace.single j 1)) i

/-- The transverse columns of the frame `O = (v, Z)`. -/
def transverseFrame {n : ℕ}
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j => O t i j.succ

/-- The transverse linearization `A = Zᵀ Df(u) Z - Zᵀ Z'`. -/
noncomputable def transverseLinearization {n : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (transverseFrame O t).transpose * orbitJacobian f u t * transverseFrame O t -
    (transverseFrame O t).transpose * deriv (transverseFrame O) t

/-- Medvedev's symmetric block matrix
`L₁ˢ = [[c/2, vᵀ (Df)ˢ Z], [Zᵀ (Df)ˢ v, Aˢ − (c/2) I]]` in the frame `O = (v, Z)`, where
`c = vᵀ Df(u) v`, `(Df)ˢ` is the symmetric part of `Df(u(t))` and `A` is the transverse
linearization (Medvedev (2.27)). -/
noncomputable def partialStabilityMatrix {n : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let J := orbitJacobian f u t
  let c := (O t).transpose * J * O t
  let B := (O t).transpose * symmetricPart J * O t
  let A := symmetricPart (transverseLinearization f u O t)
  fun i j => Fin.cases
    (Fin.cases (c 0 0 / 2) (fun b => B 0 b.succ) j)
    (fun a => Fin.cases (B a.succ 0)
      (fun b => A a b - if a = b then c 0 0 / 2 else 0) j) i

/-- `Gᵢⱼ = ⟨L₁ˢ Oᵀ pᵢ, Oᵀ pⱼ⟩`, where the columns of `P` are the kernel basis. -/
noncomputable def kernelStabilityMatrix {n l : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (P : Matrix (Fin (n + 1)) (Fin l) ℝ) (t : ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  let Q := (O t).transpose * P
  let H := partialStabilityMatrix f u O t * Q
  fun i j => (fun k => H k i) ⬝ᵥ (fun k => Q k j)

/-- The first-difference matrix: `(S x)ᵢ = xᵢ₊₁ - xᵢ`. -/
def firstDifference (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  fun i j => if j = i.succ then 1 else if j = i.castSucc then -1 else 0

/-- The separably coupled field: oscillator `i` receives `g ∑ⱼ Dᵢⱼ L xⱼ`. -/
noncomputable def coupledField {N n : ℕ} (f : State n → State n)
    (D : Matrix (Fin N) (Fin N) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (g : ℝ)
    (x : NetworkState N n) : NetworkState N n :=
  WithLp.toLp 2 fun p =>
    f (WithLp.toLp 2 (fun a => x (p.1, a))) p.2 +
      g * ∑ j, D p.1 j * ∑ b, L p.2 b * x (j, b)

/-- The synchronous orbit `1_N ⊗ u(t)`. -/
def synchronousOrbit {N n : ℕ} (u : ℝ → State n) (t : ℝ) : NetworkState N n :=
  WithLp.toLp 2 fun p => u t p.2

/-- Exponential orbital stability of a nonstationary, 1-periodic solution.
Nearby points have forward solutions. Every finite solution segment from such a point
satisfies a uniform exponential bound on its distance to the orbit, allowing common phase. -/
def ExponentiallyStableCycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (U : ℝ → E) : Prop :=
  Function.Periodic U 1 ∧ IsIntegralCurve U (fun _ => F) ∧ (∀ t, deriv U t ≠ 0) ∧
    ∃ δ > 0, ∃ C > 0, ∃ rate > 0, ∀ x₀ : E,
      Metric.infDist x₀ (Set.range U) < δ →
        (∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurveOn γ (fun _ => F) (Set.Ici 0)) ∧
        ∀ T ≥ 0, ∀ γ : ℝ → E, γ 0 = x₀ →
          IsIntegralCurveOn γ (fun _ => F) (Set.Icc 0 T) →
          ∀ t ∈ Set.Icc 0 T, Metric.infDist (γ t) (Set.range U) ≤
            C * Real.exp (-rate * t) * Metric.infDist x₀ (Set.range U)

private noncomputable def synchronousMap {N n : ℕ} : State n →L[ℝ] NetworkState N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun p => x p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def oscillator {N n : ℕ} (i : Fin N) : NetworkState N n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun a => x (i, a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem oscillator_synchronousMap {N n : ℕ} (i : Fin N) (x : State n) :
    oscillator i (synchronousMap x) = x := rfl

private theorem coupledField_synchronousMap {N n : ℕ} (f : State n → State n)
    (D : Matrix (Fin N) (Fin N) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (g : ℝ)
    (hD : ∀ i, ∑ j, D i j = 0) (x : State n) :
    coupledField f D L g (synchronousMap x) = synchronousMap (f x) := by
  ext p
  change f x p.2 + g * (∑ j, D p.1 j * (∑ b, L p.2 b * x b)) = f x p.2
  rw [← Finset.sum_mul, hD, zero_mul, mul_zero, add_zero]

/-- Zero row sums preserve the integral curve and its nonzero velocity under synchronous lifting
to a network with at least one oscillator. -/
private theorem synchronousOrbit_integralCurve_and_regular {n N : ℕ} {f : State n → State n}
    {u : ℝ → State n} (hu : IsIntegralCurve u (fun _ => f))
    (huRegular : ∀ t, f (u t) ≠ 0)
    {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hD : ∀ i, ∑ j, D i j = 0)
    (L : Matrix (Fin n) (Fin n) ℝ) (g : ℝ) :
    IsIntegralCurve (synchronousOrbit u) (fun _ => coupledField f D L g) ∧
      ∀ t, deriv (synchronousOrbit (N := N + 1) u) t ≠ 0 := by
  have h (t : ℝ) : HasDerivAt (synchronousOrbit (N := N + 1) u)
      (synchronousMap (f (u t))) t :=
    synchronousMap.hasFDerivAt.comp_hasDerivAt t (hu t)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · change HasDerivAt (synchronousOrbit u) (coupledField f D L g (synchronousMap (u t))) t
    rw [coupledField_synchronousMap f D L g hD]
    exact h t
  · rw [(h t).deriv]
    intro hz
    apply huRegular t
    have hzero := congrArg (oscillator (0 : Fin (N + 1))) hz
    simpa only [oscillator_synchronousMap, map_zero] using hzero

section Flow

open Set Metric Filter ODE

private theorem uniformTaylor {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContDiff ℝ 1 f) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ K, ∀ y, ‖y - x‖ < δ →
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hd := hf.continuous_fderiv one_ne_zero
  have hu := hK.uniformContinuousAt_of_continuousAt (fderiv ℝ f)
    (fun x _ => hd.continuousAt (x := x)) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  let r := ‖y - x‖
  let A := fderiv ℝ f x
  have hdif (z : E) : HasFDerivAt (fun w => f w - A w) (fderiv ℝ f z - A) z :=
    ((hf.differentiable one_ne_zero z).hasFDerivAt).sub A.hasFDerivAt
  have hm := (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hdif z).hasFDerivWithinAt)
    (fun z hz => le_of_lt (by
      rw [← dist_eq_norm, dist_comm]
      apply hbound _ hx
      rw [dist_comm]
      exact (mem_closedBall.mp hz).trans_lt hy))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (le_of_eq (dist_eq_norm _ _)))
  convert hm using 2
  rw [map_sub]
  abel

private theorem flowDecay_of_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E → E} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    {U : ℝ → E} (hU : ∀ t s, φ t (U s) = U (t + s)) (hK : IsCompact (range U))
    {T δ L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hshort : ∀ t ∈ Icc 0 T, ∀ x y, dist (φ t x) (φ t y) ≤ dist x y * Real.exp (L * t))
    (hstep : ∀ x, infDist x (range U) < δ →
      infDist (φ T x) (range U) ≤ Real.exp (-1) * infDist x (range U)) :
    ∀ x, infDist x (range U) < δ → ∀ t ≥ 0,
      infDist (φ t x) (range U) ≤ Real.exp (L * T + 1) * Real.exp (-(1 / T) * t) *
        infDist x (range U) := by
  intro x hx t ht
  have hshort' (r : ℝ) (hr : r ∈ Icc 0 T) (y : E) :
      infDist (φ r y) (range U) ≤ Real.exp (L * T) * infDist y (range U) := by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hK.exists_infDist_eq_dist (range_nonempty U) y
    calc
      infDist (φ r y) (range U) ≤ dist (φ r y) (φ r (U s)) :=
        infDist_le_dist_of_mem (by rw [hU]; exact mem_range_self _)
      _ ≤ dist y (U s) * Real.exp (L * r) := hshort r hr _ _
      _ ≤ Real.exp (L * T) * infDist y (range U) := by
        rw [hs, mul_comm]
        gcongr
        exact hr.2
  have hfull (m : ℕ) : infDist (φ ((m : ℝ) * T) x) (range U) ≤
      Real.exp (-(m : ℝ)) * infDist x (range U) := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      have hn : Real.exp (-(m : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))
      have hwithin : infDist (φ ((m : ℝ) * T) x) (range U) < δ :=
        lt_of_le_of_lt (ih.trans (mul_le_of_le_one_left infDist_nonneg hn)) hx
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((m : ℝ) * T), hadd]
      calc
        _ ≤ Real.exp (-1) * infDist (φ ((m : ℝ) * T) x) (range U) := hstep _ hwithin
        _ ≤ Real.exp (-1) * (Real.exp (-(m : ℝ)) * infDist x (range U)) := by gcongr
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
  let m := ⌊t / T⌋₊
  let r := t - (m : ℝ) * T
  have hm₁ : (m : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT.le)
  have hm₂ : t / T < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : r ∈ Icc 0 T := ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp hm₁), by
    have := (div_lt_iff₀ hT).mp hm₂
    dsimp [r]
    linarith only [this, add_mul (m : ℝ) 1 T]⟩
  have he : r + (m : ℝ) * T = t := sub_add_cancel _ _
  rw [← he, hadd, he]
  calc
    _ ≤ Real.exp (L * T) * infDist (φ ((m : ℝ) * T) x) (range U) := hshort' r hr _
    _ ≤ Real.exp (L * T) * (Real.exp (-(m : ℝ)) * infDist x (range U)) := by gcongr; exact hfull m
    _ ≤ Real.exp (L * T + 1) * Real.exp (-(1 / T) * t) * infDist x (range U) := by
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ infDist_nonneg
      apply Real.exp_le_exp.mpr
      rw [neg_mul, one_div, inv_mul_eq_div]
      linarith only [hm₂]

-- Compare the time-T image with the orbit shifted by the linearized phase correction.
-- The two uniform Taylor remainders together cost at most half the contraction bound.
private theorem flowStep_of_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {φ : ℝ → E → E} {U : ℝ → E}
    (hφ : ContDiff ℝ 1 (fun p : ℝ × E => φ p.1 p.2))
    (h0 : ∀ x, φ 0 x = x) (hd : ∀ x t, HasDerivAt (fun r => φ r x) (F (φ t x)) t)
    (hU : ∀ t s, φ t (U s) = U (t + s))
    (hK : IsCompact (range U)) {T A : ℝ} (hA : 0 ≤ A)
    (hvar : ∀ s v, ∃ a : ℝ, |a| ≤ A * ‖v‖ ∧
      ‖fderiv ℝ (φ T) (U s) v - a • F (U (T + s))‖ ≤ Real.exp (-1) / 2 * ‖v‖) :
    ∃ δ > 0, ∀ x, infDist x (range U) < δ →
      infDist (φ T x) (range U) ≤ Real.exp (-1) * infDist x (range U) := by
  have hφT : ContDiff ℝ 1 (φ T) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hK' : IsCompact ((fun y : E => ((0 : ℝ), y)) '' range U) :=
    hK.image (continuous_const.prodMk continuous_id)
  let ε := Real.exp (-1) / (2 * (1 + A))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r, hr, hTaylor⟩ := uniformTaylor hK hφT hε
  obtain ⟨r', hr', hPhase⟩ := uniformTaylor hK' hφ hε
  let δ := min r (r' / (1 + A))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hK.exists_infDist_eq_dist (range_nonempty U) x
  let v := x - U s
  have hv : ‖v‖ < δ := by simpa only [hs, dist_eq_norm] using hx
  obtain ⟨a, ha, hlin⟩ := hvar s v
  let y := U (T + s)
  have hy : φ T (U s) = y := hU T s
  have hy0 : φ 0 y = y := h0 _
  have hψ : HasFDerivAt (fun p : ℝ × E => φ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × E => φ p.1 p.2) (0, y)) (0, y) :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt
  have hd0 : fderiv ℝ (fun p : ℝ × E => φ p.1 p.2) (0, y) (a, 0) = a • F y := by
    have hline := hψ.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
    have hvel : HasDerivAt (fun t => φ t y) (F y) 0 := by
      simpa only [hy0] using hd y 0
    have he := hline.unique hvel
    rw [show (a, (0 : E)) = a • ((1 : ℝ), (0 : E)) by simp, map_smul, he]
  have hr'' : |a| < r' := by
    have h := (lt_div_iff₀ (by linarith : 0 < 1 + A)).mp (hv.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg v]
  have he1 := hTaylor (U s) (mem_range_self s) x (hv.trans_le (min_le_left _ _))
  have hsmall : ‖(a, y) - ((0 : ℝ), y)‖ = |a| := by
    simp [Prod.norm_def]
  have he2 := hPhase (0, y) (mem_image_of_mem _ (mem_range_self (T + s))) (a, y)
    (hsmall.symm ▸ hr'')
  simp only [Prod.mk_sub_mk, sub_zero, sub_self, hd0, hy0] at he2
  rw [show ‖(a, (0 : E))‖ = |a| by simp [Prod.norm_def]] at he2
  have htarget : φ a y ∈ range U := by rw [hU]; exact mem_range_self _
  rw [hs, dist_eq_norm]
  calc
    infDist (φ T x) (range U) ≤ ‖φ T x - φ a y‖ := by
      simpa only [dist_eq_norm] using infDist_le_dist_of_mem htarget (x := φ T x)
    _ ≤ ‖φ T x - y - fderiv ℝ (φ T) (U s) v‖ +
        ‖fderiv ℝ (φ T) (U s) v - a • F y‖ + ‖φ a y - y - a • F y‖ := by
      rw [norm_sub_rev (φ a y - y) (a • F y)]
      convert norm_add₃_le (a := φ T x - y - fderiv ℝ (φ T) (U s) v)
        (b := fderiv ℝ (φ T) (U s) v - a • F y) (c := a • F y - (φ a y - y)) using 2
      abel
    _ ≤ ε * ‖v‖ + Real.exp (-1) / 2 * ‖v‖ + ε * (A * ‖v‖) := by
      exact add_le_add (add_le_add (hy ▸ he1) hlin) (he2.trans (by gcongr))
    _ = _ := by
      change ε * ‖v‖ + Real.exp (-1) / 2 * ‖v‖ + ε * (A * ‖v‖) = Real.exp (-1) * ‖v‖
      have hAn : 1 + A ≠ 0 := by linarith
      dsimp [ε]
      field_simp
      ring

private theorem orbitalStability_of_variation {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} (hF : ContDiff ℝ 1 F) {U : ℝ → E}
    (hU : IsIntegralCurve U (fun _ => F)) (hperiod : Function.Periodic U 1)
    (hreg : ∀ t, deriv U t ≠ 0)
    (hvar : ∀ ε > 0, ∃ T > 0, ∀ s (w : ℝ → E),
      (∀ t, HasDerivAt w (fderiv ℝ F (U (t + s)) (w t)) t) →
      ∃ a : ℝ, ‖w T - a • F (U (T + s))‖ ≤ ε * ‖w 0‖) :
    ExponentiallyStableCycle F U := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun t => (hU t).continuousAt
  have hK : IsCompact (range U) := by
    rw [← (by simpa using hperiod.image_Icc one_pos 0 : U '' Icc 0 1 = range U)]
    exact isCompact_Icc.image hUc
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
  -- Cut off the field outside a ball around the orbit to get a global differentiable flow.
  -- Exponential decay will keep nearby forward trajectories inside the unchanged region.
  let χ : ContDiffBump (0 : E) := ⟨B + 1, B + 2, by positivity, by linarith⟩
  let G : E → E := fun x => χ x • F x
  have hG : ContDiff ℝ 1 G := χ.contDiff.smul hF
  have hGs : HasCompactSupport G := χ.hasCompactSupport.smul_right
  have heqG : EqOn G F (ball 0 (B + 1)) := fun x hx => by
    change χ x • F x = F x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
  have hKsub : range U ⊆ ball 0 (B + 1) := fun x hx => by
    rw [mem_ball_zero_iff]
    linarith [hbound x hx]
  obtain ⟨M, hM⟩ := hGs.exists_bound_of_continuous hG.continuous
  obtain ⟨L, hL⟩ := hG.lipschitzWith_of_hasCompactSupport hGs one_ne_zero
  have hLoc : LocallyLipschitz G := fun x => ⟨L, univ, univ_mem, hL.lipschitzOnWith⟩
  obtain ⟨φ, h0, hd, hadd⟩ := ODE.exists_global_flow_of_bounded hLoc hM
  have hsync (t s : ℝ) : φ t (U s) = U (t + s) := by
    have heq : (fun t => φ t (U s)) = fun t => U (t + s) := by
      apply ODE_solution_unique_univ (K := L) (v := fun _ => G) (s := fun _ => univ)
        (t₀ := 0)
      · exact fun _ => hL.lipschitzOnWith
      · exact fun r => ⟨hd (U s) r, trivial⟩
      · intro r
        refine ⟨?_, trivial⟩
        rw [heqG (hKsub (mem_range_self (r + s)))]
        simpa [Function.comp_def] using (hU (r + s)).scomp r ((hasDerivAt_id' r).add_const s)
      · simp [h0]
    exact congrFun heq t
  have hφCurve : ∀ x ∈ (univ : Set E), IsIntegralCurveOn (fun t => φ t x)
      (fun _ => G) univ := fun x _ t _ => (hd x t).hasDerivWithinAt
  have hφ : ContDiff ℝ 1 (fun p : ℝ × E => φ p.1 p.2) := by
    apply contDiffOn_univ.mp
    simpa using ODE.contDiffOn_one_solutions (J := (univ : Set ℝ))
      (θ := fun p : ℝ × E => φ p.1 p.2) isOpen_univ isOpen_univ isOpen_univ
      (by infer_instance) hG.contDiffOn (mapsTo_univ _ _) (fun x _ => h0 x) hφCurve
      (mem_univ (0 : ℝ))
  have hV (s : ℝ) (v : E) (t : ℝ) :
      HasDerivAt (fun r => fderiv ℝ (φ r) (U s) v)
        (fderiv ℝ F (U (t + s)) (fderiv ℝ (φ t) (U s) v)) t := by
    have heq : fderiv ℝ G (U (t + s)) = fderiv ℝ F (U (t + s)) :=
      Filter.EventuallyEq.fderiv_eq (heqG.eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (hKsub (mem_range_self _))))
    have h := ODE.hasDerivAt_fderiv_solutions_apply (J := (univ : Set ℝ))
      (θ := fun p : ℝ × E => φ p.1 p.2) isOpen_univ isOpen_univ isOpen_univ
      (by infer_instance) hG.contDiffOn (mapsTo_univ _ _) (fun x _ => h0 x) hφCurve
      (mem_univ (0 : ℝ)) (mem_univ t) (mem_univ (U s)) v
    simpa only [hsync, heq] using h
  have hV₀ (s : ℝ) (v : E) : fderiv ℝ (φ 0) (U s) v = v := by
    have h : φ 0 = id := funext h0
    rw [h, fderiv_id]
    rfl
  obtain ⟨T, hT, hv⟩ := hvar (Real.exp (-1) / 2) (by positivity)
  have hφT : ContDiff ℝ 1 (φ T) := hφ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hφT.continuous_fderiv (by simp)).continuousOn
  have hFnonzero : ∀ x ∈ range U, F x ≠ 0 := by
    rintro _ ⟨s, rfl⟩
    simpa only [(hU s).deriv] using hreg s
  have hFc : ContinuousOn (fun x => ‖F x‖) (range U) := hF.continuous.norm.continuousOn
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn (range_nonempty U) hFc
  have hpos : 0 < ‖F p‖ := norm_pos_iff.mpr (hFnonzero p hp)
  let A := (max C 0 + Real.exp (-1) / 2) / ‖F p‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨δ, hδ, hstep⟩ := flowStep_of_derivative hφ h0 hd hsync hK hA (T := T) (by
    intro s v
    obtain ⟨a, ha⟩ := hv s (fun r => fderiv ℝ (φ r) (U s) v) (hV s v)
    rw [hV₀] at ha
    refine ⟨a, ?_, ?_⟩
    swap
    · rwa [heqG (hKsub (mem_range_self (T + s)))]
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (φ T) (U s)) v
    have h2 := hC (U s) (mem_range_self s)
    have h3 : ‖F p‖ ≤ ‖F (U (T + s))‖ := hmin (mem_range_self _)
    have h4 : ‖a • F (U (T + s))‖ ≤
        ‖fderiv ℝ (φ T) (U s) v‖ + ‖fderiv ℝ (φ T) (U s) v - a • F (U (T + s))‖ := by
      let x := fderiv ℝ (φ T) (U s) v
      let y := a • F (U (T + s))
      change ‖y‖ ≤ ‖x‖ + ‖x - y‖
      calc
        ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    rw [norm_smul, Real.norm_eq_abs] at h4
    have hs : |a| * ‖F p‖ ≤ (max C 0 + Real.exp (-1) / 2) * ‖v‖ := by
      rw [add_mul]
      exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg a)).trans
        (h4.trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_right
          (h2.trans (le_max_left _ _)) (norm_nonneg _))) ha))
    dsimp only [A]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hpos).mpr hs)
  have hshort (t : ℝ) (ht : t ∈ Icc 0 T) (x y : E) :
      dist (φ t x) (φ t y) ≤ dist x y * Real.exp ((L : ℝ) * t) := by
    have hc (z : E) := continuous_iff_continuousAt.mpr fun r => (hd z r).continuousAt
    simpa [h0] using dist_le_of_trajectories_ODE (v := fun _ => G) (fun _ => hL)
      (hc x).continuousOn (fun r _ => (hd x r).hasDerivWithinAt)
      (hc y).continuousOn (fun r _ => (hd y r).hasDerivWithinAt)
      (a := 0) (b := T) (δ := dist x y) (by simp [h0]) t ht
  let C' := Real.exp ((L : ℝ) * T + 1)
  let r := 1 / T
  let δ' := min δ (1 / C')
  have hC' : 0 < C' := Real.exp_pos _
  have hδ' : 0 < δ' := lt_min hδ (one_div_pos.mpr hC')
  refine ⟨hperiod, hU, hreg, δ', hδ', C', hC', r, one_div_pos.mpr hT, ?_⟩
  intro x hx
  have hdec := flowDecay_of_step h0 hadd hsync hK hT (NNReal.coe_nonneg L) hshort hstep
    x (hx.trans_le (min_le_left _ _))
  have hstay (t : ℝ) (ht : 0 ≤ t) : φ t x ∈ ball 0 (B + 1) := by
    have hsmall : infDist (φ t x) (range U) < 1 := by
      refine (hdec t ht).trans_lt ?_
      change C' * Real.exp (-r * t) * infDist x (range U) < 1
      have he := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_pos.mpr hT).le) ht)
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC'.le he)
        infDist_nonneg).trans_lt ?_
      exact (lt_div_iff₀' hC').mp (hx.trans_le (min_le_right _ _))
    obtain ⟨y, hy, hy'⟩ := hK.exists_infDist_eq_dist (range_nonempty U) (φ t x)
    rw [mem_ball_zero_iff]
    calc
      ‖φ t x‖ = ‖(φ t x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖φ t x - y‖ + ‖y‖ := norm_add_le _ _
      _ < B + 1 := by rw [← dist_eq_norm, ← hy']; linarith [hbound y hy]
  have hsol (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun r => φ r x) (F (φ t x)) t :=
    heqG (hstay t ht) ▸ hd x t
  refine ⟨⟨fun t => φ t x, h0 x, fun t ht => (hsol t ht).hasDerivWithinAt⟩, ?_⟩
  intro tEnd hEnd γ hγ0 hγ t ht
  let S := γ '' Icc 0 tEnd ∪ (fun t => φ t x) '' Icc 0 tEnd
  have hγc : ContinuousOn γ (Icc 0 tEnd) := fun z hz => (hγ z hz).continuousWithinAt
  have hφc : ContinuousOn (fun t => φ t x) (Icc 0 tEnd) :=
    fun z hz => (hd x z).continuousAt.continuousWithinAt
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hγc).union (isCompact_Icc.image_of_continuousOn hφc)
  obtain ⟨K, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hF.locallyLipschitz.locallyLipschitzOn
  have hequal : EqOn γ (fun t => φ t x) (Icc 0 tEnd) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
      (fun _ _ => hLip) hγc
      (fun z hz => (hγ z (Ico_subset_Icc_self hz)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hz))
      (fun z hz => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self hz)))
      hφc (fun z hz => (hsol z hz.1).hasDerivWithinAt)
      (fun z hz => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self hz)))
      (hγ0.trans (h0 x).symm)
  rw [hequal ht]
  exact hdec t ht.1

end Flow

section MatrixCalculus

open scoped RealInnerProductSpace Kronecker

open scoped Classical in
private noncomputable def matrixOp {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Matrix ι κ ℝ →L[ℝ] (EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.toEuclideanLin.toContinuousLinearMap
      map_add' := fun M K => by
        rw [map_add]
        rfl
      map_smul' := fun a M => by
        rw [map_smul]
        rfl }

private theorem matrixOp_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    matrixOp M x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := rfl

private theorem matrixOp_coord {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    (matrixOp M x) i = ∑ j, M i j * x j := by
  rw [matrixOp_apply]
  rfl

private noncomputable def coordinate {ι : Type*} [Fintype ι]
    (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap

private theorem coordinate_apply {ι : Type*} [Fintype ι] (i : ι) (x : EuclideanSpace ℝ ι) :
    coordinate i x = x i := rfl

private theorem matrixOp_mul {ι κ υ : Type*} [Fintype ι] [Fintype κ] [Fintype υ]
    (A : Matrix ι κ ℝ) (B : Matrix κ υ ℝ) (x : EuclideanSpace ℝ υ) :
    matrixOp (A * B) x = matrixOp A (matrixOp B x) := by
  simp only [matrixOp_apply, mulVec_mulVec]

private theorem matrixOp_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : matrixOp (1 : Matrix ι ι ℝ) x = x := by
  rw [matrixOp_apply, one_mulVec, WithLp.toLp_ofLp]

private theorem inner_matrixOp_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    ⟪matrixOp M x, y⟫ = ⟪x, matrixOp M.transpose y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [matrixOp_apply, WithLp.ofLp_toLp, star_trivial]
  rw [dotProduct_mulVec, mulVec_transpose]

private theorem quadratic_symmetricPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x : State m) :
    ⟪x, matrixOp (symmetricPart M) x⟫ = ⟪x, matrixOp M x⟫ := by
  simp only [symmetricPart, map_smul, map_add, _root_.smul_apply,
    _root_.add_apply, inner_smul_right, inner_add_right]
  have he := inner_matrixOp_transpose M x x
  rw [← he, real_inner_comm (matrixOp M x) x]
  ring

private theorem quadratic_le_largest {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (x : State m) :
    ⟪x, matrixOp M x⟫ ≤ largestSymmetricEigenvalue hm M * ‖x‖ ^ 2 := by
  let h : (symmetricPart M).IsHermitian :=
    (Matrix.isHermitian_add_transpose_self M).smul (by simp)
  rw [← quadratic_symmetricPart]
  change ⟪x, (symmetricPart M).toEuclideanLin x⟫ ≤ h.eigenvalues₀ ⟨0, by simpa using hm⟩ * ‖x‖ ^ 2
  rw [MetaMathlibExt.inner_toEuclideanLin_self_eq_sum h,
    ← h.eigenvectorBasis.sum_sq_inner_left x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_comm x]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  exact h.eigenvalues₀_antitone (show (⟨0, by simpa using hm⟩ : Fin (Fintype.card (Fin m))) ≤
    e.symm i from Nat.zero_le _)

private theorem largest_attained {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    ∃ x : State m, ‖x‖ = 1 ∧ ⟪x, matrixOp M x⟫ = largestSymmetricEigenvalue hm M := by
  let h : (symmetricPart M).IsHermitian :=
    (Matrix.isHermitian_add_transpose_self M).smul (by simp)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let j := e ⟨0, by simpa using hm⟩
  let x := h.eigenvectorBasis j
  have hx : ‖x‖ = 1 := h.eigenvectorBasis.orthonormal.1 j
  refine ⟨x, hx, ?_⟩
  have he : matrixOp (symmetricPart M) x = h.eigenvalues j • x := by
    rw [matrixOp_apply, h.mulVec_eigenvectorBasis]
    rfl
  rw [← quadratic_symmetricPart, he, inner_smul_right, real_inner_self_eq_norm_sq, hx]
  rw [one_pow, mul_one]
  change h.eigenvalues₀ (e.symm j) = _
  rw [show e.symm j = ⟨0, by simpa using hm⟩ from e.symm_apply_apply _]
  rfl

private theorem continuous_largest {m : ℕ} (hm : 0 < m) :
    Continuous (largestSymmetricEigenvalue hm) := by
  have hbound (M K : Matrix (Fin m) (Fin m) ℝ) :
      largestSymmetricEigenvalue hm M - largestSymmetricEigenvalue hm K ≤
        ‖matrixOp M - matrixOp K‖ := by
    obtain ⟨x, hx, hM⟩ := largest_attained hm M
    have hK := quadratic_le_largest hm K x
    rw [hx, one_pow, mul_one] at hK
    have h := real_inner_le_norm x ((matrixOp M - matrixOp K) x)
    rw [_root_.sub_apply, inner_sub_right, hM, hx, one_mul] at h
    have hn := ContinuousLinearMap.le_opNorm (matrixOp M - matrixOp K) x
    rw [hx, mul_one, _root_.sub_apply] at hn
    linarith
  rw [continuous_iff_continuousAt]
  intro M
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hT : ContinuousAt (fun K : Matrix (Fin m) (Fin m) ℝ => matrixOp K) M :=
    matrixOp.continuous.continuousAt
  obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.mp hT ε hε
  refine ⟨δ, hδ, fun K hK => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h := hsub hK
  rw [dist_eq_norm] at h
  have h₁ := (hbound K M).trans_lt h
  have h₂ := hbound M K
  rw [norm_sub_rev] at h₂
  exact ⟨by linarith only [h₂, h], h₁⟩

private theorem primitiveDerivative {a : ℝ → ℝ} (hc : Continuous a) (s t : ℝ) :
    HasDerivAt (fun t => ∫ r in s..t, a r) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private theorem periodicIntegral_nat {a : ℝ → ℝ} (hc : Continuous a)
    (hp : Function.Periodic a 1) (s : ℝ) (m : ℕ) :
    (∫ t in s..(s + m), a t) = (m : ℝ) * ∫ t in (0 : ℝ)..1, a t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s (s + m))
        (hc.intervalIntegrable (s + m) (s + m + 1)), ih,
      hp.intervalIntegral_add_eq (s + m) 0, zero_add, add_mul, one_mul]

-- An integrating factor makes the squared norm nonincreasing. At integer times the
-- exponent depends only on the period integral, uniformly in the starting phase.
private theorem energyDecay_nat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ → ℝ} (hc : Continuous a) (hp : Function.Periodic a 1)
    (s : ℝ) {w w' : ℝ → E} (hw : ∀ t, HasDerivAt w (w' t) t)
    (henergy : ∀ t, ⟪w t, w' t⟫ ≤ a (t + s) * ‖w t‖ ^ 2) (m : ℕ) :
    ‖w m‖ ≤ Real.exp ((m : ℝ) * ∫ t in (0 : ℝ)..1, a t) * ‖w 0‖ := by
  let A : ℝ → ℝ := fun t => ∫ r in s..(t + s), a r
  have hA (t : ℝ) : HasDerivAt A (a (t + s)) t := by
    simpa only [A, Function.comp_def, one_smul] using
      (primitiveDerivative hc s (t + s)).scomp t ((hasDerivAt_id' t).add_const s)
  let p : ℝ → ℝ := fun t => Real.exp (-2 * A t) * ‖w t‖ ^ 2
  have hd (t : ℝ) : HasDerivAt p
      (Real.exp (-2 * A t) * (2 * ⟪w t, w' t⟫ - 2 * a (t + s) * ‖w t‖ ^ 2)) t := by
    have hsq : HasDerivAt (fun r => ‖w r‖ ^ 2) (2 * ⟪w t, w' t⟫) t := by
      convert (hw t).inner (𝕜 := ℝ) (hw t) using 1
      · ext r
        rw [real_inner_self_eq_norm_sq]
      · rw [real_inner_comm (w' t)]
        ring
    convert (((hA t).const_mul (-2)).exp.mul hsq) using 1
    ring
  have ha : Antitone p := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hd t).differentiableAt
    · intro t
      rw [(hd t).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith [henergy t]
  have h := ha (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have h0 : A 0 = 0 := by simp [A]
  have hm : A m = (m : ℝ) * ∫ r in (0 : ℝ)..1, a r := by
    simpa only [A, add_comm (m : ℝ) s] using periodicIntegral_nat hc hp s m
  change Real.exp (-2 * A m) * ‖w m‖ ^ 2 ≤ Real.exp (-2 * A 0) * ‖w 0‖ ^ 2 at h
  rw [h0, mul_zero, Real.exp_zero, one_mul] at h
  have hsq : ‖w m‖ ^ 2 ≤ (Real.exp (A m) * ‖w 0‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have he : Real.exp (-2 * A m) * Real.exp ((2 : ℕ) * A m) = 1 := by
      rw [← Real.exp_add]
      norm_num
    apply le_of_mul_le_mul_left (a := Real.exp (-2 * A m)) _ (Real.exp_pos _)
    simpa only [← mul_assoc, he, one_mul] using h
  rw [← hm]
  exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def transposeOp {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Matrix ι κ ℝ →L[ℝ] Matrix κ ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := transpose_add
      map_smul' := transpose_smul }

private noncomputable def transverseOp {n : ℕ} :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] Matrix (Fin (n + 1)) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i j => M i j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem gram_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {M : Matrix ι κ ℝ}
    (h : Orthonormal ℝ (fun j => (WithLp.toLp 2 (fun i => M i j) : EuclideanSpace ℝ ι))) :
    M.transpose * M = 1 := by
  ext i j
  have he := (orthonormal_iff_ite.mp h) i j
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply, dotProduct,
    Matrix.one_apply, mul_comm] using he

private theorem gram_transverse {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : M.transpose * M = 1) :
    let Z : Matrix (Fin (n + 1)) (Fin n) ℝ := fun i j => M i j.succ
    Z.transpose * Z = 1 := by
  intro Z
  ext i j
  have he := congrFun (congrFun h i.succ) j.succ
  change (∑ k, M k i.succ * M k j.succ) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  simpa only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using he

private theorem norm_matrixOp_of_gram {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ ℝ} (h : M.transpose * M = 1) (x : EuclideanSpace ℝ κ) :
    ‖matrixOp M x‖ = ‖x‖ := by
  have hi := inner_matrixOp_transpose M x (matrixOp M x)
  rw [← matrixOp_mul, h, matrixOp_one, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi

private theorem norm_transposeOp_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ ℝ} (h : M.transpose * M = 1) (x : EuclideanSpace ℝ ι) :
    ‖matrixOp M.transpose x‖ ≤ ‖x‖ := by
  let z := matrixOp M.transpose x
  have h₁ := real_inner_le_norm (matrixOp M z) x
  rw [inner_matrixOp_transpose, norm_matrixOp_of_gram h, real_inner_self_eq_norm_sq] at h₁
  by_contra! hn
  nlinarith [mul_pos (lt_of_le_of_lt (norm_nonneg x) hn) (sub_pos.mpr hn)]

private theorem matrixOp_eq_of_basis {m : ℕ} (A : State m →L[ℝ] State m) :
    matrixOp (fun i j => (A (EuclideanSpace.single j 1)) i : Matrix (Fin m) (Fin m) ℝ) = A := by
  apply DFunLike.ext
  intro x
  have h := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x
  have he : (∑ j : Fin m, x j • EuclideanSpace.single j (1 : ℝ)) = x := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
  ext i
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (A (EuclideanSpace.single j 1)) i
  change (matrixOp M x) i = _
  rw [matrixOp_coord]
  change (∑ j, A (EuclideanSpace.single j 1) i * x j) = A x i
  change (∑ j, A (EuclideanSpace.single j 1) i * x j) = coordinate i (A x)
  conv_rhs => rw [← he]
  simp only [map_sum, map_smul, smul_eq_mul, coordinate_apply, mul_comm]

private theorem matrixOp_orbitJacobian {m : ℕ} (f : State m → State m)
    (u : ℝ → State m) (t : ℝ) : matrixOp (orbitJacobian f u t) = fderiv ℝ f (u t) :=
  matrixOp_eq_of_basis _

private theorem transverseDerivative {n : ℕ}
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O) (t : ℝ) :
    HasDerivAt (transverseFrame O) (deriv (transverseFrame O) t) t := by
  have hh : ContDiff ℝ 1 (transverseFrame O) := transverseOp.contDiff.comp hO
  exact (hh.differentiable one_ne_zero t).hasDerivAt

set_option maxHeartbeats 600000 in
-- Differentiating the Gram identity expands both matrix actions into continuous linear maps.
private theorem transverseGram_derivative {n : ℕ}
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hFrame : ∀ t, (transverseFrame O t).transpose * transverseFrame O t = 1)
    (t : ℝ) (x : State n) :
    matrixOp (deriv (transverseFrame O) t).transpose (matrixOp (transverseFrame O t) x) =
      -matrixOp (transverseFrame O t).transpose (matrixOp (deriv (transverseFrame O) t) x) := by
  let Z := transverseFrame O
  have hz := transverseDerivative hO t
  let A : Matrix (Fin (n + 1)) (Fin n) ℝ →L[ℝ] (State (n + 1) →L[ℝ] State n) :=
    matrixOp.comp transposeOp
  have hleft : HasDerivAt (fun t => matrixOp (Z t).transpose)
      (matrixOp (deriv Z t).transpose) t := A.hasFDerivAt.comp_hasDerivAt t hz
  have hright : HasDerivAt (fun t => matrixOp (Z t) x) (matrixOp (deriv Z t) x) t :=
    (matrixOp.hasFDerivAt.comp_hasDerivAt t hz).clm_apply (hasDerivAt_const t x) |>.congr_deriv
      (by rw [map_zero, add_zero]; rfl)
  have hd := hleft.clm_apply hright
  have hconst : (fun t => matrixOp (Z t).transpose (matrixOp (Z t) x)) = fun _ => x := by
    funext r
    rw [← matrixOp_mul, hFrame, matrixOp_one]
  rw [hconst] at hd
  exact eq_neg_of_add_eq_zero_left (hd.unique (hasDerivAt_const t x))

private theorem frame_split {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M.transpose * M = 1) (x : State (n + 1)) :
    let Z : Matrix (Fin (n + 1)) (Fin n) ℝ := fun i j => M i j.succ
    let v : State (n + 1) := WithLp.toLp 2 fun i => M i 0
    x = (matrixOp M.transpose x 0) • v + matrixOp Z (matrixOp Z.transpose x) := by
  intro Z v
  have ho : M * M.transpose = 1 := mul_eq_one_comm.mp hM
  have he : x = matrixOp M (matrixOp M.transpose x) := by rw [← matrixOp_mul, ho, matrixOp_one]
  ext i
  have hi := congrArg (fun y : State (n + 1) => y i) he
  rw [matrixOp_coord, Fin.sum_univ_succ] at hi
  rw [PiLp.add_apply, PiLp.smul_apply, matrixOp_coord Z, hi, mul_comm (M i 0)]
  rfl

private theorem transverse_velocity_zero {n : ℕ}
    {f : State (n + 1) → State (n + 1)} {u : ℝ → State (n + 1)}
    (huRegular : ∀ t, f (u t) ≠ 0) {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hGram : ∀ t, (O t).transpose * O t = 1)
    (hTangent : ∀ t i, O t i 0 = (‖f (u t)‖⁻¹ • f (u t)) i) (t : ℝ) :
    matrixOp (transverseFrame O t).transpose (f (u t)) = 0 := by
  have h (j : Fin n) := congrFun (congrFun (hGram t) j.succ) 0
  ext j
  have he := h j
  rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right (Fin.succ_ne_zero j)] at he
  simp only [Matrix.transpose_apply, hTangent, PiLp.smul_apply, smul_eq_mul,
    mul_left_comm (O t _ j.succ), ← Finset.mul_sum] at he
  rw [matrixOp_coord]
  change (∑ i, O t i j.succ * f (u t) i) = 0
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (huRegular t)))

private theorem projectedVariation {n : ℕ}
    {f : State (n + 1) → State (n + 1)} (hf : Differentiable ℝ f)
    {u : ℝ → State (n + 1)} (hu : IsIntegralCurve u (fun _ => f))
    (huRegular : ∀ t, f (u t) ≠ 0)
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hGram : ∀ t, (O t).transpose * O t = 1)
    (hTangent : ∀ t i, O t i 0 = (‖f (u t)‖⁻¹ • f (u t)) i)
    (s : ℝ) {w : ℝ → State (n + 1)}
    (hw : ∀ t, HasDerivAt w (fderiv ℝ f (u (t + s)) (w t)) t) (t : ℝ) :
    HasDerivAt (fun t => matrixOp (transverseFrame O (t + s)).transpose (w t))
      (matrixOp (transverseLinearization f u O (t + s))
        (matrixOp (transverseFrame O (t + s)).transpose (w t))) t := by
  let r := t + s
  let Z := transverseFrame O
  let J := fderiv ℝ f (u r)
  let B := matrixOp (deriv Z r).transpose + (matrixOp (Z r).transpose).comp J
  let z := matrixOp (Z r).transpose (w t)
  let A : Matrix (Fin (n + 1)) (Fin n) ℝ →L[ℝ] (State (n + 1) →L[ℝ] State n) :=
    matrixOp.comp transposeOp
  have hz (q : ℝ) : HasDerivAt (fun t => matrixOp (Z t).transpose)
      (matrixOp (deriv Z q).transpose) q :=
    A.hasFDerivAt.comp_hasDerivAt q (transverseDerivative hO q)
  -- Differentiate the vanishing transverse projection of the velocity. This eliminates
  -- the tangent component of the variation from the equation for its projection.
  have hb : B (f (u r)) = 0 := by
    have h := (hz r).clm_apply ((hf (u r)).hasFDerivAt.comp_hasDerivAt r (hu r))
    have he : (fun t => matrixOp (Z t).transpose (f (u t))) = fun _ => 0 := by
      funext q
      exact transverse_velocity_zero huRegular hGram hTangent q
    simp only [Function.comp_def] at h
    rw [he] at h
    exact h.unique (hasDerivAt_const r 0)
  have hw' : w t = ((matrixOp (O r).transpose (w t)) 0 * ‖f (u r)‖⁻¹) • f (u r) +
      matrixOp (Z r) z := by
    have h := frame_split (hGram r) (w t)
    dsimp [Z, z] at h ⊢
    have he : (WithLp.toLp 2 (fun i => O r i 0) : State (n + 1)) = ‖f (u r)‖⁻¹ • f (u r) := by
      ext i
      exact hTangent r i
    rw [he, smul_smul] at h
    exact h
  have hB : B (w t) = matrixOp (transverseLinearization f u O r) z := by
    rw [hw', map_add, map_smul, hb, smul_zero, zero_add]
    simp only [B, _root_.add_apply, ContinuousLinearMap.comp_apply,
      transverseLinearization, map_sub, _root_.sub_apply, matrixOp_mul,
      matrixOp_orbitJacobian]
    rw [transverseGram_derivative hO (fun q => gram_transverse (hGram q))]
    abel
  have hzshift := (hz r).scomp t ((hasDerivAt_id' t).add_const s)
  rw [one_smul] at hzshift
  have h := hzshift.clm_apply (hw t)
  exact h.congr_deriv hB

private theorem periodic_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Differentiable ℝ f) (hp : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro t
  have h := ((hf (t + 1)).hasDerivAt.scomp t ((hasDerivAt_id' t).add_const 1))
  have h' : HasDerivAt f (deriv f (t + 1)) t := by
    simpa only [Function.comp_def, one_smul, funext hp] using h
  exact h'.unique (hf t).hasDerivAt

private noncomputable def opMatrix {m : ℕ} :
    (State m →L[ℝ] State m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A i j => A (EuclideanSpace.single j 1) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem orbitJacobian_continuous {m : ℕ}
    {f : State m → State m} (hf : ContDiff ℝ 2 f) {u : ℝ → State m} (hu : Continuous u) :
    Continuous (orbitJacobian f u) :=
  opMatrix.continuous.comp ((hf.continuous_fderiv (by norm_num)).comp hu)

private theorem transverseLinearization_continuous {n : ℕ}
    {f : State (n + 1) → State (n + 1)} (hf : ContDiff ℝ 2 f)
    {u : ℝ → State (n + 1)} (hu : Continuous u)
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O) :
    Continuous (transverseLinearization f u O) := by
  have hZ : ContDiff ℝ 1 (transverseFrame O) := transverseOp.contDiff.comp hO
  exact ((hZ.continuous.matrix_transpose.matrix_mul (orbitJacobian_continuous hf hu)).matrix_mul
    hZ.continuous).sub (hZ.continuous.matrix_transpose.matrix_mul (hZ.continuous_deriv (by simp)))

private theorem transverseLinearization_periodic {n : ℕ}
    {f : State (n + 1) → State (n + 1)} {u : ℝ → State (n + 1)}
    (hu : Function.Periodic u 1)
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hp : Function.Periodic O 1) :
    Function.Periodic (transverseLinearization f u O) 1 := by
  have hZ : ContDiff ℝ 1 (transverseFrame O) := transverseOp.contDiff.comp hO
  have hpZ : Function.Periodic (transverseFrame O) 1 := by
    intro t
    unfold transverseFrame
    rw [hp t]
  have hperD := periodic_derivative (hZ.differentiable one_ne_zero) hpZ
  intro t
  unfold transverseLinearization
  have hd : deriv (transverseFrame O) (t + 1) = deriv (transverseFrame O) t := hperD t
  rw [hpZ t, hd]
  unfold orbitJacobian
  rw [hu t]

private theorem matrixOp_injective {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Function.Injective (matrixOp (ι := ι) (κ := κ)) := by
  classical
  intro A B h
  ext i j
  have he := congrArg (fun T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι =>
    T (EuclideanSpace.single j 1) i) h
  simpa [matrixOp_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
    Pi.single_apply] using he

private theorem transpose_transverseGram {n : ℕ}
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hZ : ∀ t, (transverseFrame O t).transpose * transverseFrame O t = 1) (t : ℝ) :
    (deriv (transverseFrame O) t).transpose * transverseFrame O t =
      -((transverseFrame O t).transpose * deriv (transverseFrame O) t) := by
  apply matrixOp_injective
  apply DFunLike.ext
  intro x
  simp only [matrixOp_mul, map_neg, _root_.neg_apply]
  exact transverseGram_derivative hO hZ t x

private theorem sym_transverse {n : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hZ : ∀ t, (transverseFrame O t).transpose * transverseFrame O t = 1) (t : ℝ) :
    symmetricPart (transverseLinearization f u O t) =
      (transverseFrame O t).transpose * symmetricPart (orbitJacobian f u t) *
        transverseFrame O t := by
  simp only [symmetricPart, transverseLinearization, transpose_sub, transpose_mul,
    transpose_transpose, transpose_transverseGram hO hZ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  congr 1
  abel

private noncomputable def tangentCoefficient {n : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) : ℝ :=
  ((O t).transpose * orbitJacobian f u t * O t) 0 0

-- The frame derivative contributes only a skew-symmetric term to the transverse block.
-- In fixed coordinates the kernel matrix is a compression with a scalar shift.
private theorem kernelStability_compression {n l : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hGram : ∀ t, (O t).transpose * O t = 1)
    {P : Matrix (Fin (n + 1)) (Fin l) ℝ} (hP : P.transpose * P = 1) (t : ℝ) :
    kernelStabilityMatrix f u O P t =
      P.transpose * symmetricPart (orbitJacobian f u t) * P -
        (tangentCoefficient f u O t / 2) • 1 := by
  let J := orbitJacobian f u t
  let c := tangentCoefficient f u O t
  let B := (O t).transpose * symmetricPart J * O t
  have hsym : (symmetricPart J).transpose = symmetricPart J :=
    (Matrix.isHermitian_add_transpose_self J).smul
      (by simp : IsSelfAdjoint (1 / 2 : ℝ)) |>.isSymm
  have hb : B.transpose = B := by
    simp [B, transpose_mul, hsym, Matrix.mul_assoc]
  have hc : B 0 0 = c := by
    have ht : ((O t).transpose * J.transpose * O t) 0 0 =
        ((O t).transpose * J * O t) 0 0 := by
      have h : ((O t).transpose * J * O t).transpose = (O t).transpose * J.transpose * O t :=
        by simp [transpose_mul, Matrix.mul_assoc]
      exact (congrFun (congrFun h 0) 0).symm
    simp only [B, symmetricPart, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ht, c, tangentCoefficient, J]
    ring
  have hb' (i j : Fin n) : symmetricPart (transverseLinearization f u O t) i j =
      B i.succ j.succ := by
    rw [sym_transverse f u hO (fun q => gram_transverse (hGram q))]
    rfl
  have hfull : partialStabilityMatrix f u O t = B - (c / 2) • 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · change c / 2 = B 0 0 - (c / 2) * (1 : Matrix _ _ ℝ) 0 0
        rw [hc, Matrix.one_apply_eq, mul_one]
        ring
      · change B 0 j.succ = B 0 j.succ - (c / 2) * (1 : Matrix _ _ ℝ) 0 j.succ
        simp [Ne.symm (Fin.succ_ne_zero j)]
    · refine Fin.cases ?_ (fun j => ?_) j
      · change B i.succ 0 = B i.succ 0 - (c / 2) * (1 : Matrix _ _ ℝ) i.succ 0
        simp [Fin.succ_ne_zero i]
      · change symmetricPart (transverseLinearization f u O t) i j -
          (if i = j then c / 2 else 0) =
          B i.succ j.succ - (c / 2) * (1 : Matrix _ _ ℝ) i.succ j.succ
        rw [hb']
        split_ifs <;> simp_all [Matrix.one_apply]
  let Q := (O t).transpose * P
  have hQ : Q.transpose * Q = 1 := by
    simp only [Q, transpose_mul, transpose_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (O t), mul_eq_one_comm.mp (hGram t), Matrix.one_mul,
      hP]
  have hQB : Q.transpose * B * Q = P.transpose * symmetricPart J * P := by
    have hOt := mul_eq_one_comm.mp (hGram t)
    simp only [Q, B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (O t) (O t).transpose, hOt, Matrix.one_mul,
      ← Matrix.mul_assoc (O t) (O t).transpose, hOt, Matrix.one_mul]
  have hG : kernelStabilityMatrix f u O P t = (partialStabilityMatrix f u O t * Q).transpose * Q :=
    rfl
  rw [hG, hfull, transpose_mul, transpose_sub, hb, transpose_smul, transpose_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ, hQB]

-- The tangent coefficient is the logarithmic derivative of the speed, which is periodic.
private theorem integral_tangentCoefficient {n : ℕ}
    {f : State (n + 1) → State (n + 1)} (hf : ContDiff ℝ 2 f)
    {u : ℝ → State (n + 1)} (hu : IsIntegralCurve u (fun _ => f))
    (hp : Function.Periodic u 1) (hreg : ∀ t, f (u t) ≠ 0)
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : Continuous O)
    (hTangent : ∀ t i, O t i 0 = (‖f (u t)‖⁻¹ • f (u t)) i) :
    (∫ t in (0 : ℝ)..1, tangentCoefficient f u O t) = 0 := by
  let v : ℝ → State (n + 1) := fun t => f (u t)
  let ℓ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (‖v t‖ ^ 2)
  have hℓ (t : ℝ) : HasDerivAt ℓ (tangentCoefficient f u O t) t := by
    let A := fderiv ℝ f (u t)
    let w : State (n + 1) := WithLp.toLp 2 fun i => O t i 0
    have hw : w = ‖v t‖⁻¹ • v t := by ext i; exact hTangent t i
    have hc : tangentCoefficient f u O t = ⟪w, A w⟫ := by
      dsimp only [A]
      rw [← matrixOp_orbitJacobian f u t]
      simp only [tangentCoefficient, EuclideanSpace.inner_eq_star_dotProduct, matrixOp_apply,
        star_trivial, w, Matrix.mul_apply, Matrix.transpose_apply, mulVec,
        dotProduct]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hd : HasDerivAt v (A (v t)) t :=
      ((hf.differentiable (by norm_num) (u t)).hasFDerivAt).comp_hasDerivAt t (hu t)
    have h (t' : ℝ) : 0 < ‖v t'‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hreg t')) _
    have hs : HasDerivAt (fun t => ‖v t‖ ^ 2) (2 * ⟪v t, A (v t)⟫) t := by
      convert hd.inner (𝕜 := ℝ) hd using 1
      · ext q
        rw [real_inner_self_eq_norm_sq]
      · rw [real_inner_comm (A (v t))]
        ring
    convert (hs.log (h t).ne').const_mul (1 / 2 : ℝ) using 1
    rw [hc, hw, map_smul, inner_smul_right, inner_smul_left]
    simp only [conj_trivial]
    field_simp [norm_ne_zero_iff.mpr (hreg t)]
  have hcU : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hcont : Continuous (tangentCoefficient f u O) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp
      ((hO.matrix_transpose.matrix_mul (orbitJacobian_continuous hf hcU)).matrix_mul hO))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hℓ t)
    (hcont.intervalIntegrable _ _)]
  simp [ℓ, v, (by simpa using hp 0 : u 1 = u 0)]

end MatrixCalculus

section Network

open scoped Kronecker RealInnerProductSpace

private theorem row_sums_of_ker {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : LinearMap.ker (Matrix.toLin' D) =
      Submodule.span ℝ {fun _ : Fin N => (1 : ℝ)}) :
    ∀ i, ∑ j, D i j = 0 := by
  have h : (fun _ : Fin N => (1 : ℝ)) ∈ LinearMap.ker (Matrix.toLin' D) :=
    hD ▸ Submodule.subset_span (Set.mem_singleton _)
  intro i
  simpa [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using
    congrFun (LinearMap.mem_ker.mp h) i

private theorem firstDifference_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin N) :
    (firstDifference N *ᵥ x) i = x i.succ - x i.castSucc := by
  classical
  have hi : i.succ ≠ i.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp only [Matrix.mulVec, dotProduct, firstDifference]
  calc
    (∑ j, (if j = i.succ then 1 else if j = i.castSucc then -1 else 0) * x j) =
        ∑ j, ((if j = i.succ then 1 else 0) * x j +
          (if j = i.castSucc then -1 else 0) * x j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i.succ <;> simp_all
    _ = _ := by
      simp [Finset.sum_add_distrib, ite_mul, sub_eq_add_neg]

private theorem constant_of_firstDifference_zero {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : firstDifference N *ᵥ x = 0) (i : Fin (N + 1)) : x i = x 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have he := congrFun hx i
    rw [firstDifference_apply] at he
    exact (sub_eq_zero.mp he).trans ih

private theorem mulVec_constant_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i, ∑ j, D i j = 0) (c : ℝ) : D *ᵥ (fun _ => c) = 0 := by
  funext i
  simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hD]

-- Strict dissipation on differences excludes the constant vector from the range of D.
-- A functional on the quotient then gives weights for a mean unaffected by coupling.
private theorem stationaryRow {N : ℕ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hD : ∀ i, ∑ j, D i j = 0) {Dhat : Matrix (Fin N) (Fin N) ℝ}
    (hReduction : firstDifference N * D = Dhat * firstDifference N)
    (hDissipative : ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (Dhat *ᵥ y) < 0) :
    ∃ A : Matrix (Fin 1) (Fin (N + 1)) ℝ, (∑ i, A 0 i) = 1 ∧ A * D = 0 := by
  classical
  let e : Fin (N + 1) → ℝ := fun _ => 1
  let S := LinearMap.range (Matrix.toLin' D)
  have hne : e ∉ S := by
    rintro ⟨x, hx⟩
    change D *ᵥ x = e at hx
    have hz : firstDifference N *ᵥ (D *ᵥ x) = 0 := by
      rw [hx]
      funext i
      simp [firstDifference_apply, e]
    rw [mulVec_mulVec, hReduction, ← mulVec_mulVec] at hz
    have hzero : firstDifference N *ᵥ x = 0 := by
      by_contra hn
      have hh := hDissipative _ hn
      rw [hz, dotProduct_zero] at hh
      exact (lt_irrefl _ hh)
    have he : x = fun _ => x 0 := funext (constant_of_firstDifference_zero hzero)
    rw [he, mulVec_constant_zero hD] at hx
    have hn := congrFun hx 0
    norm_num [e] at hn
  have heS : S.mkQ e ≠ 0 := by
    simpa [Submodule.Quotient.mk_eq_zero] using hne
  let b := Module.Free.chooseBasis ℝ ((Fin (N + 1) → ℝ) ⧸ S)
  have hrep : b.repr (S.mkQ e) ≠ 0 := by
    exact fun h => heS (b.repr.injective (h.trans b.repr.map_zero.symm))
  have hix : ∃ i, b.repr (S.mkQ e) i ≠ 0 := by
    by_contra! h
    exact hrep (DFunLike.ext _ _ (fun i => by simpa using h i))
  obtain ⟨i, hi⟩ := hix
  let m := ((b.repr (S.mkQ e) i)⁻¹ • b.coord i).comp S.mkQ
  let F : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := LinearMap.pi fun _ => m
  let A := Matrix.toLin'.symm F
  have ha : Matrix.toLin' A = F := Matrix.toLin'.apply_symm_apply F
  refine ⟨A, ?_, ?_⟩
  · have h := congrArg (fun M : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) => M e 0) ha
    have heq : F e 0 = 1 := by
      change (b.repr (S.mkQ e) i)⁻¹ * b.repr (S.mkQ e) i = 1
      exact inv_mul_cancel₀ hi
    rw [heq] at h
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, e] using h
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, ha, map_zero]
    apply LinearMap.ext
    intro x
    have hz : S.mkQ (Matrix.toLin' D x) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (LinearMap.mem_range_self _ _)
    ext j
    change ((b.repr (S.mkQ e) i)⁻¹ • b.coord i) (S.mkQ (Matrix.toLin' D x)) = 0
    rw [hz, map_zero]

private theorem matrixOp_kronecker {N M n m : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : NetworkState N n) (i : Fin M) (a : Fin m) :
    matrixOp (A ⊗ₖ B) x (i, a) = ∑ j, A i j * (matrixOp B (oscillator j x)) a := by
  simp only [matrixOp_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp,
    Fintype.sum_prod_type, Matrix.kronecker_apply, ← Finset.mul_sum, mul_assoc]
  rfl

private theorem matrixOp_kronecker_one_left {N n m : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (x : NetworkState N n) (i : Fin N) (a : Fin m) :
    matrixOp ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ B) x (i, a) =
      matrixOp B (oscillator i x) a := by
  classical
  simp [matrixOp_kronecker, Matrix.one_apply, ite_mul]

private theorem contDiff_coupledField {n N : ℕ} {f : State n → State n}
    (hf : ContDiff ℝ 1 f) (D : Matrix (Fin N) (Fin N) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (g : ℝ) :
    ContDiff ℝ 1 (coupledField f D L g) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin n => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  rintro ⟨i, a⟩
  let p := (i, a)
  have hc : ContDiff ℝ 1 (fun x => g * coordinate p (matrixOp (D ⊗ₖ L) x)) :=
    contDiff_const.mul ((coordinate p).contDiff.comp (matrixOp (D ⊗ₖ L)).contDiff)
  have hd := ((coordinate p.2).contDiff.comp (hf.comp (oscillator p.1).contDiff)).add hc
  convert hd using 1
  ext x
  simp only [p, Function.comp_apply, coordinate_apply, matrixOp_kronecker]
  rfl

private theorem coupledField_derivative {n N : ℕ} {f : State n → State n}
    (hf : Differentiable ℝ f) (u : ℝ → State n) (t : ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (g : ℝ) :
    fderiv ℝ (coupledField f D L g) (synchronousOrbit u t) =
      matrixOp ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ orbitJacobian f u t + g • (D ⊗ₖ L)) := by
  let x := synchronousOrbit (N := N) u t
  let R := matrixOp ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ orbitJacobian f u t + g • (D ⊗ₖ L))
  have h : HasFDerivAt (fun y => WithLp.ofLp (coupledField f D L g y))
      ((PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap.comp R) x := by
    have heq : (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap.comp R =
        ContinuousLinearMap.pi (fun p => (coordinate p).comp R) := by
      apply DFunLike.ext
      intro y
      rfl
    rw [heq]
    change HasFDerivAt (fun y p => coupledField f D L g y p) _ x
    apply hasFDerivAt_pi.mpr
    rintro ⟨i, a⟩
    let p := (i, a)
    have hd := (hf (u t)).hasFDerivAt.comp x (oscillator p.1).hasFDerivAt
    have he := ((coordinate p.2).hasFDerivAt.comp x hd).add
      ((coordinate p).hasFDerivAt.comp x (matrixOp (D ⊗ₖ L)).hasFDerivAt |>.const_mul g)
    convert he using 1
    · funext y
      simp only [p, Function.comp_apply, coordinate_apply, matrixOp_kronecker]
      rfl
    · apply DFunLike.ext
      intro y
      change R y p = (fderiv ℝ f (u t) (oscillator p.1 y)) p.2 +
        g * matrixOp (D ⊗ₖ L) y p
      simp only [R, p, map_add, map_smul, _root_.add_apply,
        _root_.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        matrixOp_kronecker_one_left, matrixOp_orbitJacobian]
  have hr := (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp x h
  exact hr.fderiv

private theorem network_inner {N n : ℕ} (x y : NetworkState N n) :
    ⟪x, y⟫ = ∑ i, ⟪oscillator i x, oscillator i y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type]
  rfl

private theorem kronecker_id_column {M N n : ℕ} (D : Matrix (Fin M) (Fin N) ℝ)
    (x : NetworkState N n) (a : Fin n) (i : Fin M) :
    matrixOp (D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) x (i, a) =
      (D *ᵥ fun j => x (j, a)) i := by
  simp only [matrixOp_kronecker, matrixOp_one]
  rfl

private theorem kronecker_dissipation {N n : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (D *ᵥ y) < 0)
    (x : NetworkState N n) :
    let q := ⟪x, matrixOp (D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) x⟫
    q ≤ 0 ∧ (q = 0 → x = 0) := by
  let y : Fin n → Fin N → ℝ := fun a i => x (i, a)
  have he : ⟪x, matrixOp (D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) x⟫ =
      ∑ a, y a ⬝ᵥ (D *ᵥ y a) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_prod_type, kronecker_id_column]
    rw [Finset.sum_comm]
    simp [y, mul_comm]
  have hle (a : Fin n) : y a ⬝ᵥ (D *ᵥ y a) ≤ 0 := by
    by_cases h : y a = 0
    · simp [h]
    · exact (hD _ h).le
  rw [he]
  refine ⟨Finset.sum_nonpos (fun a _ => hle a), fun hz => ?_⟩
  have hcol (a : Fin n) : y a = 0 := by
    by_contra h
    have hlt := Finset.sum_neg' (fun b _ => hle b) ⟨a, Finset.mem_univ _, hD _ h⟩
    exact hlt.ne hz
  ext p
  exact congrFun (hcol p.2) p.1

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem positiveSquare {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R.transpose = R ∧ R * R = L := by
  let R := CFC.sqrt L
  have hR := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian
  exact ⟨R, hR.isSymm, CFC.sqrt_mul_sqrt_self L hL.nonneg⟩

private theorem reduced_dissipation {N n : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (D *ᵥ y) < 0)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) (x : NetworkState N n) :
    let q := ⟪x, matrixOp (D ⊗ₖ L) x⟫
    q ≤ 0 ∧ (q = 0 → ∀ i, Matrix.toLin' L (WithLp.ofLp (oscillator i x)) = 0) := by
  obtain ⟨R, hRt, hR⟩ := positiveSquare hL
  let C := (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ R
  let B := D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have hCt : C.transpose = C := by
    ext i j
    rw [Matrix.transpose_apply]
    change (1 : Matrix (Fin N) (Fin N) ℝ) j.1 i.1 * R j.2 i.2 =
      (1 : Matrix (Fin N) (Fin N) ℝ) i.1 j.1 * R i.2 j.2
    rw [← Matrix.transpose_apply R i.2 j.2, hRt]
    simp [Matrix.one_apply, eq_comm]
  have hCB : C.transpose * B * C = D ⊗ₖ L := by
    simp only [hCt, C, B, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hR]
  have h := kronecker_dissipation hD (matrixOp C x)
  change ⟪matrixOp C x, matrixOp B (matrixOp C x)⟫ ≤ 0 ∧ _ at h
  rw [inner_matrixOp_transpose, ← matrixOp_mul, ← matrixOp_mul, hCB] at h
  refine ⟨h.1, fun hz i => ?_⟩
  have hzero := h.2 hz
  have hh := congrArg (matrixOp C) hzero
  rw [← matrixOp_mul, map_zero] at hh
  simp only [C, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hR] at hh
  funext a
  have hia := congrArg (fun z : NetworkState N n => z (i, a)) hh
  rw [matrixOp_kronecker_one_left] at hia
  simpa only [matrixOp_apply, Matrix.toLin'_apply, WithLp.ofLp_toLp, PiLp.zero_apply,
    Pi.zero_apply] using hia

-- On the compact set of unit directions where the uncoupled bound fails by at least ε,
-- dissipation is strictly positive. Its minimum gives one threshold for every phase.
private theorem compact_penalty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hpA : Function.Periodic A 1) (B : E →L[ℝ] E) {a : ℝ → ℝ} (ha : Continuous a)
    (hpa : Function.Periodic a 1)
    (hB : ∀ x, ⟪x, B x⟫ ≤ 0)
    (hzero : ∀ t x, ⟪x, B x⟫ = 0 → ⟪x, A t x⟫ ≤ a t * ‖x‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g > g₀, ∀ t x, ⟪x, (A t + g • B) x⟫ ≤ (a t + ε) * ‖x‖ ^ 2 := by
  let K : Set (ℝ × E) := Set.Icc 0 1 ×ˢ Metric.sphere 0 1
  let loss : ℝ × E → ℝ := fun p => ⟪p.2, A p.1 p.2⟫ - a p.1
  let damp : ℝ × E → ℝ := fun p => -⟪p.2, B p.2⟫
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hc : Continuous loss :=
    (continuous_snd.inner ((hA.comp continuous_fst).clm_apply continuous_snd)).sub
      (ha.comp continuous_fst)
  have hd : Continuous damp := (continuous_snd.inner (B.continuous.comp continuous_snd)).neg
  let U : Set (ℝ × E) := K ∩ {p | ε ≤ loss p}
  have hU : IsCompact U := hK.inter_right (isClosed_le continuous_const hc)
  have hpositive (p : ℝ × E) (hp : p ∈ U) : 0 < damp p := by
    have hnon := hB p.2
    have hnorm : ‖p.2‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hp.1.2
    dsimp only [damp]
    by_contra! hh
    have hz := hzero p.1 p.2 (by linarith)
    rw [hnorm, one_pow, mul_one] at hz
    have hbad : ε ≤ loss p := hp.2
    dsimp [loss] at hbad
    linarith
  have huniform : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g > g₀, ∀ p ∈ K, loss p - g * damp p ≤ ε := by
    by_cases hne : U.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hU.exists_isMinOn hne hd.continuousOn
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
      let g₀ := (|M| + 1) / damp p
      have hg₀ : 0 < g₀ := div_pos (by positivity) (hpositive p hp)
      refine ⟨g₀, hg₀, fun g hg q hq => ?_⟩
      have hgpos := hg₀.trans hg
      by_cases hbad : ε ≤ loss q
      · have hqU : q ∈ U := ⟨hq, hbad⟩
        have hb := (div_lt_iff₀ (hpositive p hp)).mp hg
        have hl := (le_abs_self (loss q)).trans (by simpa [Real.norm_eq_abs] using hM q hq)
        have hm : damp p ≤ damp q := hmin hqU
        linarith [mul_le_mul_of_nonneg_left hm hgpos.le, le_abs_self M]
      · have hb := hB q.2
        dsimp [damp]
        linarith [mul_nonneg hgpos.le (neg_nonneg.mpr hb)]
    · refine ⟨1, one_pos, fun g hg q hq => ?_⟩
      have hq' : loss q < ε := lt_of_not_ge fun h => hne ⟨q, hq, h⟩
      have hb := hB q.2
      dsimp [damp]
      linarith [mul_nonneg (zero_lt_one.trans hg).le (neg_nonneg.mpr hb)]
  obtain ⟨g₀, hg₀, hg⟩ := huniform
  refine ⟨g₀, hg₀, fun g hgg t x => ?_⟩
  let pair : ℝ → (E →L[ℝ] E) × ℝ := fun t => (A t, a t)
  have hper : Function.Periodic pair 1 := fun t => Prod.ext (hpA t) (hpa t)
  have him : pair '' Set.Icc 0 1 = Set.range pair := by simpa using hper.image_Icc one_pos 0
  obtain ⟨t', ht', he⟩ := him.symm ▸ Set.mem_range_self (f := pair) t
  have heA : A t' = A t := congrArg Prod.fst he
  have hea : a t' = a t := congrArg Prod.snd he
  rw [← heA, ← hea]
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let z := ‖x‖⁻¹ • x
  have hez : x = ‖x‖ • z := (smul_inv_smul₀ hn.ne' x).symm
  have hz : ‖z‖ = 1 := by simp [z, norm_smul, hn.ne']
  have hq : (t', z) ∈ K := ⟨ht', by simpa [Metric.mem_sphere, dist_zero_right] using hz⟩
  have h := hg g hgg (t', z) hq
  simp only [loss, damp] at h
  have hbound : ⟪z, A t' z⟫ + g * ⟪z, B z⟫ ≤ a t' + ε := by linarith
  nth_rw 1 2 [hez]
  rw [map_smul, inner_smul_right, inner_smul_left]
  simp only [conj_trivial, _root_.add_apply, _root_.smul_apply,
    inner_add_right, inner_smul_right]
  convert mul_le_mul_of_nonneg_left hbound (sq_nonneg ‖x‖) using 1 <;> ring

private theorem kernel_quadratic {n l : ℕ} (hl : 0 < l)
    {f : State (n + 1) → State (n + 1)} {u : ℝ → State (n + 1)}
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hGram : ∀ t, (O t).transpose * O t = 1)
    {P : Matrix (Fin (n + 1)) (Fin l) ℝ} (hP : P.transpose * P = 1)
    (t : ℝ) (v : State l) :
    ⟪matrixOp P v, matrixOp (orbitJacobian f u t) (matrixOp P v)⟫ ≤
      (largestSymmetricEigenvalue hl (kernelStabilityMatrix f u O P t) +
        tangentCoefficient f u O t / 2) * ‖matrixOp P v‖ ^ 2 := by
  have h := quadratic_le_largest hl (kernelStabilityMatrix f u O P t) v
  rw [kernelStability_compression f u hO hGram hP] at h
  rw [norm_matrixOp_of_gram hP, ← quadratic_symmetricPart]
  rw [map_sub, _root_.sub_apply, inner_sub_right, map_smul,
    _root_.smul_apply, matrixOp_one, inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  rw [matrixOp_mul, matrixOp_mul, ← inner_matrixOp_transpose P] at h
  rw [kernelStability_compression f u hO hGram hP, add_mul]
  exact sub_le_iff_le_add.mp h

private theorem reduced_rate {n N : ℕ}
    {f : State (n + 1) → State (n + 1)} (hf : ContDiff ℝ 2 f)
    {u : ℝ → State (n + 1)} (hu : IsIntegralCurve u (fun _ => f))
    (huPeriod : Function.Periodic u 1) (huRegular : ∀ t, f (u t) ≠ 0)
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hOPeriod : Function.Periodic O 1) (hGram : ∀ t, (O t).transpose * O t = 1)
    (hTangent : ∀ t i, O t i 0 = (‖f (u t)‖⁻¹ • f (u t)) i)
    {Dhat : Matrix (Fin N) (Fin N) ℝ}
    (hDissipative : ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (Dhat *ᵥ y) < 0)
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hL : L.PosSemidef)
    (hCoupling : L.PosDef ∨ ∃ (l : ℕ) (hl : 0 < l)
      (P : Matrix (Fin (n + 1)) (Fin l) ℝ),
      Orthonormal ℝ (fun j => (WithLp.toLp 2 (fun i => P i j) : State (n + 1))) ∧
      LinearMap.range (Matrix.toLin' P) = LinearMap.ker (Matrix.toLin' L) ∧
      IntervalIntegrable
        (fun t => largestSymmetricEigenvalue hl (kernelStabilityMatrix f u O P t)) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1,
        largestSymmetricEigenvalue hl (kernelStabilityMatrix f u O P t)) < 0) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∃ a : ℝ → ℝ, Continuous a ∧ Function.Periodic a 1 ∧
      (∫ t in (0 : ℝ)..1, a t) < 0 ∧
      ∀ g > g₀, ∀ t (x : NetworkState N (n + 1)),
        ⟪x, matrixOp ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ orbitJacobian f u t +
          g • (Dhat ⊗ₖ L)) x⟫ ≤ a t * ‖x‖ ^ 2 := by
  let J := orbitJacobian f u
  have hUc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hJc : Continuous J := orbitJacobian_continuous hf hUc
  have hJp : Function.Periodic J 1 := by
    intro t
    unfold J orbitJacobian
    rw [huPeriod t]
  let A : ℝ → NetworkState N (n + 1) →L[ℝ] NetworkState N (n + 1) :=
    fun t => matrixOp ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ J t)
  let B := matrixOp (Dhat ⊗ₖ L)
  have hAc : Continuous A := by
    apply matrixOp.continuous.comp
    exact continuous_matrix fun i j => continuous_const.mul
      ((continuous_apply j.2).comp ((continuous_apply i.2).comp hJc))
  have hAp : Function.Periodic A 1 := fun t => congrArg
    (fun J => matrixOp ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ J)) (hJp t)
  have hB (x : NetworkState N (n + 1)) := reduced_dissipation hDissipative hL x
  have hs : ∃ a : ℝ → ℝ, Continuous a ∧ Function.Periodic a 1 ∧
      (∫ t in (0 : ℝ)..1, a t) < 0 ∧
      ∀ t x, ⟪x, B x⟫ = 0 → ⟪x, A t x⟫ ≤ a t * ‖x‖ ^ 2 := by
    rcases hCoupling with hfull | ⟨l, hl, P, hP, hker, hint, hneg⟩
    · refine ⟨fun _ => -1, continuous_const, fun _ => rfl, by norm_num, ?_⟩
      intro t x hx
      have hx' : x = 0 := by
        ext i
        have hh := (hB x).2 hx i.1
        have hz : WithLp.ofLp (oscillator i.1 x) = 0 := by
          by_contra hne
          have h := hfull.dotProduct_mulVec_pos hne
          rw [← Matrix.toLin'_apply, hh, dotProduct_zero] at h
          exact lt_irrefl _ h
        exact congrFun hz i.2
      simp [hx']
    · have hPg := gram_eq_one hP
      let c := tangentCoefficient f u O
      have hc : Continuous c :=
        (continuous_apply 0).comp ((continuous_apply 0).comp
          ((hO.continuous.matrix_transpose.matrix_mul hJc).matrix_mul hO.continuous))
      have hcp : Function.Periodic c 1 := by
        intro t
        unfold c tangentCoefficient
        rw [hOPeriod t, show orbitJacobian f u (t + 1) = orbitJacobian f u t from hJp t]
      let S := kernelStabilityMatrix f u O P
      have hS (t : ℝ) := kernelStability_compression f u hO hGram hPg t
      have hSc : Continuous S := by
        rw [show S = _ from funext hS]
        have hsym : Continuous fun t => symmetricPart (orbitJacobian f u t) :=
          (hJc.add hJc.matrix_transpose).const_smul (1 / 2 : ℝ)
        exact ((continuous_const.matrix_mul hsym).matrix_mul continuous_const).sub
          ((hc.div_const 2).smul continuous_const)
      have hSp : Function.Periodic S 1 := by
        intro t
        change kernelStabilityMatrix f u O P (t + 1) = kernelStabilityMatrix f u O P t
        rw [hS, hS, show tangentCoefficient f u O (t + 1) = tangentCoefficient f u O t from hcp t,
          show orbitJacobian f u (t + 1) = orbitJacobian f u t from hJp t]
      let b : ℝ → ℝ := fun t => largestSymmetricEigenvalue hl (S t) + c t / 2
      have hb : Continuous b := ((continuous_largest hl).comp hSc).add (hc.div_const 2)
      refine ⟨b, hb, fun t => by dsimp [b]; rw [hSp t, hcp t], ?_, ?_⟩
      · have hi : (∫ t in (0 : ℝ)..1, c t / 2) = 0 := by
          rw [intervalIntegral.integral_div,
            integral_tangentCoefficient hf hu huPeriod huRegular hO.continuous hTangent, zero_div]
        rw [intervalIntegral.integral_add hint ((hc.div_const 2).intervalIntegrable _ _), hi,
          add_zero]
        exact hneg
      · intro t x hx
        rw [network_inner, ← real_inner_self_eq_norm_sq x, network_inner, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hmem : WithLp.ofLp (oscillator i x) ∈ LinearMap.range (Matrix.toLin' P) :=
          hker.symm ▸ LinearMap.mem_ker.mpr ((hB x).2 hx i)
        obtain ⟨v, hv⟩ := hmem
        have he : matrixOp P (WithLp.toLp 2 v) = oscillator i x := by
          rw [matrixOp_apply]
          change WithLp.toLp 2 (Matrix.toLin' P v) = _
          rw [hv, WithLp.toLp_ofLp]
        have hrow : oscillator i (A t x) = matrixOp (J t) (oscillator i x) := by
          ext j
          exact matrixOp_kronecker_one_left (J t) x i j
        rw [hrow, real_inner_self_eq_norm_sq, ← he]
        exact kernel_quadratic hl hO hGram hPg t (WithLp.toLp 2 v)
  obtain ⟨a, ha, hap, hneg, hz⟩ := hs
  let ε := -(∫ t in (0 : ℝ)..1, a t) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨g₀, hg₀, hg⟩ := compact_penalty hAc hAp B ha hap (fun x => (hB x).1) hz hε
  refine ⟨g₀, hg₀, fun t => a t + ε, ha.add continuous_const, fun t => congrArg (· + ε) (hap t),
    ?_, ?_⟩
  · rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    dsimp [ε]
    linarith
  · intro g hgg t x
    simpa only [map_add, map_smul] using hg g hgg t x

private noncomputable def averageOp {n N : ℕ} (A : Matrix (Fin 1) (Fin N) ℝ) :
    NetworkState N n →L[ℝ] State n :=
  (oscillator 0).comp (matrixOp (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))

private noncomputable def differenceOp {n N : ℕ} :
    NetworkState (N + 1) n →L[ℝ] NetworkState N n :=
  matrixOp (firstDifference N ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))

private theorem average_synchronous {n N : ℕ} {A : Matrix (Fin 1) (Fin N) ℝ}
    (hA : (∑ i, A 0 i) = 1) (x : State n) :
    averageOp A (synchronousMap x) = x := by
  ext a
  change matrixOp (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (synchronousMap x) (0, a) = x a
  rw [matrixOp_kronecker]
  simp only [oscillator_synchronousMap, matrixOp_one, ← Finset.sum_mul, hA, one_mul]

private theorem difference_synchronous {n N : ℕ} (x : State n) :
    differenceOp (N := N) (synchronousMap x) = 0 := by
  ext p
  change matrixOp (firstDifference N ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
    (synchronousMap x) p = 0
  obtain ⟨i, a⟩ := p
  rw [kronecker_id_column, firstDifference_apply]
  exact sub_self _

private theorem norm_le_average_difference {n N : ℕ} {A : Matrix (Fin 1) (Fin (N + 1)) ℝ}
    (hA : (∑ i, A 0 i) = 1) :
    ∃ C > 0, ∀ x : NetworkState (N + 1) n,
      ‖x‖ ≤ C * (‖averageOp A x‖ + ‖differenceOp x‖) := by
  let H := (averageOp (n := n) A).prod differenceOp
  have hinj : Function.Injective H := by
    have hzero (x : NetworkState (N + 1) n) (hx : H x = 0) : x = 0 := by
      have hav : averageOp A x = 0 := congrArg Prod.fst hx
      have hd : differenceOp x = 0 := congrArg Prod.snd hx
      have he : x = synchronousMap (oscillator 0 x) := by
        ext p
        obtain ⟨i, a⟩ := p
        have hcol : firstDifference N *ᵥ (fun j => x (j, a)) = 0 := by
          funext j
          have hj := congrArg (fun y : NetworkState N n => y (j, a)) hd
          change matrixOp (firstDifference N ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) x (j, a) = 0 at hj
          rw [kronecker_id_column] at hj
          exact hj
        exact constant_of_firstDifference_zero hcol i
      rw [he, average_synchronous hA] at hav
      rw [he, hav, map_zero]
    intro x y he
    apply sub_eq_zero.mp
    exact hzero _ (by rw [map_sub, he, sub_self])
  obtain ⟨I, hI⟩ := LinearMap.exists_leftInverse_of_injective H.toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  let R := I.toContinuousLinearMap
  refine ⟨max ‖R‖ 1, zero_lt_one.trans_le (le_max_right _ _), fun x => ?_⟩
  have hIx : R (H x) = x := DFunLike.congr_fun hI x
  calc
    ‖x‖ = ‖R (H x)‖ := congrArg norm hIx.symm
    _ ≤ ‖R‖ * ‖H x‖ := R.le_opNorm _
    _ ≤ max ‖R‖ 1 * (‖averageOp A x‖ + ‖differenceOp x‖) := by
      apply mul_le_mul (le_max_left _ _) _ (norm_nonneg _) (le_max_left _ _ |>.trans'
        (norm_nonneg _))
      change max ‖averageOp A x‖ ‖differenceOp x‖ ≤ _
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

private theorem difference_variation {n N : ℕ}
    {f : State n → State n} (hf : Differentiable ℝ f) (u : ℝ → State n)
    {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {Dhat : Matrix (Fin N) (Fin N) ℝ}
    (hS : firstDifference N * D = Dhat * firstDifference N)
    (L : Matrix (Fin n) (Fin n) ℝ) (g s : ℝ)
    {w : ℝ → NetworkState (N + 1) n}
    (hw : ∀ t, HasDerivAt w
      (fderiv ℝ (coupledField f D L g) (synchronousOrbit u (t + s)) (w t)) t)
    (t : ℝ) :
    HasDerivAt (fun t => differenceOp (w t))
      (matrixOp ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ orbitJacobian f u (t + s) +
        g • (Dhat ⊗ₖ L)) (differenceOp (w t))) t := by
  have hd := differenceOp.hasFDerivAt.comp_hasDerivAt t (hw t)
  apply hd.congr_deriv
  dsimp [differenceOp]
  rw [coupledField_derivative hf, ← matrixOp_mul, ← matrixOp_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hS]

private theorem average_variation {n N : ℕ}
    {f : State n → State n} (hf : Differentiable ℝ f) (u : ℝ → State n)
    {D : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin 1) (Fin N) ℝ}
    (hA : A * D = 0) (L : Matrix (Fin n) (Fin n) ℝ) (g s : ℝ)
    {w : ℝ → NetworkState N n}
    (hw : ∀ t, HasDerivAt w
      (fderiv ℝ (coupledField f D L g) (synchronousOrbit u (t + s)) (w t)) t)
    (t : ℝ) :
    HasDerivAt (fun t => averageOp A (w t))
      (fderiv ℝ f (u (t + s)) (averageOp A (w t))) t := by
  have hd := (averageOp A).hasFDerivAt.comp_hasDerivAt t (hw t)
  apply hd.congr_deriv
  unfold averageOp
  simp only [ContinuousLinearMap.comp_apply]
  rw [coupledField_derivative hf, ← matrixOp_mul]
  simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, hA, Matrix.zero_kronecker, smul_zero, add_zero]
  rw [← matrixOp_orbitJacobian f u (t + s)]
  ext a
  change matrixOp (A ⊗ₖ orbitJacobian f u (t + s)) (w t) (0, a) = _
  have h := matrixOp_kronecker_one_left (orbitJacobian f u (t + s))
    (matrixOp (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (w t)) 0 a
  rw [← matrixOp_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h
  exact h

private theorem localVariation_bound {n : ℕ} (hn : 0 < n)
    {f : State (n + 1) → State (n + 1)} (hf : ContDiff ℝ 2 f)
    {u : ℝ → State (n + 1)} (hu : IsIntegralCurve u (fun _ => f))
    (huPeriod : Function.Periodic u 1) (huRegular : ∀ t, f (u t) ≠ 0)
    {O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : ContDiff ℝ 1 O)
    (hOPeriod : Function.Periodic O 1) (hGram : ∀ t, (O t).transpose * O t = 1)
    (hTangent : ∀ t i, O t i 0 = (‖f (u t)‖⁻¹ • f (u t)) i)
    {μ : ℝ}
    (hLocalStability : (∫ t in (0 : ℝ)..1,
      largestSymmetricEigenvalue hn (transverseLinearization f u O t)) = -μ)
    (s : ℝ) (w : ℝ → State (n + 1))
    (hw : ∀ t, HasDerivAt w (fderiv ℝ f (u (t + s)) (w t)) t) (m : ℕ) :
    ∃ a : ℝ, ‖w m - a • f (u (m + s))‖ ≤ Real.exp (-(μ * m)) * ‖w 0‖ := by
  let Z := transverseFrame O
  let z := fun t => matrixOp (Z (t + s)).transpose (w t)
  let J := transverseLinearization f u O
  let b := fun t => largestSymmetricEigenvalue hn (J t)
  have hz := projectedVariation (hf.differentiable (by norm_num)) hu huRegular hO
    hGram hTangent s hw
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hb : Continuous b :=
    (continuous_largest hn).comp (transverseLinearization_continuous hf hc hO)
  have hp : Function.Periodic b 1 :=
    (transverseLinearization_periodic (f := f) huPeriod hO hOPeriod).comp
      (largestSymmetricEigenvalue hn)
  have henergy (t : ℝ) :
      ⟪z t, matrixOp (J (t + s)) (z t)⟫ ≤ b (t + s) * ‖z t‖ ^ 2 := quadratic_le_largest hn _ _
  have hdec := energyDecay_nat hb hp s hz henergy m
  have hintegral : (∫ t in (0 : ℝ)..1, b t) = -μ := hLocalStability
  rw [hintegral, mul_neg, mul_comm (m : ℝ)] at hdec
  let r := (m : ℝ) + s
  have h := frame_split (hGram r) (w m)
  have he : (WithLp.toLp 2 (fun i => O r i 0) : State (n + 1)) =
      ‖f (u r)‖⁻¹ • f (u r) := by ext i; exact hTangent r i
  let a := matrixOp (O r).transpose (w m) 0 * ‖f (u r)‖⁻¹
  have hsplit : w m = a • f (u r) + matrixOp (Z r) (z m) := by
    dsimp [a, Z, z, r] at h ⊢
    rw [he, smul_smul] at h
    exact h
  refine ⟨a, ?_⟩
  have hh : w m - a • f (u r) = matrixOp (Z r) (z m) := by
    rw [hsplit]
    abel
  have hZ : (Z r).transpose * Z r = 1 := gram_transverse (hGram r)
  rw [hh, norm_matrixOp_of_gram hZ]
  exact hdec.trans (mul_le_mul_of_nonneg_left
    (norm_transposeOp_le (gram_transverse (hGram (0 + s))) (w 0)) (Real.exp_pos _).le)

end Network

/-- **Synchronization of coupled limit cycles** (Medvedev, Theorem 2.10).
A `C²` field with a nonstationary 1-periodic orbit and a periodic orthonormal frame has
an exponentially stable synchronous cycle for every sufficiently large positive separable
coupling strength, provided the averaged largest symmetric transverse eigenvalue is negative,
the reduced network is strictly dissipative, and the local coupling is symmetric positive
semidefinite. Full coupling requires no additional condition. Partial coupling requires the
negative average of the largest eigenvalue of `G` on the entire kernel of `L`.

The local dimension is `n + 1 ≥ 2` and the network size is `N + 1 ≥ 2`. A `C¹` periodic
frame and integrability of the eigenvalue functions make the moving-frame and average
conditions explicit. The conclusion uses distance to the synchronous orbit, retaining the
neutral common phase of an autonomous cycle, and includes forward-solution existence.

Source: Georgi S. Medvedev, "Synchronization of Coupled Limit Cycles", Journal of Nonlinear
Science 21 (2011), 441–464, https://doi.org/10.1007/s00332-010-9088-4;
arXiv:1005.4074, Assumptions 2.2 and 2.9, Definitions 2.4, 2.5 and 2.7, Theorem 2.10. -/
public theorem exists_exponentiallyStable_synchronousCycle
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (f : State (n + 1) → State (n + 1)) (hf : ContDiff ℝ 2 f)
    (u : ℝ → State (n + 1)) (hu : IsIntegralCurve u (fun _ => f))
    (huPeriod : Function.Periodic u 1) (huRegular : ∀ t, f (u t) ≠ 0)
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hO : ContDiff ℝ 1 O) (hOPeriod : Function.Periodic O 1)
    (hFrame : ∀ t, Orthonormal ℝ
      (fun j => (WithLp.toLp 2 (fun i => O t i j) : State (n + 1))))
    (hTangent : ∀ t i, O t i 0 = (‖f (u t)‖⁻¹ • f (u t)) i)
    (μ : ℝ) (hμ : 0 < μ)
    (hLocalIntegrable : IntervalIntegrable
      (fun t => largestSymmetricEigenvalue hn (transverseLinearization f u O t)) volume 0 1)
    (hLocalStability : (∫ t in (0 : ℝ)..1,
      largestSymmetricEigenvalue hn (transverseLinearization f u O t)) = -μ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hKernel : LinearMap.ker (Matrix.toLin' D) =
      Submodule.span ℝ {fun _ : Fin (N + 1) => (1 : ℝ)})
    (Dhat : Matrix (Fin N) (Fin N) ℝ)
    (hReduction : firstDifference N * D = Dhat * firstDifference N)
    (hDissipative : ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (Dhat *ᵥ y) < 0)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hL : L.PosSemidef)
    (hCoupling : L.PosDef ∨ ∃ (l : ℕ) (hl : 0 < l)
      (P : Matrix (Fin (n + 1)) (Fin l) ℝ),
      Orthonormal ℝ (fun j => (WithLp.toLp 2 (fun i => P i j) : State (n + 1))) ∧
      LinearMap.range (Matrix.toLin' P) = LinearMap.ker (Matrix.toLin' L) ∧
      IntervalIntegrable
        (fun t => largestSymmetricEigenvalue hl (kernelStabilityMatrix f u O P t)) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1,
        largestSymmetricEigenvalue hl (kernelStabilityMatrix f u O P t)) < 0) :
    ∃ g₀ > 0, ∀ g : ℝ, g₀ < g →
      ExponentiallyStableCycle (coupledField f D L g) (synchronousOrbit u)
    := by
  -- The estimates allow an empty difference space and prove continuity of the integrand.
  have _ := hN
  have _ := hLocalIntegrable
  have hD := row_sums_of_ker hKernel
  have hGram (t : ℝ) := gram_eq_one (hFrame t)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨A, hA, hAD⟩ := stationaryRow hD hReduction hDissipative
  obtain ⟨C, hC, hnorm⟩ := norm_le_average_difference (n := n + 1) hA
  obtain ⟨g₀, hg₀, b, hb, hbp, hbneg, henergy⟩ :=
    reduced_rate hf hu huPeriod huRegular hO hOPeriod hGram hTangent hDissipative hL hCoupling
  refine ⟨g₀, hg₀, fun g hg => ?_⟩
  obtain ⟨hU, hreg⟩ := synchronousOrbit_integralCurve_and_regular hu huRegular hD L g
  have hp : Function.Periodic (synchronousOrbit (N := N + 1) u) 1 :=
    fun t => congrArg (synchronousMap (N := N + 1)) (huPeriod t)
  apply orbitalStability_of_variation (contDiff_coupledField (hf.of_le (by norm_num)) D L g)
    hU hp hreg
  intro ε hε
  -- Choose a common number of periods for decay of the transverse mean and differences.
  let r := min μ (-(∫ t in (0 : ℝ)..1, b t))
  have hr : 0 < r := lt_min hμ (neg_pos.mpr hbneg)
  let v : NetworkState (N + 1) (n + 1) →L[ℝ] State (n + 1) := averageOp A
  let d : NetworkState (N + 1) (n + 1) →L[ℝ] NetworkState N (n + 1) := differenceOp
  let K := C * (‖v‖ + ‖d‖)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (K / ε / r))
  have hmpos : 0 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hK : K * Real.exp (-(r * (m : ℝ))) ≤ ε := by
    have h := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hm)
    have he := Real.add_one_le_exp (r * (m : ℝ))
    have h' : K / ε < Real.exp (r * (m : ℝ)) := by linarith [mul_comm (m : ℝ) r]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr
      (by simpa only [mul_comm] using ((div_lt_iff₀ hε).mp h').le)
  refine ⟨m, hmpos, fun s w hw => ?_⟩
  have hav := average_variation hfd u hAD L g s hw
  have hd := difference_variation hfd u hReduction L g s hw
  obtain ⟨a, ha⟩ := localVariation_bound hn hf hu huPeriod huRegular hO hOPeriod hGram
    hTangent hLocalStability s (fun t => v (w t)) hav m
  have hdiff := energyDecay_nat hb hbp s hd (fun t => henergy g hg (t + s) (d (w t))) m
  have he1 : Real.exp (-(μ * (m : ℝ))) ≤ Real.exp (-(r * (m : ℝ))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hmpos.le)
  have he2 : Real.exp ((m : ℝ) * ∫ t in (0 : ℝ)..1, b t) ≤ Real.exp (-(r * (m : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right μ (-(∫ t in (0 : ℝ)..1, b t))) hmpos.le
    linarith only [h, mul_comm (m : ℝ) (∫ t in (0 : ℝ)..1, b t)]
  -- Removing the common phase leaves all differences unchanged.
  let x := w m - a • synchronousMap (f (u (m + s)))
  have hxv : v x = v (w m) - a • f (u (m + s)) := by
    simp only [x, v, map_sub, map_smul, average_synchronous hA]
  have hxd : d x = d (w m) := by
    simp only [x, d, map_sub, map_smul, difference_synchronous, smul_zero, sub_zero]
  refine ⟨a, ?_⟩
  have hsync : coupledField f D L g (synchronousOrbit u (m + s)) =
      synchronousMap (f (u (m + s))) :=
    coupledField_synchronousMap f D L g hD _
  rw [hsync]
  change ‖x‖ ≤ ε * ‖w 0‖
  let E := Real.exp (-(r * (m : ℝ)))
  have hav' : ‖v x‖ ≤ E * (‖v‖ * ‖w 0‖) := by
    rw [hxv]
    exact ha.trans ((mul_le_mul_of_nonneg_right he1 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (v.le_opNorm _) (Real.exp_pos _).le))
  have hd' : ‖d x‖ ≤ E * (‖d‖ * ‖w 0‖) := by
    rw [hxd]
    exact hdiff.trans ((mul_le_mul_of_nonneg_right he2 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (d.le_opNorm _) (Real.exp_pos _).le))
  calc
    ‖x‖ ≤ C * (‖v x‖ + ‖d x‖) := hnorm x
    _ ≤ C * (E * (‖v‖ * ‖w 0‖) + E * (‖d‖ * ‖w 0‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add hav' hd') hC.le
    _ = K * E * ‖w 0‖ := by dsimp [K]; ring
    _ ≤ ε * ‖w 0‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

end WantedExt.Biology.CoupledLimitCycleSynchronizationWanted
