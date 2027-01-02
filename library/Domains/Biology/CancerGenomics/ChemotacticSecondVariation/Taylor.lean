/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Separation
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor estimates for the phase-field reactions

Each nonlinear term is a scalar coefficient of the phase multiplying an affine function of
the other increments. This includes the potential derivative, whose multiplier is one.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.PDE.NeumannCylinder

namespace Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model
noncomputable section

local notation "Q[" M "]" => volume.restrict (Model.Q M)
private abbrev Field := SpaceTime → ℝ
variable {M : Model} {ū k l : Control} {μb φb σb x y z η ξ θ : SpaceTime → ℝ}

/-- The change of a scalar product `f(a) c` after increments `(y,q)`, less its linear part. -/
@[expose] public def residual (f : ℝ → ℝ) (a c y q : ℝ) : ℝ :=
  f (a + y) * (c + q) - f a * c - (f a * q + deriv f a * c * y)

/-- The homogeneous second-degree terms for the product `f(a) c` and increments `(y,q)`. -/
@[expose] public def quadratic (f : ℝ → ℝ) (a c y q : ℝ) : ℝ :=
  iteratedDeriv 2 f a * c * y ^ 2 / 2 + deriv f a * y * q

/-- The pointwise change of the affine coupling under the state increments `(x,y,z)`. -/
@[expose] public def mix (M : Model) (x y z : SpaceTime → ℝ) (w : SpaceTime) :=
  z w - M.χ * y w - x w

/-- The sum of the absolute values of all three state and both control increments. -/
@[expose] public def magnitude (x y z : SpaceTime → ℝ) (k : Control) (w : SpaceTime) : ℝ :=
  |x w| + |y w| + |z w| + (|k.1 w| + |k.2 w|)

private theorem magnitude_norm (hx : MemLp x 2 Q[M]) (hy : MemLp y 2 Q[M])
    (hz : MemLp z 2 Q[M]) (h₁ : MemLp k.1 2 Q[M]) (h₂ : MemLp k.2 2 Q[M]) :
    MemLp (magnitude x y z k) 2 Q[M] ∧ lpNorm (magnitude x y z k) 2 Q[M] ≤
      lpNorm x 2 Q[M] + lpNorm y 2 Q[M] + lpNorm z 2 Q[M] + M.size k := by
  have ha := (hx.abs.add hy.abs).add hz.abs
  have hb := h₁.abs.add h₂.abs
  refine ⟨ha.add hb, ?_⟩
  refine (lpNorm_add_le ha (g := |k.1| + |k.2|) (by norm_num)).trans ?_
  refine (add_le_add ((lpNorm_add_le (hx.abs.add hy.abs) (g := |z|) (by norm_num)).trans
    (add_le_add_left (lpNorm_add_le hx.abs (g := |y|) (by norm_num)) _))
    (lpNorm_add_le h₁.abs (g := |k.2|) (by norm_num))).trans_eq ?_
  rw [lpNorm_abs hx.aestronglyMeasurable, lpNorm_abs hy.aestronglyMeasurable,
    lpNorm_abs hz.aestronglyMeasurable, lpNorm_abs h₁.aestronglyMeasurable,
    lpNorm_abs h₂.aestronglyMeasurable]; rfl

private theorem scalar_taylor (A : M.Tube ū μb φb σb) {f : ℝ → ℝ}
    (hf : M.RegularOn A.I A.B f) {a b : ℝ} (ha : a ∈ A.I) (hb : b ∈ A.I) :
    |f b - f a - deriv f a * (b - a)| ≤ A.B * |b - a| ^ 2 ∧
    |f b - f a - deriv f a * (b - a) - iteratedDeriv 2 f a * (b - a) ^ 2 / 2| ≤
      A.B * |b - a| ^ 3 := by
  by_cases he : a = b
  · subst b; simp
  have hseg := A.convex.ordConnected.uIcc_subset ha hb
  have h : ContDiffOn ℝ 3 f (uIcc a b) := hf.1.mono (hseg.trans A.inside)
  have hca := hf.1.contDiffAt (M.interval_open.mem_nhds (A.inside ha))
  have hd (n : ℕ) (hn : n ≤ 3) : iteratedDerivWithin n f (uIcc a b) a = iteratedDeriv n f a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      (hca.of_le (by exact_mod_cast hn)) (by simp)
  obtain ⟨p, hp, h₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he
    (f := f) (h.of_le (by norm_num))
  obtain ⟨q, hq, h₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) he
    (f := f) (h.of_le (by norm_num))
  rw [taylorWithinEval_succ _ 0, taylor_within_zero_eval, hd 1 (by decide), iteratedDeriv_one] at h₁
  rw [taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0, taylor_within_zero_eval,
    hd 2 (by decide), hd 1 (by decide), iteratedDeriv_one] at h₂
  norm_num [smul_eq_mul, Nat.factorial] at h₁ h₂
  have hB := zero_le_one.trans A.one
  constructor
  · rw [show f b - f a - deriv f a * (b - a) = iteratedDeriv 2 f p * (b - a) ^ 2 / 2 by
      linarith only [h₁], abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hbound := mul_le_mul_of_nonneg_right (hf.2 p (hseg (Ioo_subset_Icc_self hp))).2.2.1
      (sq_nonneg |b - a|)
    linarith only [hbound, mul_nonneg hB (sq_nonneg |b - a|)]
  · rw [show f b - f a - deriv f a * (b - a) - iteratedDeriv 2 f a * (b - a) ^ 2 / 2 =
        iteratedDeriv 3 f q * (b - a) ^ 3 / 6 by linarith only [h₂],
      abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hp₃ : 0 ≤ |b - a| ^ 3 := by positivity
    have hbound := mul_le_mul_of_nonneg_right (hf.2 q (hseg (Ioo_subset_Icc_self hq))).2.2.2 hp₃
    linarith only [hbound, mul_nonneg hB hp₃]

private theorem product_taylor (A : M.Tube ū μb φb σb) {f : ℝ → ℝ}
    (hf : M.RegularOn A.I A.B f) {a c y q e : ℝ} (ha : a ∈ A.I) (hy : a + y ∈ A.I)
    (hc : |c| ≤ A.B) (he : |y| ≤ e) (hq : |q| ≤ A.B * e) :
    |residual f a c y q| ≤ 2 * A.B ^ 2 * |y| * e ∧
    |residual f a c y q - quadratic f a c y q| ≤ 2 * A.B ^ 2 * |y| ^ 2 * e ∧
    |residual f a 1 y 0| ≤ A.B * |y| ^ 2 := by
  obtain ⟨h1, h2⟩ := scalar_taylor A hf ha hy
  have hl := A.lip hf ha hy
  rw [add_sub_cancel_left] at h1 h2 hl
  have hb := zero_le_one.trans A.one
  let U := f (a + y) - f a - deriv f a * y
  have hU : |U| ≤ A.B * |y| ^ 2 := h1
  refine ⟨?_, ?_, ?_⟩
  · rw [show residual f a c y q = U * c + (f (a + y) - f a) * q by
      unfold residual U; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A.B ^ 2 * |y|)
    refine (add_le_add (mul_le_mul hU hc (abs_nonneg _) (by positivity))
      (mul_le_mul hl hq (abs_nonneg _) (by positivity))).trans ?_
    linarith only [h]
  · rw [show residual f a c y q - quadratic f a c y q =
        (U - iteratedDeriv 2 f a * y ^ 2 / 2) * c + U * q by unfold residual quadratic U; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A.B ^ 2 * |y| ^ 2)
    refine (add_le_add (mul_le_mul h2 hc (abs_nonneg _) (by positivity))
      (mul_le_mul hU hq (abs_nonneg _) (by positivity))).trans ?_
    linarith only [h]
  · simpa [residual] using h1

private theorem quadratic_change (A : M.Tube ū μb φb σb) {f : ℝ → ℝ}
    (hf : M.RegularOn A.I A.B f) {a c y q ξ p e d N D : ℝ}
    (ha : a ∈ A.I) (hc : |c| ≤ A.B) (hy : |y| ≤ N) (hx : |ξ| ≤ N)
    (he : 0 ≤ e) (hq : |q| ≤ A.B * e) (hp : |q - p| ≤ A.B * d)
    (hd : |y - ξ| ≤ d) (hD : |y - ξ| ≤ D) :
    |quadratic f a c y q - quadratic f a c ξ p| ≤
      2 * A.B ^ 2 * (N * d + D * e) := by
  have hb := zero_le_one.trans A.one
  have hN := (abs_nonneg _).trans hy
  have hd₀ := (abs_nonneg _).trans hd
  have hD₀ := (abs_nonneg _).trans hD
  have h2 : |y ^ 2 - ξ ^ 2| ≤ d * (N + N) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    exact mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hy hx)) (abs_nonneg _) hd₀
  have h3 : |y * q - ξ * p| ≤ D * (A.B * e) + N * (A.B * d) := by
    rw [show y * q - ξ * p = (y - ξ) * q + ξ * (q - p) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hD hq (abs_nonneg _) hD₀) (mul_le_mul hx hp (abs_nonneg _) hN)
  rw [show quadratic f a c y q - quadratic f a c ξ p =
      iteratedDeriv 2 f a * c * (y ^ 2 - ξ ^ 2) / 2 + deriv f a * (y * q - ξ * p) by
        unfold quadratic; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul, abs_mul]
  have h4 := mul_le_mul (mul_le_mul (hf.2 a ha).2.2.1 hc (abs_nonneg _) hb) h2
    (abs_nonneg _) (by positivity)
  have h5 := mul_le_mul (hf.2 a ha).2.1 h3 (abs_nonneg _) hb
  linarith only [h4, h5, show 0 ≤ A.B ^ 2 * D * e by positivity]

private theorem mix_bound (A : M.Tube ū μb φb σb) (x y z : Field) (k : Control) (w : SpaceTime) :
    |M.mix x y z w| ≤ A.B * magnitude x y z k w := by
  unfold mix magnitude
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_right A.chi (abs_nonneg (y w)),
    le_mul_of_one_le_left (abs_nonneg (x w)) A.one,
    le_mul_of_one_le_left (abs_nonneg (z w)) A.one,
    mul_nonneg (zero_le_one.trans A.one) (add_nonneg (abs_nonneg (k.1 w)) (abs_nonneg (k.2 w)))]

/-- The zero-initial increment system with the first variations and the three exact Taylor
residuals as sources. The increments arise by subtracting the state for `ū` from that for `u`. -/
public theorem driven_expansion {u : Control} {μ φ σ : SpaceTime → ℝ}
    (hb : M.IsStateSolution ū μb φb σb) (hu : M.IsStateSolution u μ φ σ) :
    let x := μ - μb
    let y := φ - φb
    let z := σ - σb
    let k := u - ū
    M.Driven k x y z
      (fun w => M.prodLin μb φb σb x y z w + residual M.P (φb w)
        (M.coupling (μb w) (φb w) (σb w)) (y w) (M.mix x y z w))
      (fun w => M.drugLin ū φb y k w + residual M.h (φb w) (ū.1 w) (y w) (k.1 w))
      (fun w => iteratedDeriv 2 M.F (φb w) * y w + residual (deriv M.F) (φb w) 1 (y w) 0) := by
  intro x y z k
  have hp : (fun w => M.prodLin μb φb σb x y z w + residual M.P (φb w)
        (M.coupling (μb w) (φb w) (σb w)) (y w) (M.mix x y z w)) =
      (fun w => M.P (φ w) * M.coupling (μ w) (φ w) (σ w) -
        M.P (φb w) * M.coupling (μb w) (φb w) (σb w)) := by
    funext w
    simp only [prodLin, residual, mix, x, y, z, coupling, Pi.sub_apply, add_sub_cancel]
    ring
  have hh : (fun w => M.drugLin ū φb y k w + residual M.h (φb w) (ū.1 w) (y w) (k.1 w)) =
      (fun w => M.h (φ w) * u.1 w - M.h (φb w) * ū.1 w) := by
    funext w
    simp only [drugLin, residual, y, k, Pi.sub_apply, Prod.fst_sub, add_sub_cancel]
    ring
  have hw : (fun w => iteratedDeriv 2 M.F (φb w) * y w +
        residual (deriv M.F) (φb w) 1 (y w) 0) =
      (fun w => deriv M.F (φ w) - deriv M.F (φb w)) := by
    funext w
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    simp only [residual, y, Pi.sub_apply, add_sub_cancel]
    ring
  rw [hp, hh, hw]
  exact state_driven hb hu

/-- The principal system for increments about the reference state, with the three reaction
sources given by their linear terms plus their exact product residuals. -/
@[expose] public def Increment (M : Model) (ū : Control) (μb φb σb : SpaceTime → ℝ)
    (k : Control) (x y z : SpaceTime → ℝ) : Prop :=
  M.Driven k x y z
    (fun w => M.prodLin μb φb σb x y z w + residual M.P (φb w)
      (M.coupling (μb w) (φb w) (σb w)) (y w) (M.mix x y z w))
    (fun w => M.drugLin ū φb y k w + residual M.h (φb w) (ū.1 w) (y w) (k.1 w))
    (fun w => iteratedDeriv 2 M.F (φb w) * y w + residual (deriv M.F) (φb w) 1 (y w) 0)

private theorem phase_load {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) {f : Field}
    (hx : MemLp x 4 Q[M]) (hy : MemLp y 4 Q[M]) (hz : MemLp z 4 Q[M])
    (hf : MemLp f 2 Q[M]) [IsFiniteMeasure Q[M]]
    (h : ∀ᵐ w ∂Q[M], |f w| ≤ L * (|x w| + |y w| + |z w|) + b) :
    MemLp f 4 Q[M] ∧ lpNorm f 4 Q[M] ≤ L * (lpNorm x 4 Q[M] + lpNorm y 4 Q[M] +
      lpNorm z 4 Q[M]) + b * lpNorm (fun _ : SpaceTime => (1 : ℝ)) 4 Q[M] := by
  let v := |x| + |y| + |z|
  let j := fun _ : SpaceTime => (1 : ℝ)
  have hv : MemLp v 4 Q[M] := (hx.abs.add hy.abs).add hz.abs
  have hj : MemLp j 4 Q[M] := memLp_const 1
  have hm : MemLp (L • v + b • j) 4 Q[M] := (hv.const_mul L).add (hj.const_mul b)
  have he : ∀ᵐ w ∂Q[M], ‖f w‖ ≤ ‖(L • v + b • j) w‖ := by
    filter_upwards [h] with w hw
    simp only [v, j, Pi.add_apply, Pi.smul_apply, Pi.abs_apply, smul_eq_mul, mul_one,
      Real.norm_eq_abs]
    exact hw.trans (le_abs_self _)
  refine ⟨hm.mono hf.aestronglyMeasurable he, ?_⟩
  have hle : lpNorm f 4 Q[M] ≤ lpNorm (L • v + b • j) 4 Q[M] :=
    ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_ae hf.aestronglyMeasurable he)
  refine hle.trans ((lpNorm_add_le (show MemLp (L • v) 4 Q[M] from hv.const_mul L)
    (by norm_num)).trans ?_)
  rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm,
    Real.norm_of_nonneg hL, Real.norm_of_nonneg hb]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hL) _
  refine (lpNorm_add_le (hx.abs.add hy.abs) (g := |z|) (by norm_num)).trans ?_
  refine (add_le_add_left (lpNorm_add_le hx.abs (g := |y|) (by norm_num)) _).trans_eq ?_
  rw [lpNorm_abs hx.aestronglyMeasurable, lpNorm_abs hy.aestronglyMeasurable,
    lpNorm_abs hz.aestronglyMeasurable]

private theorem driven_error (hM : M.Assumptions) (A : M.Tube ū μb φb σb) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : Control) (x y z U V W e : Field) (b : ℝ),
      M.Driven k x y z (M.prodLin μb φb σb x y z + U) (M.drugLin ū φb y k + V)
        (fun w => iteratedDeriv 2 M.F (φb w) * y w + W w) →
      MemLp k.1 2 Q[M] → MemLp k.2 2 Q[M] → MemLp e 2 Q[M] → 0 ≤ b →
      (∀ᵐ w ∂Q[M], |U w| + |V w| + |W w| ≤ e w ∧ |W w| ≤ b) →
      M.Response M.T x y z (C * (M.size k + lpNorm e 2 Q[M] + b)) := by
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  obtain ⟨R, hR, hχ, hlin⟩ := A.linear_bounds hM
  have hr := zero_le_one.trans hR
  obtain ⟨C, hC, hsolve⟩ := principal_stability hM (by positivity : 0 ≤ 5 * R)
  obtain ⟨S, hS, hSob⟩ := spatial_estimate hM.domain
  obtain ⟨B, hB, hsup⟩ := phase_sup_bound hM.domain.isBounded hM.β_pos hS hSob
    (truncation_energy hM.domain hM.β_pos M.T)
  let D := lpNorm (fun _ : SpaceTime => (1 : ℝ)) 4 Q[M]
  have hD : 0 ≤ D := lpNorm_nonneg
  let K := C * (R + 2)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨1 + K + B * (R * K + D), (le_add_of_nonneg_right hK).trans
    (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro k x y z U V W e b hsys hk₁ hk₂ he hb herr
  let E := R • (|k.1| + |k.2|) + (2 : ℝ) • e
  let N := M.size k + lpNorm e 2 Q[M] + b
  have hn : 0 ≤ M.size k := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hn' : 0 ≤ lpNorm e 2 Q[M] := lpNorm_nonneg
  have hN : 0 ≤ N := by unfold N; positivity
  have hk' : MemLp (R • (|k.1| + |k.2|)) 2 Q[M] := (hk₁.abs.add hk₂.abs).const_mul _
  have hE : MemLp E 2 Q[M] := hk'.add (he.const_mul _)
  have hEn : lpNorm E 2 Q[M] ≤ (R + 2) * N := by
    refine (lpNorm_add_le hk' (g := (2 : ℝ) • e) (by norm_num)).trans ?_
    rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg zero_le_two]
    have hle : lpNorm (|k.1| + |k.2|) 2 Q[M] ≤ M.size k := by
      refine (lpNorm_add_le hk₁.abs (by norm_num)).trans_eq ?_
      rw [lpNorm_abs hk₁.aestronglyMeasurable, lpNorm_abs hk₂.aestronglyMeasurable]; rfl
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle.trans (by unfold N; linarith)) hr)
      (mul_le_mul_of_nonneg_left (by unfold N; linarith) zero_le_two)
  let P := M.prodLin μb φb σb x y z + U
  let H := M.drugLin ū φb y k + V
  let G := fun w => x w + M.χ * z w - (iteratedDeriv 2 M.F (φb w) * y w + W w)
  have heq : ∀ᵐ w ∂Q[M],
      |G w| ≤ R * (|x w| + |y w| + |z w|) + b ∧
      |(P - H) w| + |G w| + |(k.2 - P) w| ≤
        5 * R * (|x w| + |y w| + |z w|) + |E w| := by
    filter_upwards [hlin, herr] with w hw h
    obtain ⟨h1, h2, h3⟩ := hw x y z k
    have hp := (abs_add_le _ _).trans (add_le_add_left h1 |U w|)
    have hh := (abs_add_le _ _).trans (add_le_add_left h2 |V w|)
    have hG : |G w| ≤ R * (|x w| + |y w| + |z w|) + |W w| := by
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
      rw [abs_mul]
      linarith only [h3, mul_le_mul_of_nonneg_right hχ (abs_nonneg (z w)),
        le_mul_of_one_le_left (abs_nonneg (x w)) hR]
    have h1' := (abs_sub (P w) (H w)).trans (add_le_add hp hh)
    have h2' := (abs_sub (k.2 w) (P w)).trans (add_le_add le_rfl hp)
    refine ⟨hG.trans (add_le_add_right h.2 _), ?_⟩
    have hE' := le_abs_self (E w)
    simp only [E, Pi.add_apply, Pi.smul_apply, Pi.abs_apply, smul_eq_mul, Pi.sub_apply] at hE' ⊢
    linarith only [h1', h2', hG, hE', h.1, abs_nonneg (V w), abs_nonneg (W w),
      le_mul_of_one_le_left (abs_nonneg (k.2 w)) hR, mul_nonneg hr (abs_nonneg (x w)),
      mul_nonneg hr (abs_nonneg (z w)), mul_nonneg hr (abs_nonneg (y w))]
  obtain ⟨hx, hy, hz, hf, hg, hh, v, L, hY, hphase⟩ := hsys.fields
  obtain ⟨hx', hy', hz', hle⟩ := hsolve M.T hM.T_pos le_rfl _ _ _ _ _ _ E hsys hf hg hh hE
    (heq.mono fun _ h => h.2)
  have hu := hle.trans (mul_le_mul_of_nonneg_left hEn (zero_le_one.trans hC))
  rw [← mul_assoc] at hu
  obtain ⟨hG, hGn⟩ := phase_load (M := M) hr hb hx' hy' hz' hg (heq.mono fun _ h => h.1)
  have hl₂ := (le_add_of_nonneg_right (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)
    lpNorm_nonneg)).trans hu
  have hl₄ := (le_add_of_nonneg_left (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)
    lpNorm_nonneg)).trans hu
  refine ⟨hx, hy, hz, hl₂.trans (mul_le_mul_of_nonneg_right ?_ hN), ?_⟩
  · change K ≤ _
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  filter_upwards [hsup M.T hM.T_pos le_rfl _ _ _ _ _ hY.1 hY.2.choose_spec hG hphase] with w hw
  have hbN : b ≤ N := le_add_of_nonneg_left (add_nonneg hn hn')
  have hle' := hGn.trans (add_le_add (mul_le_mul_of_nonneg_left hl₄ hr)
    (mul_le_mul_of_nonneg_right hbN hD))
  refine hw.trans ((mul_le_mul_of_nonneg_left hle' hB.le).trans ?_)
  change B * (R * (K * N) + N * D) ≤ (1 + K + B * (R * K + D)) * N
  linarith only [mul_nonneg (by positivity : 0 ≤ 1 + K) hN]

private theorem subtract_linear (h : M.Increment ū μb φb σb k x y z)
    (hl : M.IsLinearizedSolution ū μb φb σb l η ξ θ) :
    let X := x - η
    let Y := y - ξ
    let Z := z - θ
    M.Driven (k - l) X Y Z
      (M.prodLin μb φb σb X Y Z + fun w => residual M.P (φb w)
        (M.coupling (μb w) (φb w) (σb w)) (y w) (M.mix x y z w))
      (M.drugLin ū φb Y (k - l) + fun w => residual M.h (φb w) (ū.1 w) (y w) (k.1 w))
      (fun w => iteratedDeriv 2 M.F (φb w) * Y w + residual (deriv M.F) (φb w) 1 (y w) 0) := by
  intro X Y Z
  have hh := Principal.sub (show M.Principal 0 _ _ _ x y z from h)
    (show M.Principal 0 _ _ _ η ξ θ from linearized_iff.mp hl)
  unfold Driven
  convert hh using 1 <;> funext w <;>
    simp only [X, Y, Z, prodLin, drugLin, Pi.add_apply, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
    <;> ring

private theorem residual_control (A : M.Tube ū μb φb σb) {w : SpaceTime}
    (hw : w ∈ closure M.Q) (hb : |ū.1 w| ≤ A.B ∧ |M.coupling (μb w) (φb w) (σb w)| ≤ A.B)
    (hy : φb w + y w ∈ A.I) :
    let P := residual M.P (φb w) (M.coupling (μb w) (φb w) (σb w)) (y w) (M.mix x y z w)
    let H := residual M.h (φb w) (ū.1 w) (y w) (k.1 w)
    let W := residual (deriv M.F) (φb w) 1 (y w) 0
    |P| + |H| + |W| ≤ 6 * A.B ^ 2 * |y w| * magnitude x y z k w ∧ |W| ≤ A.B * |y w| ^ 2 := by
  have hφ := A.near w hw (φb w) (by simpa using A.pos.le)
  have hm : |y w| ≤ magnitude x y z k w := by
    unfold magnitude
    linarith [abs_nonneg (x w), abs_nonneg (z w), abs_nonneg (k.1 w), abs_nonneg (k.2 w)]
  have hm' : magnitude x y z k w ≤ A.B * magnitude x y z k w :=
    le_mul_of_one_le_left ((abs_nonneg _).trans hm) A.one
  have hk : |k.1 w| ≤ A.B * magnitude x y z k w := by
    apply le_trans _ hm'
    unfold magnitude
    linarith [abs_nonneg (x w), abs_nonneg (y w), abs_nonneg (z w), abs_nonneg (k.2 w)]
  have h1 := product_taylor A A.prolif hφ hy hb.2 hm (mix_bound A x y z k w)
  have h2 := product_taylor A A.drug hφ hy hb.1 hm hk
  have h3 := product_taylor A A.potential hφ hy (by simpa using A.one : |(1 : ℝ)| ≤ A.B)
    hm (show |(0 : ℝ)| ≤ A.B * magnitude x y z k w from
      (abs_zero.le.trans (((abs_nonneg _).trans hm).trans hm')))
  exact ⟨by linarith only [h1.1, h2.1, h3.1], h3.2.2⟩

/-- Under the standing model assumptions, fix a reference tube and `B ≥ 1`. For square integrable
directions `k,l`, suppose the nonlinear increment at `k` has response at most `B * size k` and
the resulting phase lies in the tube on the closed cylinder. Its difference from any linearized
solution at `l` has response at most `C * (size k ^ 2 + size (k - l))` for a common `C ≥ 1`. -/
public theorem linearization_error (hM : M.Assumptions) (A : M.Tube ū μb φb σb)
    {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (k l : Control) (x y z η ξ θ : SpaceTime → ℝ),
      MemLp k.1 2 Q[M] → MemLp k.2 2 Q[M] → MemLp l.1 2 Q[M] → MemLp l.2 2 Q[M] →
      M.Increment ū μb φb σb k x y z → (∀ w ∈ closure M.Q, φb w + y w ∈ A.I) →
      M.Response M.T x y z (B * M.size k) → M.IsLinearizedSolution ū μb φb σb l η ξ θ →
      M.Response M.T (x - η) (y - ξ) (z - θ) (C * (M.size k ^ 2 + M.size (k - l))) := by
  obtain ⟨C, hC, hsolve⟩ := driven_error hM A
  let R := 6 * A.B ^ 2 * B
  have ha := A.one
  have hR : 0 ≤ R := by unfold R; positivity
  let K := R * (B + 1) + A.B * B ^ 2
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨C * (K + 1), one_le_mul_of_one_le_of_one_le hC (by linarith), ?_⟩
  intro k l x y z η ξ θ hk₁ hk₂ hl₁ hl₂ hinc hphase hres hlin
  let N := M.size k
  let m := M.size (k - l)
  have hn : 0 ≤ N := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hm : 0 ≤ m := add_nonneg lpNorm_nonneg lpNorm_nonneg
  obtain ⟨hx, hy, hz, hnorm, hsup⟩ := hres
  have hmag := magnitude_norm (M := M) hx hy hz hk₁ hk₂
  let e := (R * N) • magnitude x y z k
  have he : MemLp e 2 Q[M] := hmag.1.const_mul _
  have hen : lpNorm e 2 Q[M] ≤ R * (B + 1) * N ^ 2 := by
    unfold e
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (mul_nonneg hR hn)]
    exact (mul_le_mul_of_nonneg_left (hmag.2.trans (add_le_add_left hnorm _))
      (mul_nonneg hR hn)).trans_eq (by unfold N; ring)
  let b := A.B * (B * N) ^ 2
  have hb : 0 ≤ b := by unfold b; positivity
  have h := hsolve (k - l) _ _ _ _ _ _ e b (subtract_linear hinc hlin) (hk₁.sub hl₁)
    (hk₂.sub hl₂) he hb (by
      filter_upwards [hsup, A.base, ae_restrict_mem (cylinder_open hM).measurableSet]
        with w hw hβ hq
      have htr := residual_control (x := x) (z := z) (k := k) A (subset_closure hq) hβ
        (hphase w (subset_closure hq))
      have hE : 0 ≤ magnitude x y z k w := by unfold magnitude; positivity
      refine ⟨htr.1.trans ?_, htr.2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hw 2) (zero_le_one.trans ha))⟩
      change _ ≤ R * N * magnitude x y z k w
      refine mul_le_mul_of_nonneg_right ?_ hE
      unfold R N
      rw [mul_assoc (6 * _)]
      exact mul_le_mul_of_nonneg_left hw (by positivity))
  have hle : C * (m + lpNorm e 2 Q[M] + b) ≤ C * (K + 1) * (N ^ 2 + m) := by
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
    have h1 : lpNorm e 2 Q[M] + b ≤ K * N ^ 2 := by unfold K b; linarith only [hen]
    linarith only [h1, mul_nonneg hK hm, sq_nonneg N]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hle, h.2.2.2.2.mono fun _ h' => h'.trans hle⟩

/-- The pointwise sum of the absolute errors made by replacing the three exact product
residuals with the quadratic terms at `(η,ξ,θ,l)`, including the squared-phase tracking error. -/
@[expose] public def deviation (M : Model) (ū : Control) (μb φb σb : SpaceTime → ℝ)
    (k l : Control) (x y z η ξ θ : SpaceTime → ℝ) (w : SpaceTime) : ℝ :=
  let a := φb w
  let c := M.coupling (μb w) a (σb w)
  |residual M.P a c (y w) (M.mix x y z w) - quadratic M.P a c (ξ w) (M.mix η ξ θ w)| +
    |residual M.h a (ū.1 w) (y w) (k.1 w) - quadratic M.h a (ū.1 w) (ξ w) (l.1 w)| +
    |residual (deriv M.F) a 1 (y w) 0 - quadratic (deriv M.F) a 1 (ξ w) 0| +
    |y w ^ 2 - ξ w ^ 2|

private theorem deviation_at (A : M.Tube ū μb φb σb) {w : SpaceTime}
    (hw : w ∈ closure M.Q) (hb : |ū.1 w| ≤ A.B ∧ |M.coupling (μb w) (φb w) (σb w)| ≤ A.B)
    (ha : φb w + y w ∈ A.I) {N D : ℝ} (hy : |y w| ≤ N) (hξ : |ξ w| ≤ N)
    (hd : |y w - ξ w| ≤ D) :
    let e := magnitude x y z k w
    let d := magnitude (x - η) (y - ξ) (z - θ) (k - l) w
    M.deviation ū μb φb σb k l x y z η ξ θ w ≤
      8 * A.B ^ 2 * (N ^ 2 * e + (N * d + D * e)) := by
  intro e d
  have hφ := A.near w hw (φb w) (by simpa using A.pos.le)
  have hB := A.one
  have hN := (abs_nonneg _).trans hy
  have hD := (abs_nonneg _).trans hd
  have hye : |y w| ≤ e := by
    unfold e magnitude
    linarith [abs_nonneg (x w), abs_nonneg (z w), abs_nonneg (k.1 w), abs_nonneg (k.2 w)]
  have hyd : |y w - ξ w| ≤ d := by
    unfold d magnitude
    simp only [Pi.sub_apply]
    linarith [abs_nonneg (x w - η w), abs_nonneg (z w - θ w),
      abs_nonneg ((k - l).1 w), abs_nonneg ((k - l).2 w)]
  have he := (abs_nonneg _).trans hye
  have hd' := (abs_nonneg _).trans hyd
  have estimate {f : ℝ → ℝ} (hf : M.RegularOn A.I A.B f) {c q p : ℝ}
      (hc : |c| ≤ A.B) (hq : |q| ≤ A.B * e) (hp : |q - p| ≤ A.B * d) :
      |residual f (φb w) c (y w) q - quadratic f (φb w) c (ξ w) p| ≤
        2 * A.B ^ 2 * (N ^ 2 * e + (N * d + D * e)) := by
    have h1 := (product_taylor A hf hφ ha hc hye hq).2.1
    have h2 := quadratic_change A hf hφ hc hy hξ he hq hp hyd hd
    refine (abs_sub_le _ (quadratic f (φb w) c (y w) q) _).trans ?_
    refine (add_le_add h1 h2).trans ?_
    rw [mul_add (2 * A.B ^ 2) (N ^ 2 * e), ← mul_assoc (2 * A.B ^ 2) (N ^ 2)]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hy 2) (by positivity)) he) _
  have h1 := estimate A.prolif hb.2 (mix_bound A x y z k w) (p := M.mix η ξ θ w) (by
    rw [show M.mix x y z w - M.mix η ξ θ w = M.mix (x - η) (y - ξ) (z - θ) w by
      simp only [mix, Pi.sub_apply]; ring]
    exact mix_bound A _ _ _ (k - l) _)
  have h2 := estimate A.drug hb.1 (q := k.1 w) (p := l.1 w) (by
    apply le_trans _ (le_mul_of_one_le_left he hB)
    unfold e magnitude
    linarith [abs_nonneg (x w), abs_nonneg (y w), abs_nonneg (z w), abs_nonneg (k.2 w)]) (by
    apply le_trans _ (le_mul_of_one_le_left hd' hB)
    change |(k - l).1 w| ≤ _
    unfold d magnitude
    linarith [abs_nonneg ((x - η) w), abs_nonneg ((y - ξ) w), abs_nonneg ((z - θ) w),
      abs_nonneg ((k - l).2 w)])
  have h3 := estimate A.potential (q := 0) (p := 0) (c := 1) (by simpa using hB)
    (by rw [abs_zero]; positivity) (by rw [sub_zero, abs_zero]; positivity)
  have h4 : |y w ^ 2 - ξ w ^ 2| ≤ 2 * A.B ^ 2 * (N ^ 2 * e + (N * d + D * e)) := by
    rw [sq_sub_sq, abs_mul]
    refine (mul_le_mul ((abs_add_le _ _).trans (add_le_add hy hξ)) hyd
      (abs_nonneg _) (by positivity)).trans ?_
    have h := le_mul_of_one_le_left (mul_nonneg hN hd') (one_le_pow₀ hB (n := 2))
    linarith only [h, show 0 ≤ A.B ^ 2 * N ^ 2 * e by positivity,
      show 0 ≤ A.B ^ 2 * D * e by positivity]
  unfold deviation
  exact (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq (by ring)

/-- Under the standing model assumptions, fix a reference tube and `B ≥ 1`. For square integrable
directions `k,l`, suppose the nonlinear increment at `k` keeps the phase in the tube on the
closed cylinder. If this increment and a linearized solution at `l` both have response at most
`B * size k`, their Taylor and squared-phase errors sum to at most an `L²` majorant almost
everywhere. For a common `C ≥ 1` its norm is at most `C * size k * (size k ^ 2 + size (k - l))`. -/
public theorem deviation_majorant (hM : M.Assumptions) (A : M.Tube ū μb φb σb)
    {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (k l : Control) (x y z η ξ θ : SpaceTime → ℝ),
      MemLp k.1 2 Q[M] → MemLp k.2 2 Q[M] → MemLp l.1 2 Q[M] → MemLp l.2 2 Q[M] →
      M.Increment ū μb φb σb k x y z → (∀ w ∈ closure M.Q, φb w + y w ∈ A.I) →
      M.Response M.T x y z (B * M.size k) → M.IsLinearizedSolution ū μb φb σb l η ξ θ →
      M.Response M.T η ξ θ (B * M.size k) → ∃ e : SpaceTime → ℝ, MemLp e 2 Q[M] ∧
        (∀ᵐ w ∂Q[M], M.deviation ū μb φb σb k l x y z η ξ θ w ≤ e w) ∧
        lpNorm e 2 Q[M] ≤ C * M.size k * (M.size k ^ 2 + M.size (k - l)) := by
  obtain ⟨C, hC, herr⟩ := linearization_error hM A hB
  let L := 8 * A.B ^ 2
  let R := L * ((B ^ 2 + C) * (B + 1) + B * (C + 1))
  have hl : 0 ≤ L := by unfold L; positivity
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨1 + R, le_add_of_nonneg_right hr, ?_⟩
  intro k l x y z η ξ θ hk₁ hk₂ hl₁ hl₂ hinc hphase hy hlin hξ
  let N := M.size k
  let m := M.size (k - l)
  let t := N ^ 2 + m
  have hn : 0 ≤ N := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hm : 0 ≤ m := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have ht : 0 ≤ t := add_nonneg (sq_nonneg _) hm
  have hd := herr k l x y z η ξ θ hk₁ hk₂ hl₁ hl₂ hinc hphase hy hlin
  let e := magnitude x y z k
  let d := magnitude (x - η) (y - ξ) (z - θ) (k - l)
  obtain ⟨he, he'⟩ := magnitude_norm (M := M) hy.1 hy.2.1 hy.2.2.1 hk₁ hk₂
  obtain ⟨hD, hD'⟩ := magnitude_norm (M := M) hd.1 hd.2.1 hd.2.2.1
    (k := k - l) (hk₁.sub hl₁) (hk₂.sub hl₂)
  have hE : lpNorm e 2 Q[M] ≤ (B + 1) * N := by
    rw [add_mul, one_mul]
    exact he'.trans (add_le_add_left hy.2.2.2.1 _)
  have hΔ : lpNorm d 2 Q[M] ≤ (C + 1) * t := by
    rw [add_mul, one_mul]
    exact hD'.trans (add_le_add hd.2.2.2.1 (le_add_of_nonneg_left (sq_nonneg _)))
  let a := (B ^ 2 + C) * t
  let b := B * N
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hae : MemLp (a • e) 2 Q[M] := he.const_mul a
  have hbd : MemLp (b • d) 2 Q[M] := hD.const_mul b
  refine ⟨L • (a • e + b • d), (hae.add hbd).const_mul _, ?_, ?_⟩
  · filter_upwards [hy.2.2.2.2, hξ.2.2.2.2, hd.2.2.2.2, A.base,
      ae_restrict_mem (cylinder_open hM).measurableSet] with w hw hw' hw'' hbase hq
    have hdev := deviation_at (x := x) (z := z) (k := k) (l := l) (η := η) (θ := θ) A
      (subset_closure hq) hbase (hphase w (subset_closure hq)) hw hw'
      (show |y w - ξ w| ≤ C * t from hw'')
    refine hdev.trans (mul_le_mul_of_nonneg_left ?_ hl)
    change b ^ 2 * e w + (b * d w + C * t * e w) ≤ a * e w + b * d w
    have he₀ : 0 ≤ e w := by unfold e magnitude; positivity
    unfold a b t
    linarith only [show 0 ≤ B ^ 2 * m * e w by positivity]
  · rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hl]
    have hab := lpNorm_add_le hae (g := b • d) (by norm_num)
    rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hab
    have hu := mul_le_mul_of_nonneg_left (hab.trans (add_le_add
      (mul_le_mul_of_nonneg_left hE ha) (mul_le_mul_of_nonneg_left hΔ hb))) hl
    refine hu.trans ?_
    change L * (a * ((B + 1) * N) + b * ((C + 1) * t)) ≤ (1 + R) * N * t
    unfold a b R
    linarith only [mul_nonneg hn ht]

end
end Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model
