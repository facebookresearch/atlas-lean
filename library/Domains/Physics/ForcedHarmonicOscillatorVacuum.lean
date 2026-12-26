/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Vacuum persistence for a linearly forced harmonic oscillator

The evolving ground state is an exponential times a Gaussian. We differentiate this packet
in `L²` and pair it with the weak propagator to identify the two evolutions. Splitting the
resulting integral at equal times yields the symmetric kernel; its real part gives the
survival probability.

## References

* [R. P. Feynman, *Mathematical Formulation of the Quantum Theory of Electromagnetic Interaction*
  (§3, equations (13)–(15) and footnote 8)][feynman1950electromagnetic].
* [R. P. Feynman, *Space-Time Approach to Non-Relativistic Quantum
  Mechanics*][feynman1948spacetime].
* [M. Srednicki, *Quantum Field Theory* (chapter 7, equations (7.1)–(7.3), (7.9)–(7.11),
  and (7.14))][srednicki2007qft].
-/

open MeasureTheory Complex

namespace WantedExt.Physics

private noncomputable abbrev position : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

private lemma position_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) : position f x = x * f x := by
  exact SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) f x

-- An integrating factor turns the annihilation equation into a constant function.
private lemma ground_gaussian {ω : ℝ} (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, deriv f x = -(ω : ℂ) * x * f x) (x : ℝ) :
    f x = f 0 * exp (-(ω : ℂ) * x ^ 2 / 2) := by
  let p (x : ℝ) : ℂ := ω * (x : ℂ) ^ 2 / 2
  have hp (y : ℝ) : HasDerivAt p ((ω : ℂ) * y) y := by
    convert (((Complex.ofRealCLM.hasDerivAt.pow 2).const_mul (ω : ℂ)).div_const 2) using 1 <;>
      simp [p]; ring
  have h (y : ℝ) : HasDerivAt (fun u ↦ f u * exp (p u)) 0 y := by
    convert (f.hasDerivAt y).mul (hp y).cexp using 1
    rw [hf]
    ring
  have he := is_const_of_deriv_eq_zero (fun y ↦ (h y).differentiableAt) (fun y ↦ (h y).deriv) x 0
  have hcancel := congrArg (· * exp (-p x)) he
  simpa [p, mul_assoc, ← Complex.exp_add, neg_mul, neg_div] using hcancel

-- Translating the vacuum absorbs the real part of a linear exponential. The remaining
-- imaginary exponential is a multiplier of temperate growth.
private lemma packet_exists {ω : ℝ} (hω : 0 < ω) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = f 0 * exp (-(ω : ℂ) * x ^ 2 / 2)) (z : ℂ) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x : ℝ, g x = exp (z * x) * f x := by
  let d := z.re / ω
  let m (x : ℝ) := exp (((z.im * x : ℝ) : ℂ) * I)
  have hm : m.HasTemperateGrowth := Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  refine ⟨exp ((ω : ℂ) * d ^ 2 / 2) • SchwartzMap.smulLeftCLM ℂ m
    (SchwartzMap.compSubConstCLM ℂ d f), fun x ↦ ?_⟩
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hm,
    SchwartzMap.compSubConstCLM_apply, smul_eq_mul, m]
  rw [hf (x - d), hf x]
  push_cast
  have hd : (ω : ℂ) * d = z.re := by
    exact_mod_cast (show ω * (z.re / ω) = z.re by field_simp)
  have hz := Complex.re_add_im z
  calc
    _ = f 0 * exp ((ω : ℂ) * d ^ 2 / 2 + z.im * x * I + -ω * (x - d) ^ 2 / 2) := by
      simp only [Complex.exp_add]; ring
    _ = f 0 * exp (z * x + -(ω : ℂ) * x ^ 2 / 2) := by
      congr 2
      linear_combination (x : ℂ) * hd + (x : ℂ) * hz
    _ = _ := by rw [Complex.exp_add]; ring

-- A quadratic Taylor remainder uniform on the whole real-space coordinate.
private lemma exp_remainder_bound (u : ℂ) :
    ‖exp u - 1 - u‖ ≤ 3 * ‖u‖ ^ 2 * Real.exp ‖u‖ := by
  have he : 1 ≤ Real.exp ‖u‖ := Real.one_le_exp (norm_nonneg _)
  by_cases hu : ‖u‖ ≤ 1
  · refine (Complex.norm_exp_sub_one_sub_id_le hu).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg ‖u‖)]
  · have hu' : 1 ≤ ‖u‖ := le_of_not_ge hu
    calc
      _ ≤ ‖exp u‖ + ‖(1 : ℂ)‖ + ‖u‖ := (norm_sub_le ..).trans (by gcongr; apply norm_sub_le)
      _ ≤ Real.exp ‖u‖ + Real.exp ‖u‖ + Real.exp ‖u‖ := by
        simp only [norm_one]; gcongr
        · exact Complex.norm_exp_le_exp_norm _
        · linarith [Real.add_one_le_exp ‖u‖]
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hu') (Real.exp_pos ‖u‖).le]

private lemma packet_taylor (g : ℂ → SchwartzMap ℝ ℂ)
    (hg : ∀ z h : ℂ, ∀ x : ℝ, g (z + h) x = exp (h * x) * g z x)
    (z h : ℂ) (hh : ‖h‖ ≤ 1) (x : ℝ) :
    ‖(g (z + h) - g z - h • position (g z)) x‖ ≤ 3 * ‖h‖ ^ 2 *
      ‖position (position (g (z + 1) + g (z + -1))) x‖ := by
  have hb : Real.exp (‖h‖ * |x|) ≤ Real.exp x + Real.exp (-x) := by
    calc
      _ ≤ Real.exp |x| := Real.exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg _) hh)
      _ ≤ _ := by
        rcases le_total 0 x with hx | hx <;>
          simp [abs_of_nonneg, abs_of_nonpos, hx, Real.exp_nonneg]
  have he : exp ((-1 : ℂ) * x) = (Real.exp (-x) : ℂ) := by simp [Complex.ofReal_exp]
  simp only [position_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, hg, he, one_mul,
    ← Complex.ofReal_exp]
  rw [show exp (h * x) * g z x - g z x - h * (x * g z x) =
    (exp (h * x) - 1 - h * x) * g z x by ring, ← add_mul, ← Complex.ofReal_add]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ Real.exp x + Real.exp (-x))]
  calc
    _ ≤ (3 * (‖h‖ * |x|) ^ 2 * Real.exp (‖h‖ * |x|)) * ‖g z x‖ := by
      gcongr; simpa [norm_mul, Real.norm_eq_abs] using exp_remainder_bound (h * x)
    _ ≤ (3 * (‖h‖ * |x|) ^ 2 * (Real.exp x + Real.exp (-x))) * ‖g z x‖ := by gcongr
    _ = _ := by ring

open Filter Topology

-- The neighboring real shifts dominate the Taylor remainder in L², not just pointwise.
private lemma packet_derivative (g : ℂ → SchwartzMap ℝ ℂ)
    (hg : ∀ z h : ℂ, ∀ x : ℝ, g (z + h) x = exp (h * x) * g z x) (z : ℂ) :
    HasDerivAt (fun w ↦ (g w).toLp 2 volume) ((position (g z)).toLp 2 volume) z := by
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  let B := position (position (g (z + 1) + g (z + -1)))
  have hb (h : ℂ) (hh : ‖h‖ ≤ 1) :
      ‖L (g (z + h) - g z - h • position (g z))‖ ≤ 3 * ‖h‖ ^ 2 * ‖L B‖ := by
    let r := g (z + h) - g z - h • position (g z)
    let c : ℂ := ((3 * ‖h‖ ^ 2 : ℝ) : ℂ)
    have hc : ‖c‖ = 3 * ‖h‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : ‖L r‖ ≤ ‖L (c • B)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [r.coeFn_toLp (p := 2) two_ne_zero volume,
        (c • B).coeFn_toLp (p := 2) two_ne_zero volume] with x hr hB
      change ‖r.toLp 2 volume x‖ ≤ ‖(c • B).toLp 2 volume x‖
      rw [hr, hB, smul_apply, norm_smul, hc]
      exact packet_taylor g hg z h hh x
    rwa [map_smul, norm_smul, hc] at hle
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hs : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ * (3 * ‖L B‖) < ε :=
    (continuous_norm.mul_const (3 * ‖L B‖)).continuousAt.eventually_lt continuousAt_const (by simpa)
  filter_upwards [hs, Metric.ball_mem_nhds (0 : ℂ) one_pos] with h hsmall hh
  change ‖L (g (z + h)) - L (g z) - h • L (position (g z))‖ ≤ _
  rw [← map_smul, ← map_sub, ← map_sub]
  refine (hb h (le_of_lt (by simpa [Metric.mem_ball] using hh))).trans ?_
  linarith [mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg h)]

private noncomputable abbrev scale (ω : ℝ) : ℂ := ((Real.sqrt (2 * ω) : ℝ) : ℂ)⁻¹

private noncomputable abbrev lower (ω : ℝ) :=
  scale ω • ((ω : ℂ) • position + SchwartzMap.derivCLM ℂ ℂ)

private noncomputable abbrev raiseOp (ω : ℝ) :=
  scale ω • ((ω : ℂ) • position - SchwartzMap.derivCLM ℂ ℂ)

private noncomputable abbrev hamiltonian (ω u : ℝ) :=
  (ω : ℂ) • (raiseOp ω ∘L lower ω + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _) - (u : ℂ) • position

private lemma scale_sq {ω : ℝ} (hω : 0 < ω) : scale ω ^ 2 * (2 * ω) = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ 2 * ω by positivity)
  have hs' : ((Real.sqrt (2 * ω) : ℝ) : ℂ) ^ 2 = 2 * ω := by exact_mod_cast hs
  simp only [scale, inv_pow, hs']
  apply inv_mul_cancel₀
  exact_mod_cast (show (2 * ω : ℝ) ≠ 0 by positivity)

private lemma ground_derivative {ω : ℝ} (hω : 0 < ω) {f : SchwartzMap ℝ ℂ}
    (hf : lower ω f = 0) (x : ℝ) : deriv f x = -(ω : ℂ) * x * f x := by
  have hx := congrArg (fun g : SchwartzMap ℝ ℂ ↦ g x) hf
  change scale ω * (ω * position f x + deriv f x) = 0 at hx
  rw [position_apply] at hx
  rcases mul_eq_zero.mp hx with hs | hs
  · have := scale_sq hω
    simp [hs] at this
  · linear_combination hs

private lemma packet_space_derivative {ω : ℝ} {f g : SchwartzMap ℝ ℂ} {z : ℂ}
    (hf : ∀ x : ℝ, deriv f x = -(ω : ℂ) * x * f x)
    (hg : ∀ x : ℝ, g x = exp (z * x) * f x) (x : ℝ) :
    deriv g x = (z - ω * x) * g x := by
  have h := ((Complex.ofRealCLM.hasDerivAt.const_mul z).cexp.mul (f.hasDerivAt x)).deriv
  rw [show (g : ℝ → ℂ) = _ from funext hg]
  refine h.trans ?_
  simp [hf]; ring

private lemma packet_hamiltonian {ω : ℝ} (hω : 0 < ω) (u : ℝ) {g : SchwartzMap ℝ ℂ} {z : ℂ}
    (hg : ∀ x : ℝ, deriv g x = (z - ω * x) * g x) :
    hamiltonian ω u g = ((ω : ℂ) / 2 - z ^ 2 / 2) • g + ((ω : ℂ) * z - u) • position g := by
  have hlow : lower ω g = (scale ω * z) • g := by
    ext x
    change scale ω * ((ω : ℂ) * position g x + deriv g x) = _
    rw [position_apply, hg, smul_apply, smul_eq_mul]; ring
  ext x
  change (ω : ℂ) * (((raiseOp ω) ((lower ω) g)) x + (1 / 2 : ℂ) * g x) - u * position g x = _
  rw [hlow, map_smul]
  simp only [add_apply, smul_apply, smul_eq_mul, position_apply]
  change (ω : ℂ) * (scale ω * z * (scale ω * (ω * position g x - deriv g x)) + _) - _ = _
  rw [hg, position_apply]
  linear_combination ((ω : ℂ) * x - z / 2) * z * g x * (scale_sq hω)

private noncomputable abbrev Space := Lp ℂ 2 (volume : Measure ℝ)

private noncomputable abbrev embed := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)

-- Only the test state needs a strong derivative; the evolving state is weakly tested.
private lemma moving_test {F v : ℝ → Space} {F' : Space} {b : ℂ} {t : ℝ}
    (hF : HasDerivAt F F' t) (hv : ContinuousAt v t)
    (hb : HasDerivAt (fun u ↦ inner ℂ (F t) (v u)) b t) :
    HasDerivAt (fun u ↦ inner ℂ (F u) (v u)) (inner ℂ F' (v t) + b) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hF hb ⊢
  have h := (hF.inner (𝕜 := ℂ) (hv.tendsto.mono_left nhdsWithin_le_nhds)).add hb
  refine h.congr (fun u ↦ ?_)
  simp only [slope_def_module, inner_smul_left_eq_smul, inner_sub_left,
    ← smul_add, sub_add_sub_cancel]

open scoped ComplexConjugate

private lemma packet_overlap {ω : ℝ} (hω : 0 < ω) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = f 0 * exp (-(ω : ℂ) * x ^ 2 / 2))
    (hn : ‖embed f‖ = 1) {z : ℂ} {g : SchwartzMap ℝ ℂ}
    (hg : ∀ x : ℝ, g x = exp (z * x) * f x) :
    inner ℂ (embed f) (embed g) = exp (z ^ 2 / (4 * ω)) := by
  let C := f 0 * conj (f 0)
  have H (w : ℂ) : (∫ x : ℝ, exp (w * x) * f x * conj (f x)) =
      C * ((Real.pi / (ω : ℂ)) ^ (1 / 2 : ℂ)) * exp (w ^ 2 / (4 * ω)) := by
    have hfun (x : ℝ) : exp (w * x) * f x * conj (f x) =
        C * exp (-(ω : ℂ) * x ^ 2 + w * x + 0) := by
      rw [hf x]; simp only [← Complex.exp_conj, map_div₀,
        map_mul, map_neg, map_pow, Complex.conj_ofReal, map_ofNat, C, add_zero]
      rw [show -(ω : ℂ) * x ^ 2 + w * x = w * x + (-(ω : ℂ) * x ^ 2 / 2 + -ω * x ^ 2 / 2)
        by ring, Complex.exp_add, Complex.exp_add]
      ring
    simp_rw [hfun]
    rw [integral_const_mul, integral_cexp_quadratic (b := -(ω : ℂ)) (by simpa using hω) w 0]
    simp [mul_neg, div_neg, mul_assoc]
  have hzero : C * ((Real.pi / (ω : ℂ)) ^ (1 / 2 : ℂ)) = 1 := by
    have hnorm := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (embed f)
    rw [hn] at hnorm
    change inner ℂ (f.toLp 2 volume) (f.toLp 2 volume) = _ at hnorm
    rw [SchwartzMap.inner_toL2_toL2_eq f f volume] at hnorm
    have h0 := H 0
    simp only [zero_mul, exp_zero, one_mul, zero_pow (by decide : 2 ≠ 0), zero_div, mul_one] at h0
    apply h0.symm.trans
    change (∫ x : ℝ, f x * conj (f x)) = ((1 : ℝ) : ℂ) ^ 2 at hnorm
    simpa using hnorm
  change inner ℂ (f.toLp 2 volume) (g.toLp 2 volume) = _
  rw [SchwartzMap.inner_toL2_toL2_eq f g volume]
  have hw := H z
  rw [hzero, one_mul] at hw
  change (∫ x : ℝ, g x * conj (f x)) = _
  simpa only [hg] using hw

private noncomputable def phase (ω t : ℝ) := exp (-I * (ω * t : ℝ))

private lemma phase_sub (ω t s : ℝ) : phase ω t * phase (-ω) s = phase ω (t - s) := by
  simp only [phase, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma phase_cancel (ω t : ℝ) : phase ω t * phase (-ω) t = 1 := by
  rw [phase_sub]; simp [phase]

private lemma phase_conj (ω t : ℝ) : conj (phase ω t) = phase (-ω) t := by
  simp [phase, ← Complex.exp_conj]

private lemma phase_deriv (ω t : ℝ) : HasDerivAt (phase ω) (-I * ω * phase ω t) t := by
  convert (((Complex.ofRealCLM.hasDerivAt.const_mul (ω : ℂ)).const_mul (-I)).cexp) using 1
  · funext x; simp [phase]
  · simp [phase]; ring

private lemma primitive_deriv {f : ℝ → ℂ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in a..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

-- The displacement parameter of the packet, in the rotating frame.
private noncomputable def displacement (ω a : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℂ :=
  I * phase ω t * ∫ s in a..t, phase (-ω) s * (γ s : ℂ)

private lemma displacement_deriv (ω a : ℝ) {γ : ℝ → ℝ} (hγ : Continuous γ) (t : ℝ) :
    HasDerivAt (displacement ω a γ) (-I * (ω * displacement ω a γ t - γ t)) t := by
  have h := ((phase_deriv ω t).const_mul I).mul <| primitive_deriv
    (f := fun s ↦ phase (-ω) s * (γ s : ℂ)) (by unfold phase; fun_prop) a t
  refine h.congr_deriv ?_
  dsimp [displacement]
  linear_combination I * (γ t : ℂ) * (phase_cancel ω t)

private noncomputable def interaction (ω a : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ s in a..t, (γ s : ℂ) * displacement ω a γ s

private noncomputable def packetScalar (ω a : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℂ :=
  exp (-I * ω * ((t : ℂ) - a) / 2 + I / (2 * ω) * interaction ω a γ t -
    displacement ω a γ t ^ 2 / (4 * ω))

private lemma packetScalar_deriv {ω : ℝ} (hω : 0 < ω) (a : ℝ) {γ : ℝ → ℝ}
    (hγ : Continuous γ) (t : ℝ) : HasDerivAt (packetScalar ω a γ)
      (packetScalar ω a γ t * (-I * (ω / 2 - displacement ω a γ t ^ 2 / 2))) t := by
  have hb := displacement_deriv ω a hγ t
  have hc : Continuous (displacement ω a γ) := continuous_iff_continuousAt.mpr
    (fun s ↦ (displacement_deriv ω a hγ s).continuousAt)
  have hj := primitive_deriv (f := fun s ↦ (γ s : ℂ) * displacement ω a γ s) (by fun_prop) a t
  have hfree := (((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (a : ℂ)).const_mul
    (-I * ω)).div_const 2
  have h := ((hfree.add (hj.const_mul (I / (2 * ω)))).sub ((hb.pow 2).div_const (4 * ω))).cexp
  refine h.congr_deriv ?_
  apply congrArg (exp _ * ·)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Nat.cast_ofNat]
  have hw : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  field_simp; ring

-- Strong solutions on the core are identified by the weak evolution for fixed test functions.
private lemma propagate_core (U : ℝ → ℝ → Space ≃ₗᵢ[ℂ] Space)
    (hid : ∀ s ψ, U s s ψ = ψ) (hcomp : ∀ r s t ψ, U t s (U s r ψ) = U t r ψ)
    (hc : ∀ s ψ, Continuous (fun t ↦ U t s ψ))
    (H : ℝ → SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ)
    (hw : ∀ s t f ψ, HasDerivAt (fun u ↦ inner ℂ (embed f) (U u s ψ))
      (-I * inner ℂ (embed (H t f)) (U t s ψ)) t)
    (F : ℝ → SchwartzMap ℝ ℂ)
    (hs : ∀ t, HasDerivAt (fun u ↦ embed (F u)) (-I • embed (H t (F t))) t)
    (a b : ℝ) : U b a (embed (F a)) = embed (F b) := by
  apply ext_inner_right ℂ
  intro ψ
  have hd (t : ℝ) : HasDerivAt (fun u ↦ inner ℂ (embed (F u)) (U u b ψ)) 0 t := by
    apply (moving_test (hs t) (hc b ψ).continuousAt (hw b t (F t) ψ)).congr_deriv
    simp [inner_smul_left]
  have hh := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) a b
  rw [hid] at hh
  have he := (U b a).inner_map_map (embed (F a)) (U a b ψ)
  rw [hcomp, hid] at he
  exact he.trans hh

private lemma packet_evolves {ω : ℝ} (hω : 0 < ω) (a : ℝ) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (g : ℂ → SchwartzMap ℝ ℂ) (hg : ∀ z h : ℂ, ∀ x : ℝ, g (z + h) x = exp (h * x) * g z x)
    (hd : ∀ z : ℂ, ∀ x : ℝ, deriv (g z) x = (z - ω * x) * g z x) (t : ℝ) :
    let F (u : ℝ) := packetScalar ω a γ u • g (displacement ω a γ u)
    HasDerivAt (fun u ↦ embed (F u)) (-I • embed (hamiltonian ω (γ t) (F t))) t := by
  let b := displacement ω a γ
  let A := packetScalar ω a γ
  dsimp only
  simp only [map_smul]
  have hb := (packet_derivative g hg (b t)).scomp t (displacement_deriv ω a hγ t)
  refine ((packetScalar_deriv hω a hγ t).smul hb).congr_deriv ?_
  rw [packet_hamiltonian hω _ (hd _), map_add, map_smul, map_smul]
  change A t • ((-I * (ω * b t - γ t)) • embed (position (g (b t)))) +
    (A t * (-I * (ω / 2 - b t ^ 2 / 2))) • embed (g (b t)) = _
  change _ = -I • (A t • (((ω / 2 : ℂ) - b t ^ 2 / 2) • embed (g (b t)) +
    (ω * b t - γ t) • embed (position (g (b t)))))
  module

private lemma phased_amplitude {ω : ℝ} (hω : 0 < ω) (a b : ℝ) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (f : SchwartzMap ℝ ℂ) (hn : ‖embed f‖ = 1) (hgnd : lower ω f = 0)
    (U : ℝ → ℝ → Space ≃ₗᵢ[ℂ] Space) (hid : ∀ s ψ, U s s ψ = ψ)
    (hcomp : ∀ r s t ψ, U t s (U s r ψ) = U t r ψ) (hc : ∀ s ψ, Continuous (fun t ↦ U t s ψ))
    (hw : ∀ s t f ψ, HasDerivAt (fun u ↦ inner ℂ (embed f) (U u s ψ))
      (-I * inner ℂ (embed (hamiltonian ω (γ t) f)) (U t s ψ)) t) :
    exp (I * (ω * (b - a) / 2 : ℝ)) * inner ℂ (embed f) (U b a (embed f)) =
      exp (I / (2 * ω) * interaction ω a γ b) := by
  have hf := ground_derivative hω hgnd
  have hgauss := ground_gaussian f hf
  choose g hg using packet_exists hω f hgauss
  have ha (z h : ℂ) (x : ℝ) : g (z + h) x = exp (h * x) * g z x := by
    simp only [hg, add_mul, Complex.exp_add]; ring
  let F (u : ℝ) := packetScalar ω a γ u • g (displacement ω a γ u)
  have hF := propagate_core U hid hcomp hc (fun t ↦ hamiltonian ω (γ t)) hw F
    (packet_evolves hω a hγ g ha (fun z ↦ packet_space_derivative hf (hg z))) a b
  have hzero : F a = f := by ext x; simp [F, packetScalar, interaction, displacement, hg]
  rw [hzero] at hF
  rw [hF, show embed (F b) = _ from map_smul embed (packetScalar ω a γ b) (g _), inner_smul_right,
    packet_overlap hω f hgauss hn (hg _)]
  dsimp only [packetScalar]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private noncomputable def prim (a : ℝ) (f : ℝ → ℂ) (t : ℝ) := ∫ s in a..t, f s

private lemma continuous_prim (a : ℝ) {f : ℝ → ℂ} (hf : Continuous f) : Continuous (prim a f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (primitive_deriv hf a t).continuousAt

private noncomputable def ordered (a b : ℝ) (f g : ℝ → ℂ) := ∫ t in a..b, f t * prim a g t

-- Splitting the square of integration into its two time orderings is the product rule
-- for the two primitives. This also covers a zero-length driving interval.
private lemma ordered_add_swap (a b : ℝ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ordered a b f g + ordered a b g f = prim a f b * prim a g b := by
  have hF := continuous_prim a hf
  have hG := continuous_prim a hg
  have hd (t : ℝ) : HasDerivAt (fun s ↦ prim a f s * prim a g s)
      (f t * prim a g t + g t * prim a f t) t := by
    apply ((primitive_deriv hf a t).mul (primitive_deriv hg a t)).congr_deriv
    dsimp [prim]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ ↦ hd t)
    (((hf.mul hG).add (hg.mul hF)).intervalIntegrable ..)
  rw [intervalIntegral.integral_add (f := fun t ↦ f t * prim a g t) (g := fun t ↦ g t * prim a f t)
    ((hf.mul hG).intervalIntegrable ..) ((hg.mul hF).intervalIntegrable ..)] at h
  simpa only [ordered, prim, intervalIntegral.integral_same, mul_zero, sub_zero] using h

private lemma ordered_twice (a b : ℝ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b, f t * prim a g t + g t * (prim a f b - prim a f t)) = 2 * ordered a b f g := by
  have hF := continuous_prim a hf
  have hG := continuous_prim a hg
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_add (f := fun t ↦ f t * prim a g t)
      (g := fun t ↦ g t * prim a f b - g t * prim a f t) ((hf.mul hG).intervalIntegrable ..)
      (((hg.mul_const _).sub (hg.mul hF)).intervalIntegrable ..),
    intervalIntegral.integral_sub (f := fun t ↦ g t * prim a f b) (g := fun t ↦ g t * prim a f t)
      ((hg.mul_const _).intervalIntegrable ..) ((hg.mul hF).intervalIntegrable ..),
    intervalIntegral.integral_mul_const]
  change ordered a b f g + (prim a g b * prim a f b - ordered a b g f) = _
  linear_combination -(ordered_add_swap a b hf hg)

private lemma prim_conj (a b : ℝ) (f : ℝ → ℂ) :
    prim a (fun t ↦ conj (f t)) b = conj (prim a f b) := by
  simp only [prim, intervalIntegral, integral_conj, map_sub]

private lemma ordered_real (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    2 * (ordered a b f (fun t ↦ conj (f t))).re = ‖prim a f b‖ ^ 2 := by
  let g (t : ℝ) := conj (f t)
  have hconj : ordered a b g f = conj (ordered a b f g) := by
    change prim a (fun t ↦ g t * prim a f t) b = conj (prim a (fun t ↦ f t * prim a g t) b)
    rw [← prim_conj]
    congr 1
    funext t
    simp [g, prim_conj]
  have h := ordered_add_swap a b hf (show Continuous g by unfold g; fun_prop)
  rw [hconj, show prim a g b = conj (prim a f b) from prim_conj .., Complex.mul_conj'] at h
  simpa [two_mul, g, ← Complex.ofReal_pow] using congrArg Complex.re h

private lemma integral_of_supported {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ∀ x, x ∉ Set.Icc a b → f x = 0) : (∫ x, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

private noncomputable def signal (ω : ℝ) (γ : ℝ → ℝ) (t : ℝ) := phase ω t * (γ t : ℂ)

private noncomputable def kernel (ω : ℝ) (γ : ℝ → ℝ) (t s : ℝ) :=
  phase ω |t - s| * (γ t : ℂ) * (γ s : ℂ)

private lemma signal_conj (ω : ℝ) (γ : ℝ → ℝ) (s : ℝ) :
    conj (signal ω γ s) = phase (-ω) s * (γ s : ℂ) := by simp [signal, phase_conj]

private lemma kernel_lower (ω : ℝ) (γ : ℝ → ℝ) {t s : ℝ} (h : s ≤ t) :
    kernel ω γ t s = signal ω γ t * conj (signal ω γ s) := by
  rw [kernel, abs_of_nonneg (sub_nonneg.mpr h), ← phase_sub, signal_conj, signal]; ring

private lemma kernel_upper (ω : ℝ) (γ : ℝ → ℝ) {t s : ℝ} (h : t ≤ s) :
    kernel ω γ t s = conj (signal ω γ t) * signal ω γ s := by
  have hsym : kernel ω γ t s = kernel ω γ s t := by unfold kernel; rw [abs_sub_comm]; ring
  rw [hsym, kernel_lower ω γ h, mul_comm]

private lemma kernel_row (ω a b t : ℝ) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (hs : ∀ x, x ∉ Set.Icc a b → γ x = 0) (ht : t ∈ Set.Icc a b) :
    let f := signal ω γ
    (∫ s, kernel ω γ t s) = f t * prim a (fun s ↦ conj (f s)) t +
      conj (f t) * (prim a f b - prim a f t) := by
  let f := signal ω γ
  have hf : Continuous f := by unfold f signal phase; fun_prop
  have hK : Continuous (kernel ω γ t) := by unfold kernel phase; fun_prop
  rw [integral_of_supported (ht.1.trans ht.2) (fun x hx ↦ by simp [kernel, hs x hx]),
    ← intervalIntegral.integral_add_adjacent_intervals (hK.intervalIntegrable (μ := volume) a t)
      (hK.intervalIntegrable (μ := volume) t b)]
  have hleft : (∫ s in a..t, kernel ω γ t s) = ∫ s in a..t, f t * conj (f s) := by
    apply intervalIntegral.integral_congr
    intro s hs'; rw [Set.uIcc_of_le ht.1] at hs'; exact kernel_lower ω γ hs'.2
  have hright : (∫ s in t..b, kernel ω γ t s) = ∫ s in t..b, conj (f t) * f s := by
    apply intervalIntegral.integral_congr
    intro s hs'; rw [Set.uIcc_of_le ht.2] at hs'; exact kernel_upper ω γ hs'.1
  rw [hleft, hright, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a t) (hf.intervalIntegrable t b)
  change f t * _ + conj (f t) * _ = f t * _ + conj (f t) * ((∫ s in a..b, f s) - ∫ s in a..t, f s)
  rw [← hadj, add_sub_cancel_left]
  rfl

private lemma kernel_integral (ω a b : ℝ) (hab : a ≤ b) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (hs : ∀ x, x ∉ Set.Icc a b → γ x = 0) :
    let f := signal ω γ
    (∫ t, ∫ s, kernel ω γ t s) = 2 * ordered a b f (fun t ↦ conj (f t)) := by
  let f := signal ω γ
  have hf : Continuous f := by unfold f signal phase; fun_prop
  rw [integral_of_supported hab (fun x hx ↦ by simp [kernel, hs x hx])]
  refine (intervalIntegral.integral_congr ?_).trans
    (ordered_twice a b hf (Complex.continuous_conj.comp hf))
  intro t ht
  exact kernel_row ω a b t hγ hs ((Set.uIcc_of_le hab) ▸ ht)

private lemma interaction_ordered (ω a b : ℝ) (γ : ℝ → ℝ) :
    let f := signal ω γ
    interaction ω a γ b = I * ordered a b f (fun t ↦ conj (f t)) := by
  dsimp only
  rw [interaction, ordered, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [prim, signal, displacement, map_mul, phase_conj, Complex.conj_ofReal]; ring

/-- In units `ℏ = m = 1`, let `ω > 0` and let the continuous real force `γ` vanish outside
the finite interval `[t₀, t₁]`, with `t₀ ≤ t₁`. On the Schwartz core in `L²(ℝ)`, position is
`q f x = x * f x`, and the ladder operators are `a = (ω q + d/dx) / √(2ω)` and
`a† = (ω q - d/dx) / √(2ω)`. Thus `q = (a + a†) / √(2ω)` and
`H₀ = ω (a† a + 1/2) = -(1/2) d²/dx² + (ω²/2) q²`.
Let `φ₀` be normalized and annihilated by `a`, hence the ground state of energy `ω / 2`.
Let `U(t,s)` be the unitary propagator for `H(t) = H₀ - γ(t) q`.

The propagator is specified by identity and composition, strong continuity, and the weak
Schrödinger equation tested against every Schwartz function. These are the standard propagator
conditions; the unbounded operators act on the Schwartz core, rather than on all of `L²(ℝ)`.
The complex inner product is conjugate-linear in its first argument.

Removing the free ground-state phase gives the double-integral exponential below. Its modulus
is `exp (-‖γ̂(ω)‖² / (4ω)) ≤ 1`, where `γ̂(ω) = ∫ t, exp (-iωt) γ(t)`, and the survival
probability is `exp (-‖γ̂(ω)‖² / (2ω))`.

Sources: R. P. Feynman, *Mathematical Formulation of the Quantum Theory of Electromagnetic
Interaction*, Physical Review 80 (1950), 440–457, Section 3, equations (13)–(15) and footnote 8,
doi:10.1103/PhysRev.80.440; R. P. Feynman, *Space-Time Approach to Non-Relativistic Quantum
Mechanics*, Reviews of Modern Physics 20 (1948), 367–387, doi:10.1103/RevModPhys.20.367;
M. Srednicki, *Quantum Field Theory* (2007), Chapter 7, equations (7.1)–(7.3), (7.9)–(7.11),
and (7.14), doi:10.1017/CBO9780511813917. -/
public theorem forced_harmonic_oscillator_vacuum_persistence
    (ω t₀ t₁ : ℝ) (hω : 0 < ω) (hTimes : t₀ ≤ t₁)
    (γ : ℝ → ℝ) (hContinuousForce : Continuous γ)
    (hSupport : ∀ t : ℝ, t ∉ Set.Icc t₀ t₁ → γ t = 0)
    (φ₀ : SchwartzMap ℝ ℂ) (hNormalized : ‖φ₀.toLp 2 volume‖ = 1)
    (U : ℝ → ℝ → Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 volume)
    (hIdentity : ∀ s : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ), U s s ψ = ψ)
    (hComposition : ∀ r s t : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      U t s (U s r ψ) = U t r ψ)
    (hStrongContinuous : ∀ s : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      Continuous (fun t : ℝ => U t s ψ)) :
    let q : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
    let D := SchwartzMap.derivCLM ℂ ℂ
    let a := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q + D)
    let ad := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q - D)
    let H₀ := (ω : ℂ) • (ad ∘L a + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _)
    let H := fun t : ℝ => H₀ - (γ t : ℂ) • q
    (hGround : a φ₀ = 0) →
    (hEvolution : ∀ s t : ℝ, ∀ f : SchwartzMap ℝ ℂ,
      ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      HasDerivAt (fun τ : ℝ => inner ℂ (f.toLp 2 volume) (U τ s ψ))
        (-I * inner ℂ ((H t f).toLp 2 volume) (U t s ψ)) t) →
    let amplitude := inner ℂ (φ₀.toLp 2 volume) (U t₁ t₀ (φ₀.toLp 2 volume))
    let vacuum := exp (I * (ω * (t₁ - t₀) / 2 : ℝ)) * amplitude
    let γhat := ∫ t : ℝ, exp (-I * (ω * t : ℝ)) * (γ t : ℂ)
    vacuum = exp (-(1 / (4 * ω) : ℝ) *
      ∫ t : ℝ, ∫ s : ℝ, exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ)) ∧
    ‖vacuum‖ = Real.exp (-(‖γhat‖ ^ 2) / (4 * ω)) ∧
    ‖vacuum‖ ≤ 1 ∧
    ‖amplitude‖ ^ 2 = Real.exp (-(‖γhat‖ ^ 2) / (2 * ω)) := by
  dsimp only
  intro hGround hEvolution
  let f := signal ω γ
  let W := ordered t₀ t₁ f (fun t ↦ conj (f t))
  let θ := ω * (t₁ - t₀) / 2
  let A := inner ℂ (embed φ₀) (U t₁ t₀ (embed φ₀))
  let V := exp (I * (θ : ℂ)) * A
  have hw : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hW : interaction ω t₀ γ t₁ = I * W := interaction_ordered ..
  have hK : (∫ t, ∫ s, kernel ω γ t s) = 2 * W :=
    kernel_integral ω t₀ t₁ hTimes hContinuousForce hSupport
  have hV : V = exp (-((1 / (2 * ω) : ℝ) : ℂ) * W) := by
    rw [show V = _ from phased_amplitude hω t₀ t₁ hContinuousForce φ₀ hNormalized hGround U
      hIdentity hComposition hStrongContinuous hEvolution, hW]
    congr 1; push_cast; field_simp; linear_combination W * I_mul_I
  have hFourier : (∫ t, f t) = prim t₀ f t₁ :=
    integral_of_supported hTimes (fun t ht ↦ by simp [f, signal, hSupport t ht])
  have hre : 2 * W.re = ‖∫ t, f t‖ ^ 2 := by
    rw [hFourier]; exact ordered_real t₀ t₁ (show Continuous f by unfold f signal phase; fun_prop)
  have hnorm : ‖V‖ = Real.exp (-(‖∫ t, f t‖ ^ 2) / (4 * ω)) := by
    rw [hV, Complex.norm_exp, ← hre, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    congr 1; field_simp; ring
  change V = exp ((-(1 / (4 * ω) : ℝ) : ℂ) * ∫ t, ∫ s, kernel ω γ t s) ∧
    ‖V‖ = Real.exp (-(‖∫ t, f t‖ ^ 2) / (4 * ω)) ∧ ‖V‖ ≤ 1 ∧
    ‖A‖ ^ 2 = Real.exp (-(‖∫ t, f t‖ ^ 2) / (2 * ω))
  refine ⟨?_, hnorm, ?_, ?_⟩
  · rw [hV, hK]; congr 1; push_cast; field_simp; ring
  · rw [hnorm, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · have hphase : ‖V‖ = ‖A‖ := by simp [V, Complex.norm_exp_I_mul_ofReal]
    rw [← hphase, hnorm, sq, ← Real.exp_add]; congr 1; field_simp; ring

end WantedExt.Physics
