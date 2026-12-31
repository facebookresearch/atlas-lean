/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Weak time derivatives and Bochner primitives
-/

@[expose] public section

namespace AubinLionsSimon

section

open Set MeasureTheory
open scoped ContDiff Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Time primitive.** For $v:\mathbb R\to X$ with values in a real normed space and $t\in
\mathbb R$, the oriented Bochner interval integral $\int_0^t v(s)\,ds$. For $t<0$ it is
$-\int_{(t,0]}v(s)\,ds$; for $t\ge0$ it is $\int_{(0,t]}v(s)\,ds$. It is zero when $v$ is not
integrable on the interval between $0$ and $t$, or when $X$ is not complete.

Derived here.
-/
noncomputable def timePrimitive (v : ℝ → X) (t : ℝ) : X :=
  ∫ s in (0 : ℝ)..t, v s

omit [CompleteSpace X] in
/-- **Increments of the time primitive.**
Let $v:\mathbb R\to X$ into a real normed space be Lebesgue integrable, and $s\le t$. Its
oriented primitive $P_v(t)=\int_0^t v(r)\,dr$ satisfies $\Vert
P_v(t)-P_v(s)\Vert\le\int_{(s,t)}\Vert v(r)\Vert\,dr$.

Derived here.
-/
theorem norm_timePrimitive_sub_le {v : ℝ → X} (hv : Integrable v volume) {s t : ℝ} (hst : s ≤ t) :
    ‖timePrimitive v t - timePrimitive v s‖ ≤ ∫ r in Ioo s t, ‖v r‖ := by
  rw [timePrimitive, timePrimitive,
    intervalIntegral.integral_interval_sub_left (hv.intervalIntegrable (a := 0) (b := t))
      (hv.intervalIntegrable (a := 0) (b := s))]
  calc
    ‖∫ r in s..t, v r‖ ≤ ∫ r in s..t, ‖v r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hst
    _ = ∫ r in Ioo s t, ‖v r‖ := by
      rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]

/-- **Integration by parts for the primitive of a continuous function.**
Let $v:\mathbb R\to X$ be continuous into a real Banach space, $T\ge0$, and let
$\varphi:\mathbb R\to\mathbb R$ be smooth with $\varphi(0)=\varphi(T)=0$. Then
$\int_{(0,T)}\varphi'(t)P_v(t)\,dt=-\int_{(0,T)}\varphi(t)v(t)\,dt$, where $P_v(t)=\int_0^t
v(s)\,ds$.

Derived here.
-/
theorem integral_deriv_smul_timePrimitive_of_continuous {v : ℝ → X} (hv : Continuous v)
    {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (hEnd : φ T = 0) :
    ∫ t, deriv φ t • timePrimitive v t ∂(volume.restrict (Ioo 0 T)) =
      - ∫ t, φ t • v t ∂(volume.restrict (Ioo 0 T)) := by
  have hV (t : ℝ) : HasDerivAt (timePrimitive v) (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have hφ' (t : ℝ) : HasDerivAt φ (deriv φ t) t :=
    (hφ.differentiable (by simp) t).hasDerivAt
  have hdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (a := 0) (b := T) (fun t _ => hφ' t) (fun t _ => hV t)
    (hdφ.intervalIntegrable 0 T) (hv.intervalIntegrable 0 T)
  simp only [h0, hEnd, zero_smul, sub_self, zero_sub] at h
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at h
  exact neg_eq_iff_eq_neg.mp h.symm

end

section

open Set MeasureTheory
open scoped ContDiff

/-- **A test function with integral one.**
For each real $T>0$ there is a smooth $\psi:\mathbb R\to\mathbb R$ with compact support, with
the closure of its nonzero set contained in $(0,T)$, and with $\int_{\mathbb R}\psi(t)\,dt=1$.

Derived here.
-/
theorem exists_normalized_scalar_test {T : ℝ} (hT : 0 < T) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 T ∧
      ∫ t, ψ t = 1 := by
  let b : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_,
    b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  intro t ht
  have hd : |t - T / 2| ≤ T / 4 := by
    simpa [Metric.mem_closedBall, Real.dist_eq, b] using ht
  exact ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩

/-- **Primitive of a test function with integral zero.**
For real $a,b$, let $\theta:\mathbb R\to\mathbb R$ be smooth, vanish outside $(a,b)$ and have
$\int_{\mathbb R}\theta(t)\,dt=0$. There is a smooth compactly supported $\Phi:\mathbb
R\to\mathbb R$ vanishing outside $(a,b)$ with $\Phi'=\theta$.

Derived here.
-/
theorem exists_scalar_test_primitive {a b : ℝ} {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hs : Function.support θ ⊆ Ioo a b)
    (hzero : ∫ t, θ t = 0) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ Function.support Φ ⊆ Ioo a b ∧
      deriv Φ = θ := by
  let Φ : ℝ → ℝ := fun x => ∫ t in a..x, θ t
  have hderiv (x : ℝ) : HasDerivAt Φ (θ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hθ.continuous.intervalIntegrable a x)
      hθ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hθ.continuous.continuousAt
  have hd : deriv Φ = θ := funext fun x => (hderiv x).deriv
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hderiv x).differentiableAt, hd ▸ hθ⟩
  have hsΦ : Function.support Φ ⊆ Ioo a b := by
    intro x hx
    by_contra hx'
    have hxzero : Φ x = 0 := by
      rcases not_and_or.mp (show ¬ (a < x ∧ x < b) from hx') with hl | hr
      · rw [show Φ x = -(∫ y in x..a, θ y) from intervalIntegral.integral_symm _ _,
          intervalIntegral.integral_of_le (le_of_not_gt hl)]
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        · simp
        · intro y hy
          by_contra hny
          exact (not_lt_of_ge hy.2) (hs hny).1
      · have hsub : Function.support θ ⊆ Ioc a x := fun y hy =>
          ⟨(hs hy).1, (hs hy).2.le.trans (le_of_not_gt hr)⟩
        exact (intervalIntegral.integral_eq_integral_of_support_subset hsub).trans hzero
    exact hx hxzero
  have hc : tsupport Φ ⊆ Icc a b :=
    closure_minimal (hsΦ.trans Ioo_subset_Icc_self) isClosed_Icc
  exact ⟨Φ, hΦ, isCompact_Icc.of_isClosed_subset isClosed_closure hc, hsΦ, hd⟩

end

section

open MeasureTheory Set Filter
open scoped ContDiff

/-- **A zero weak time derivative forces a constant.**
Let $T>0$ and $f:\mathbb R\to X$ into a real Banach space be integrable on $(0,T)$. If
$\int_{(0,T)}\varphi'(t)f(t)\,dt=0$ for every smooth compactly supported $\varphi$ vanishing
outside $(0,T)$, then $f$ equals a constant almost everywhere on $(0,T)$.

Derived here.
-/
theorem ae_eq_const_of_weak_time_deriv_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ}
    (hT : 0 < T) {f : ℝ → X} (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hderiv : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Function.support φ ⊆ Ioo 0 T →
      ∫ t, deriv φ t • f t ∂volume.restrict (Ioo 0 T) = 0) :
    ∃ c : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t = c := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  obtain ⟨ψ, hψ, hψc, hψs, hψint⟩ := exists_normalized_scalar_test hT
  let c : X := ∫ t, ψ t • f t ∂μ
  have hsupport (k : ℝ → ℝ) (hs : tsupport k ⊆ Ioo 0 T) :
      ∫ t, k t ∂μ = ∫ t, k t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_contra hne
    exact ht (hs (subset_closure hne))
  have hmul (k : ℝ → ℝ) (hk : Continuous k) (hkc : HasCompactSupport k) :
      Integrable (fun t => k t • f t) μ := by
    obtain ⟨M, hM⟩ := (hkc.isCompact_range hk).isBounded.exists_norm_le
    apply hf.bdd_smul M hk.aestronglyMeasurable
    exact Eventually.of_forall (fun t => hM (k t) ⟨t, rfl⟩)
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hf' : Integrable (fun x => f x - c) μ := hf.sub (integrable_const c)
  have hloc : LocallyIntegrableOn (fun x => f x - c) (Ioo 0 T) volume :=
    (show IntegrableOn (fun x => f x - c) (Ioo 0 T) volume from hf').locallyIntegrableOn
  refine ⟨c, ?_⟩
  have h := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (f := fun x => f x - c) ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h] with x hx hxI
    exact sub_eq_zero.mp (hx hxI)
  · intro φ hφ hφc hφs
    let a : ℝ := ∫ t, φ t
    let θ : ℝ → ℝ := fun t => φ t - a * ψ t
    have hθ : ContDiff ℝ ∞ θ := hφ.sub (contDiff_const.mul hψ)
    have hθs : Function.support θ ⊆ Ioo 0 T := by
      intro t ht
      by_contra hI
      have h1 : φ t = 0 := by
        by_contra hx
        exact hI (hφs (subset_closure hx))
      have h2 : ψ t = 0 := by
        by_contra hx
        exact hI (hψs (subset_closure hx))
      exact ht (by simp [θ, h1, h2])
    have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hψi : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hψc
    have hθi : ∫ t, θ t = 0 := by
      simp only [θ, integral_sub hφi (hψi.const_mul a), integral_const_mul, hψint, mul_one, a,
        sub_self]
    obtain ⟨Φ, hΦ, hΦc, hΦs, hdΦ⟩ := exists_scalar_test_primitive hθ hθs hθi
    have hθf : ∫ t, θ t • f t ∂μ = 0 := by
      simpa only [μ, hdΦ] using hderiv Φ hΦ hΦc hΦs
    have hφf := hmul φ hφ.continuous hφc
    have hψf := hmul ψ hψ.continuous hψc
    have hab : Integrable (fun t => a • (ψ t • f t)) μ := hψf.smul a
    have hA : ∫ t, φ t • f t ∂μ = a • c := by
      apply sub_eq_zero.mp
      rw [show a • c = ∫ t, a • (ψ t • f t) ∂μ from (integral_smul _ _).symm,
        ← integral_sub hφf hab]
      simpa only [θ, sub_smul, mul_smul] using hθf
    have hφμ : ∫ t, φ t ∂μ = a := hsupport φ hφs
    have hrestrict : ∫ t, φ t • (f t - c) ∂μ = 0 := by
      simp only [smul_sub]
      rw [integral_sub hφf (hφi.restrict.smul_const c), integral_smul_const, hφμ, hA, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)
      (fun t ht => show φ t • (f t - c) = 0 from by
        have hzero : φ t = 0 := by
          by_contra hx
          exact ht (hφs (subset_closure hx))
        rw [hzero, zero_smul])]
    exact hrestrict

end

section

open Set MeasureTheory Filter
open scoped ContDiff Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Time primitive of a difference.**
Let $v,w:\mathbb R\to X$ into a real normed space be Lebesgue integrable. For every
$t\in\mathbb R$, their oriented primitives satisfy $P_{v-w}(t)=P_v(t)-P_w(t)$, where
$P_z(t)=\int_0^t z(r)\,dr$.

Derived here.
-/
theorem timePrimitive_sub {v w : ℝ → X} (hv : Integrable v volume)
    (hw : Integrable w volume) (t : ℝ) :
    timePrimitive (fun r => v r - w r) t = timePrimitive v t - timePrimitive w t :=
  intervalIntegral.integral_sub hv.intervalIntegrable hw.intervalIntegrable

/-- **Continuity of the time primitive.**
For $v:\mathbb R\to X$ into a real normed space Lebesgue integrable on $\mathbb R$, the
oriented primitive $t\mapsto\int_0^t v(r)\,dr$ is continuous.

Derived here.
-/
theorem continuous_timePrimitive {v : ℝ → X} (hv : Integrable v volume) :
    Continuous (timePrimitive v) :=
  hv.continuous_primitive 0

/-- **Norm bound for the time primitive.**
For $v:\mathbb R\to X$ into a real normed space Lebesgue integrable on $\mathbb R$ and
$t\ge0$, $\Vert\int_0^t v(r)\,dr\Vert\le\int_{\mathbb R}\Vert v(r)\Vert\,dr$.

Derived here.
-/
theorem norm_timePrimitive_le {v : ℝ → X} (hv : Integrable v volume) {t : ℝ} (ht : 0 ≤ t) :
    ‖timePrimitive v t‖ ≤ ∫ r, ‖v r‖ := by
  calc
    ‖timePrimitive v t‖ ≤ ∫ r in Ioo 0 t, ‖v r‖ := by
      simpa [show timePrimitive v 0 = 0 from by simp [timePrimitive] ] using
        norm_timePrimitive_sub_le hv ht
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun r => norm_nonneg (v r)) hv.norm

variable [CompleteSpace X]

/-- **Integration by parts for the time primitive.**
Let $v:\mathbb R\to X$ be Lebesgue integrable into a real Banach space, $T\ge0$, and
$\varphi:\mathbb R\to\mathbb R$ be smooth with $\varphi(0)=\varphi(T)=0$. Then
$\int_{(0,T)}\varphi'(t)P_v(t)\,dt=-\int_{(0,T)}\varphi(t)v(t)\,dt$, where $P_v(t)=\int_0^t
v(s)\,ds$.

Derived here.
-/
theorem integral_deriv_smul_timePrimitive {v : ℝ → X} (hv : Integrable v volume)
    {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (hEnd : φ T = 0) :
    ∫ t, deriv φ t • timePrimitive v t ∂(volume.restrict (Ioo 0 T)) =
      - ∫ t, φ t • v t ∂(volume.restrict (Ioo 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hμ : μ.real Set.univ = T := by simp [measureReal_def, μ, Real.volume_Ioo, hT]
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hbounded (a : ℝ → ℝ) (ha : Continuous a) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ‖a t‖ ≤ C := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image ha).isBounded.exists_norm_le
    exact ⟨max M 0, le_max_right _ _, fun t ht => (hM (a t) ⟨t, ht, rfl⟩).trans
      (le_max_left _ _)⟩
  obtain ⟨A, hA, hAb⟩ := hbounded (deriv φ) hφ'
  obtain ⟨B, hB, hBb⟩ := hbounded φ hφ.continuous
  let J (f : ℝ → X) :=
    (∫ t, deriv φ t • timePrimitive f t ∂μ) + ∫ t, φ t • f t ∂μ
  have hleft {f : ℝ → X} (hf : Integrable f volume) :
      Integrable (fun t => deriv φ t • timePrimitive f t) μ :=
    ((hφ'.smul (continuous_timePrimitive hf)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hright {f : ℝ → X} (hf : Integrable f volume) :
      Integrable (fun t => φ t • f t) μ := by
    apply hf.restrict.bdd_smul B hφ.continuous.aestronglyMeasurable
    filter_upwards [hmem] with r hr
    exact hBb r (Ioo_subset_Icc_self hr)
  have hsub {f g : ℝ → X} (hf : Integrable f volume) (hg : Integrable g volume) :
      J (fun r => f r - g r) = J f - J g := by
    simp only [J, timePrimitive_sub hf hg, smul_sub,
      integral_sub (hleft hf) (hleft hg), integral_sub (hright hf) (hright hg)]
    abel
  have hbound {f : ℝ → X} (hf : Integrable f volume) :
      ‖J f‖ ≤ (A * T + B) * ∫ r, ‖f r‖ := by
    let N : ℝ := ∫ r, ‖f r‖
    have hL : ‖∫ t, deriv φ t • timePrimitive f t ∂μ‖ ≤ (A * N) * T := by
      refine (norm_integral_le_of_norm_le_const (μ := μ) (C := A * N) ?_).trans ?_
      · filter_upwards [hmem] with r hr
        rw [norm_smul]
        exact mul_le_mul (hAb r (Ioo_subset_Icc_self hr))
          (norm_timePrimitive_le hf hr.1.le) (norm_nonneg _) hA
      · simp [hμ, mul_comm]
    have hR : ‖∫ t, φ t • f t ∂μ‖ ≤ B * N := by
      calc
        _ ≤ ∫ t, B * ‖f t‖ ∂μ := by
          refine norm_integral_le_of_norm_le (hf.norm.restrict.const_mul B) ?_
          filter_upwards [hmem] with r hr
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hBb r (Ioo_subset_Icc_self hr)) (norm_nonneg _)
        _ ≤ B * N := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
            (Eventually.of_forall fun r => norm_nonneg (f r)) hf.norm) hB
    calc
      ‖J f‖ ≤ _ := norm_add_le _ _
      _ ≤ (A * N) * T + B * N := add_le_add hL hR
      _ = _ := by change (A * N) * T + B * N = (A * T + B) * N; ring
  have Cnonneg : 0 ≤ A * T + B := add_nonneg (mul_nonneg hA hT) hB
  have hz : J v = 0 := by
    by_contra hne
    let δ := ‖J v‖ / (A * T + B + 1)
    have hδ : 0 < δ := div_pos (norm_pos_iff.mpr hne) (by linarith)
    obtain ⟨g, -, hvg, hg, hgi⟩ := hv.exists_hasCompactSupport_integral_sub_le hδ
    have hJg : J g = 0 := add_eq_zero_iff_eq_neg.mpr
      (integral_deriv_smul_timePrimitive_of_continuous hg hT hφ h0 hEnd)
    have hle : ‖J v‖ ≤ (A * T + B) * δ := by
      rw [← sub_zero (J v), ← hJg, ← hsub hv hgi]
      exact (hbound (hv.sub hgi)).trans (mul_le_mul_of_nonneg_left hvg Cnonneg)
    have he : δ * (A * T + B + 1) = ‖J v‖ := div_mul_cancel₀ _ (by linarith)
    nlinarith
  exact add_eq_zero_iff_eq_neg.mp hz

end

section

open Set MeasureTheory Filter
open scoped ContDiff Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Continuous representative under an integrable weak time derivative.**
Let $T>0$ and let $f,v:\mathbb R\to X$ into a real Banach space be integrable on $(0,T)$. If
$\int_{(0,T)}\varphi' f=-\int_{(0,T)}\varphi v$ for every smooth compactly supported $\varphi$
vanishing outside $(0,T)$, then there exists continuous $g:\mathbb R\to X$ agreeing with $f$
almost everywhere on $(0,T)$ and satisfying $\Vert g(t)-g(s)\Vert\le\int_{(s,t)}\Vert
v(r)\Vert\,dr$ for $0\le s\le t\le T$.

Derived here.
-/
theorem exists_continuous_of_weak_time_derivative {T : ℝ} (hT : 0 < T)
    {f v : ℝ → X} (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hv : Integrable v (volume.restrict (Ioo 0 T)))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Function.support φ ⊆ Ioo 0 T →
      (∫ t, deriv φ t • f t ∂volume.restrict (Ioo 0 T)) =
        -(∫ t, φ t • v t ∂volume.restrict (Ioo 0 T))) :
    ∃ g : C(ℝ, X), (∀ᵐ t ∂volume.restrict (Ioo 0 T), f t = g t) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖g t - g s‖ ≤ ∫ r in Ioo s t, ‖v r‖ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let w : ℝ → X := (Ioo 0 T).indicator v
  have hwi : Integrable w volume := (integrable_indicator_iff measurableSet_Ioo).mpr hv
  have hwm : w =ᵐ[μ] v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    exact indicator_of_mem hr _
  have hp : Integrable (timePrimitive w) μ :=
    ((continuous_timePrimitive hwi).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hz : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Function.support φ ⊆ Ioo 0 T →
      ∫ t, deriv φ t • (f t - timePrimitive w t) ∂μ = 0 := by
    intro φ hφ hφc hφs
    have hφ0 : φ 0 = 0 := by
      by_contra h
      exact (lt_irrefl (0 : ℝ)) (hφs h).1
    have hφT : φ T = 0 := by
      by_contra h
      exact (lt_irrefl T) (hφs h).2
    have he : (∫ t, φ t • w t ∂μ) = ∫ t, φ t • v t ∂μ :=
      integral_congr_ae (hwm.mono fun r hr => congrArg (fun y => φ r • y) hr)
    have hD : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hmul : Integrable (fun t => deriv φ t • f t) μ := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.image hD).isBounded.exists_norm_le
      apply hf.bdd_smul M hD.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo] with r hr
      exact hM (deriv φ r) ⟨r, Ioo_subset_Icc_self hr, rfl⟩
    have hmulP : Integrable (fun t => deriv φ t • timePrimitive w t) μ :=
      ((hD.smul (continuous_timePrimitive hwi)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    simp only [smul_sub]
    rw [integral_sub hmul hmulP, hw φ hφ hφc hφs,
      integral_deriv_smul_timePrimitive hwi hT.le hφ hφ0 hφT, he, sub_self]
  obtain ⟨c, hc⟩ := ae_eq_const_of_weak_time_deriv_zero hT (hf.sub hp) hz
  refine ⟨⟨fun t => timePrimitive w t + c, (continuous_timePrimitive hwi).add
    continuous_const⟩, ?_, ?_⟩
  · filter_upwards [hc] with r hr
    exact (sub_eq_iff_eq_add.mp hr).trans (add_comm _ _)
  · intro s t hs hst ht
    change ‖timePrimitive w t + c - (timePrimitive w s + c)‖ ≤ _
    rw [add_sub_add_right_eq_sub]
    refine (norm_timePrimitive_sub_le hwi hst).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo s t) measurableSet_Ioo] with r hr
    have hrI : r ∈ Ioo 0 T := ⟨hs.trans_lt hr.1, hr.2.trans_le ht⟩
    rw [show w r = v r from indicator_of_mem hrI v]

end

end AubinLionsSimon
