/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TransportSEIR
import MathlibExt.Analysis.ScalarCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The growth rate of the transport SEIR model

For the transport SEIR model in its linear phase, let $\lambda$ be its growth rate, the unique real
root of $\mu\Psi(\lambda)G(\lambda) = 1$.

* The exponential profiles $\bar n_E(x) = \mu\Psi(\lambda)e^{-\lambda x}\pi_{K_{E\to I}}(x)$ and
  $\bar n_I(x) = e^{-\lambda x}\pi_{K_{I\to R}}(x)$ are continuous and positive, and
  $e^{\lambda t}\bar n$ is a solution. A nonzero solution of the form $e^{\lambda' t}m$ with
  $\lambda'$ real has $\lambda' = \lambda$ and $m$ a multiple of $\bar n$.
* A solution starting between $\alpha\bar n$ and $\beta\bar n$ stays between
  $\alpha e^{\lambda t}\bar n$ and $\beta e^{\lambda t}\bar n$.
* For a solution comparable to $\bar n$ at some time and a finite nonzero measure $\kappa$ on
  $[0, x_I^*]$, the observable $Y_\kappa(t) = \int n_I(x, t)\,d\kappa(x)$ has
  $\log Y_\kappa(t) - \lambda t$ bounded from then on, so $\frac1t \log Y_\kappa(t) \to \lambda$.
-/

public section

namespace Domains.Biology.Epidemiology.TransportSEIR

open MeasureTheory Set Real Filter Topology
open Domains.Biology.Ecology.KeyfitzEntropy (survival)

/-! ### Survival and transport -/

private theorem Hazard.continuous_profile (K : Hazard) (r : ℝ) : Continuous (profile K r) := by
  rw [show profile K r = fun x => exp (-(r * x)) * survival K.rate x from funext (profile_eq K r)]
  exact (continuous_const.mul continuous_id).neg.rexp.mul K.continuous_antitone_survival.1

private theorem profile_pos (K : Hazard) (r x : ℝ) : 0 < profile K r x := by
  rw [profile_eq]
  exact mul_pos (exp_pos _) (exp_pos _)

private theorem profile_zero (K : Hazard) (r : ℝ) : profile K r 0 = 1 := by
  simp [profile_eq, survival]

private theorem Hazard.measurable_transport (K : Hazard) {w b : ℝ → ℝ}
    (hw : Measurable w) (hb : Measurable b) (t : ℝ) : Measurable (transport K w b t) := by
  have hπ := K.continuous_antitone_survival.1.measurable
  rw [show transport K w b t = fun x => if x < t then b (t - x) * survival K.rate x
    else w (x - t) * (survival K.rate x / survival K.rate (x - t)) from
      funext (transport_eq K w b t)]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((hb.comp (measurable_const.sub measurable_id)).mul hπ)
    ((hw.comp (measurable_id.sub_const t)).mul (hπ.div (hπ.comp (measurable_id.sub_const t))))

-- At time `t ≥ 0`, the density on `[0, L]` is bounded by the bounds of the initial density on
-- `[0, L]` and of the inflow on `[0, t]`.
private theorem Hazard.abs_transport_le (K : Hazard) {w b : ℝ → ℝ} {L t Cw Cb : ℝ}
    (ht : 0 ≤ t) (hw : ∀ x ∈ Icc 0 L, |w x| ≤ Cw) (hb : ∀ s ∈ Icc 0 t, |b s| ≤ Cb) {x : ℝ}
    (hx : x ∈ Icc 0 L) : |transport K w b t x| ≤ max Cb Cw := by
  rw [transport_eq]
  split_ifs with hxt
  · rw [abs_mul, abs_of_pos (show 0 < survival K.rate x from exp_pos _)]
    have hb' := hb (t - x) ⟨by linarith, by linarith [hx.1]⟩
    calc |b (t - x)| * survival K.rate x ≤ Cb * 1 :=
          mul_le_mul hb' (K.continuous_antitone_survival.2.2 x hx.1) (exp_pos _).le
            ((abs_nonneg _).trans hb')
      _ ≤ max Cb Cw := by rw [mul_one]; exact le_max_left _ _
  · have hxt' : t ≤ x := not_lt.1 hxt
    have hw' := hw (x - t) ⟨by linarith, by linarith [hx.2]⟩
    have hq : 0 < survival K.rate x / survival K.rate (x - t) := div_pos (exp_pos _) (exp_pos _)
    rw [abs_mul, abs_of_pos hq]
    calc |w (x - t)| * (survival K.rate x / survival K.rate (x - t)) ≤ Cw * 1 :=
          mul_le_mul hw' ((div_le_one (exp_pos _)).2
            (K.continuous_antitone_survival.2.1 (by linarith))) hq.le ((abs_nonneg _).trans hw')
      _ ≤ max Cb Cw := by rw [mul_one]; exact le_max_right _ _

private theorem transport_nonneg {K : Hazard} {w b : ℝ → ℝ} {L t x : ℝ} (ht : 0 ≤ t)
    (hw : ∀ y ∈ Icc 0 L, 0 ≤ w y) (hb : ∀ s ∈ Icc 0 t, 0 ≤ b s) (hx : x ∈ Icc 0 L) :
    0 ≤ transport K w b t x := by
  rw [transport_eq]
  split_ifs with hxt
  · exact mul_nonneg (hb _ ⟨by linarith, by linarith [hx.1]⟩) (exp_pos _).le
  · exact mul_nonneg (hw _ ⟨by linarith [not_lt.1 hxt], by linarith [hx.2]⟩)
      (div_pos (exp_pos _) (exp_pos _)).le

private theorem transport_lincomb (K : Hazard) (w v b c : ℝ → ℝ) (a e t x : ℝ) :
    transport K (fun y => a * w y + e * v y) (fun s => a * b s + e * c s) t x =
      a * transport K w b t x + e * transport K v c t x := by
  simp only [transport_eq]
  split_ifs <;> ring

-- Restarting at time `T ≥ 0` from the density reached then gives the same densities.
private theorem transport_restart (K : Hazard) (w b : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (t x : ℝ) :
    transport K (transport K w b T) (fun s => b (T + s)) t x = transport K w b (T + t) x := by
  have hπ : ∀ y, survival K.rate y ≠ 0 := fun y => (exp_pos _).ne'
  simp only [transport_eq]
  by_cases h1 : x < t
  · simp only [h1, ite_true, show x < T + t by linarith]
    rw [show T + t - x = T + (t - x) by ring]
  · simp only [h1, ite_false]
    by_cases h2 : x - t < T
    · simp only [h2, ite_true, show x < T + t by linarith]
      rw [show T - (x - t) = T + t - x by ring]
      field_simp [hπ]
    · simp only [h2, ite_false, show ¬x < T + t by linarith]
      rw [show x - t - T = x - (T + t) by ring]
      field_simp [hπ]

-- Along the exponential profile, the density at time `t` is `e^{rt}` times the profile.
private theorem transport_profile (K : Hazard) (c r t x : ℝ) :
    transport K (fun y => c * profile K r y) (fun s => c * exp (r * s)) t x =
      exp (r * t) * (c * profile K r x) := by
  have hπ : ∀ y, survival K.rate y ≠ 0 := fun y => (exp_pos _).ne'
  simp only [transport_eq, profile_eq]
  split_ifs
  · rw [show exp (r * (t - x)) = exp (r * t) * exp (-(r * x)) by rw [← exp_add]; ring_nf]
    ring
  · rw [show exp (-(r * (x - t))) = exp (r * t) * exp (-(r * x)) by rw [← exp_add]; ring_nf]
    field_simp [hπ]

private theorem transport_profile_one (K : Hazard) (r t x : ℝ) :
    transport K (profile K r) (fun s => exp (r * s)) t x = exp (r * t) * profile K r x := by
  simpa using transport_profile K 1 r t x

/-! ### Solutions -/

variable {p : Params}

-- The integrands of the two boundary conditions are integrable at every time `t ≥ 0`.
private theorem IsSolution.intervalIntegrable {wE wI bE bI : ℝ → ℝ}
    (h : IsSolution p wE wI bE bI) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun x => p.ψ x * transport p.KI wI bI t x) volume 0 p.xI ∧
      IntervalIntegrable (fun x => p.KE.rate x * transport p.KE wE bE t x) volume 0 p.xE := by
  obtain ⟨hwE, hwI, hbE, hbI, ⟨Cw, hCwE, hCwI⟩, hb, -⟩ := (isSolution_iff p wE wI bE bI).1 h
  obtain ⟨Cb, hCb⟩ := hb t
  obtain ⟨Cψ, hCψ⟩ := p.bddAbove_ψ
  obtain ⟨CE, hCE⟩ := p.KE.bddAbove_rate
  have key : ∀ {K : Hazard} {f w b : ℝ → ℝ} {L Cf : ℝ}, Measurable f → (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ Cf) → Measurable w → Measurable b → 0 ≤ L → (∀ x ∈ Icc 0 L, |w x| ≤ Cw) →
      (∀ s ∈ Icc 0 t, |b s| ≤ Cb) →
      IntervalIntegrable (fun x => f x * transport K w b t x) volume 0 L := by
    intro K f w b L Cf hf hf0 hfC hw hb' hL hwC hbC
    refine (intervalIntegrable_const (c := Cf * max Cb Cw)).mono_fun
      (hf.mul (K.measurable_transport hw hb' t)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => ?_)
    rw [uIoc_of_le hL] at hx
    change ‖f x * transport K w b t x‖ ≤ ‖Cf * max Cb Cw‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x)]
    exact (mul_le_mul (hfC x) (K.abs_transport_le ht hwC hbC ⟨hx.1.le, hx.2⟩) (abs_nonneg _)
      ((hf0 x).trans (hfC x))).trans (le_abs_self _)
  exact ⟨key (K := p.KI) p.measurable_ψ p.ψ_nonneg hCψ hwI hbI p.xI_pos.le hCwI
      fun s hs => (hCb s hs).2,
    key (K := p.KE) p.KE.measurable_rate p.KE.rate_nonneg hCE hwE hbE p.xE_pos.le hCwE
      fun s hs => (hCb s hs).1⟩

-- Linear combinations of solutions are solutions.
private theorem IsSolution.lincomb {wE wI bE bI vE vI cE cI : ℝ → ℝ}
    (h : IsSolution p wE wI bE bI) (h' : IsSolution p vE vI cE cI) (a e : ℝ) :
    IsSolution p (fun x => a * wE x + e * vE x) (fun x => a * wI x + e * vI x)
      (fun s => a * bE s + e * cE s) (fun s => a * bI s + e * cI s) := by
  obtain ⟨hwE, hwI, hbE, hbI, ⟨Cw, hCwE, hCwI⟩, hb, hbd⟩ := (isSolution_iff p wE wI bE bI).1 h
  obtain ⟨hvE, hvI, hcE, hcI, ⟨Cv, hCvE, hCvI⟩, hc, hcd⟩ := (isSolution_iff p vE vI cE cI).1 h'
  have habs : ∀ u v U V : ℝ, |u| ≤ U → |v| ≤ V → |a * u + e * v| ≤ |a| * U + |e| * V :=
    fun u v U V hu hv => (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg a))
        (mul_le_mul_of_nonneg_left hv (abs_nonneg e)))
  refine (isSolution_iff _ _ _ _ _).2 ⟨(hwE.const_mul a).add (hvE.const_mul e),
    (hwI.const_mul a).add (hvI.const_mul e), (hbE.const_mul a).add (hcE.const_mul e),
    (hbI.const_mul a).add (hcI.const_mul e), ⟨|a| * Cw + |e| * Cv,
      fun x hx => habs _ _ _ _ (hCwE x hx) (hCvE x hx),
      fun x hx => habs _ _ _ _ (hCwI x hx) (hCvI x hx)⟩, fun T => ?_, fun t ht => ?_⟩
  · obtain ⟨Cb, hCb⟩ := hb T
    obtain ⟨Cc, hCc⟩ := hc T
    exact ⟨|a| * Cb + |e| * Cc, fun s hs => ⟨habs _ _ _ _ (hCb s hs).1 (hCc s hs).1,
      habs _ _ _ _ (hCb s hs).2 (hCc s hs).2⟩⟩
  obtain ⟨i1, i2⟩ := h.intervalIntegrable ht
  obtain ⟨j1, j2⟩ := h'.intervalIntegrable ht
  obtain ⟨e1, e2⟩ := hbd t ht
  obtain ⟨f1, f2⟩ := hcd t ht
  simp only [transport_lincomb]
  constructor
  · rw [show (fun x => p.ψ x * (a * transport p.KI wI bI t x + e * transport p.KI vI cI t x)) =
        fun x => a * (p.ψ x * transport p.KI wI bI t x) + e * (p.ψ x * transport p.KI vI cI t x)
        from funext fun x => by ring,
      intervalIntegral.integral_add (i1.const_mul a) (j1.const_mul e),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e1, f1]
    ring
  · rw [show (fun x => p.KE.rate x * (a * transport p.KE wE bE t x +
          e * transport p.KE vE cE t x)) =
        fun x => a * (p.KE.rate x * transport p.KE wE bE t x) +
          e * (p.KE.rate x * transport p.KE vE cE t x)
        from funext fun x => by ring,
      intervalIntegral.integral_add (i2.const_mul a) (j2.const_mul e),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e2, f2]
    ring

-- Restarting a solution at time `T ≥ 0` gives a solution.
private theorem IsSolution.restart {wE wI bE bI : ℝ → ℝ} (h : IsSolution p wE wI bE bI)
    {T : ℝ} (hT : 0 ≤ T) :
    IsSolution p (transport p.KE wE bE T) (transport p.KI wI bI T) (fun s => bE (T + s))
      (fun s => bI (T + s)) := by
  obtain ⟨hwE, hwI, hbE, hbI, ⟨Cw, hCwE, hCwI⟩, hb, hbd⟩ := (isSolution_iff p wE wI bE bI).1 h
  obtain ⟨Cb, hCb⟩ := hb T
  refine (isSolution_iff _ _ _ _ _).2 ⟨p.KE.measurable_transport hwE hbE T,
    p.KI.measurable_transport hwI hbI T, hbE.comp (measurable_const_add T),
    hbI.comp (measurable_const_add T), ⟨max Cb Cw,
      fun x hx => p.KE.abs_transport_le hT hCwE (fun s hs => (hCb s hs).1) hx,
      fun x hx => p.KI.abs_transport_le hT hCwI (fun s hs => (hCb s hs).2) hx⟩,
    fun T' => ?_, fun t ht => ?_⟩
  · obtain ⟨C, hC⟩ := hb (T + T')
    exact ⟨C, fun s hs => hC (T + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · simp only [transport_restart _ _ _ hT]
    exact hbd (T + t) (by linarith)

-- The integral of `x ↦ e^{ω(s - x)}` over `[0, L]` is at most `e^{ωs}/ω`, by main's
-- `ScalarCalculus.integral_expDecay`.
private theorem integral_exp_sub_le {ω : ℝ} (hω : 0 < ω) (s L : ℝ) :
    ∫ x in (0 : ℝ)..L, exp (ω * (s - x)) ≤ exp (ω * s) / ω := by
  rw [show (fun x => exp (ω * (s - x))) = fun x => exp (ω * s) * exp (-ω * x) from
      funext fun x => by rw [← exp_add]; ring_nf,
    intervalIntegral.integral_const_mul, ScalarCalculus.integral_expDecay hω L]
  have h1 : (1 - exp (-ω * L)) / ω ≤ 1 / ω :=
    div_le_div_of_nonneg_right (by linarith [exp_pos (-ω * L)]) hω.le
  calc exp (ω * s) * ((1 - exp (-ω * L)) / ω) ≤ exp (ω * s) * (1 / ω) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = exp (ω * s) / ω := by ring

-- Solutions with nonnegative initial densities have nonnegative inflows: their negative parts
-- are bounded by `A 2⁻ᵏ e^{ωs}` for every `k`.
private theorem IsSolution.inflow_nonneg {wE wI bE bI : ℝ → ℝ} (h : IsSolution p wE wI bE bI)
    (hwE : ∀ x ∈ Icc 0 p.xE, 0 ≤ wE x) (hwI : ∀ x ∈ Icc 0 p.xI, 0 ≤ wI x) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ bE t ∧ 0 ≤ bI t := by
  obtain ⟨-, -, -, -, -, hb, hbd⟩ := (isSolution_iff p wE wI bE bI).1 h
  obtain ⟨A, hA⟩ := hb t
  obtain ⟨CE, hCE⟩ := p.KE.bddAbove_rate
  obtain ⟨Cψ, hCψ⟩ := p.bddAbove_ψ
  have hCE0 : 0 ≤ CE := (p.KE.rate_nonneg 0).trans (hCE 0)
  have hCψ0 : 0 ≤ Cψ := (p.ψ_nonneg 0).trans (hCψ 0)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 ⟨le_rfl, ht⟩).1
  have hμ := p.μ_pos
  have hxE := p.xE_pos
  set ω : ℝ := 6 * (p.μ * Cψ + CE) + 2 / p.xE + 1 with hω_def
  have hω : 0 < ω := by positivity
  have hq1 : p.μ * Cψ / ω ≤ 1 / 2 := by
    rw [div_le_iff₀ hω]
    nlinarith [mul_nonneg hμ.le hCψ0, div_pos two_pos hxE]
  have hq2 : CE / ω + exp (-(ω * p.xE)) ≤ 1 / 2 := by
    have h1 : CE / ω ≤ 1 / 6 := by
      rw [div_le_iff₀ hω]
      nlinarith [mul_nonneg hμ.le hCψ0, div_pos two_pos hxE]
    have h2 : 2 ≤ ω * p.xE := by
      have : 2 / p.xE * p.xE = 2 := div_mul_cancel₀ 2 hxE.ne'
      nlinarith [mul_nonneg (add_nonneg (mul_nonneg hμ.le hCψ0) hCE0) hxE.le]
    have h3 : exp (-(ω * p.xE)) ≤ 1 / 3 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (ω * p.xE)]
    linarith
  have key : ∀ k : ℕ, ∀ s ∈ Icc 0 t, -bE s ≤ A * (1 / 2) ^ k * exp (ω * s) ∧
      -bI s ≤ A * (1 / 2) ^ k * exp (ω * s) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have he : 1 ≤ exp (ω * s) := one_le_exp (mul_nonneg hω.le hs.1)
      have hA' := hA s hs
      constructor <;> nlinarith [neg_abs_le (bE s), neg_abs_le (bI s), hA'.1, hA'.2]
    | succ k ih =>
      intro s hs
      set D := A * (1 / 2) ^ k with hD
      have hD0 : 0 ≤ D := by positivity
      obtain ⟨e1, e2⟩ := hbd s hs.1
      obtain ⟨i1, i2⟩ := h.intervalIntegrable hs.1
      -- On `[0, L]` the integrand is at least `-C D e^{ω(s - x)}`, by the bound at `s - x`.
      have low : ∀ {K : Hazard} {f w b : ℝ → ℝ} {L Cf : ℝ}, (∀ x, 0 ≤ f x) →
          (∀ x, f x ≤ Cf) → (∀ x ∈ Icc 0 L, 0 ≤ w x) →
          (∀ u ∈ Icc 0 t, -b u ≤ D * exp (ω * u)) → ∀ x ∈ Icc 0 L,
          -(Cf * (D * exp (ω * (s - x)))) ≤ f x * transport K w b s x := by
        intro K f w b L Cf hf0 hfC hw hbu x hx
        have hE : 0 ≤ D * exp (ω * (s - x)) := mul_nonneg hD0 (exp_pos _).le
        rw [transport_eq]
        split_ifs with hxs
        · have hbx := hbu (s - x) ⟨by linarith, by linarith [hx.1, hs.2]⟩
          have hπ0 : 0 < survival K.rate x := exp_pos _
          have hπ1 := K.continuous_antitone_survival.2.2 x hx.1
          have hbπ : -(D * exp (ω * (s - x))) ≤ b (s - x) * survival K.rate x := by
            have h1 := mul_le_mul_of_nonneg_right (show -(D * exp (ω * (s - x))) ≤ b (s - x) by
              linarith) hπ0.le
            have h2 : D * exp (ω * (s - x)) * survival K.rate x ≤ D * exp (ω * (s - x)) :=
              mul_le_of_le_one_right hE hπ1
            linarith [neg_mul (D * exp (ω * (s - x))) (survival K.rate x)]
          calc -(Cf * (D * exp (ω * (s - x)))) ≤ -(f x * (D * exp (ω * (s - x)))) :=
                neg_le_neg (mul_le_mul_of_nonneg_right (hfC x) hE)
            _ = f x * -(D * exp (ω * (s - x))) := by ring
            _ ≤ f x * (b (s - x) * survival K.rate x) := mul_le_mul_of_nonneg_left hbπ (hf0 x)
        · have hCf : 0 ≤ Cf := (hf0 0).trans (hfC 0)
          exact (neg_nonpos.2 (mul_nonneg hCf hE)).trans (mul_nonneg (hf0 x) (mul_nonneg
            (hw _ ⟨by linarith [not_lt.1 hxs], by linarith [hx.2, hs.1]⟩)
            (div_pos (exp_pos _) (exp_pos _)).le))
      -- Integrating that bound.
      have intlow : ∀ {K : Hazard} {f w b : ℝ → ℝ} {L Cf : ℝ}, (∀ x, 0 ≤ f x) →
          (∀ x, f x ≤ Cf) → (∀ x ∈ Icc 0 L, 0 ≤ w x) →
          (∀ u ∈ Icc 0 t, -b u ≤ D * exp (ω * u)) → 0 ≤ L →
          IntervalIntegrable (fun x => f x * transport K w b s x) volume 0 L →
          -(Cf * D * (exp (ω * s) / ω)) ≤ ∫ x in (0 : ℝ)..L, f x * transport K w b s x := by
        intro K f w b L Cf hf0 hfC hw hbu hL hint
        have hCf : 0 ≤ Cf := (hf0 0).trans (hfC 0)
        have hmono := intervalIntegral.integral_mono_on
          (f := fun x => -(Cf * (D * exp (ω * (s - x))))) hL
          (Continuous.intervalIntegrable (by fun_prop) 0 L) hint (low hf0 hfC hw hbu)
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hmono
        have hle := integral_exp_sub_le hω s L
        have : Cf * (D * ∫ x in (0 : ℝ)..L, exp (ω * (s - x))) ≤ Cf * D * (exp (ω * s) / ω) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hle (mul_nonneg hCf hD0)
        linarith
      have hI := intlow (K := p.KI) p.ψ_nonneg hCψ hwI (fun u hu => (ih u hu).2)
        p.xI_pos.le i1
      have hE := intlow (K := p.KE) p.KE.rate_nonneg hCE hwE (fun u hu => (ih u hu).1)
        p.xE_pos.le i2
      have hlast : -(D * exp (ω * (s - p.xE))) ≤ transport p.KE wE bE s p.xE := by
        have := low (K := p.KE) (f := fun _ => (1 : ℝ)) (Cf := 1) (fun _ => zero_le_one)
          (fun _ => le_rfl) hwE (fun u hu => (ih u hu).1) p.xE ⟨hxE.le, le_rfl⟩
        simpa using this
      have hes : exp (ω * (s - p.xE)) = exp (ω * s) * exp (-(ω * p.xE)) := by
        rw [← exp_add]
        ring_nf
      have hpow : A * (1 / 2) ^ (k + 1) * exp (ω * s) = 1 / 2 * (D * exp (ω * s)) := by
        rw [hD, pow_succ]
        ring
      have hEs : 0 ≤ D * exp (ω * s) := mul_nonneg hD0 (exp_pos _).le
      rw [hpow]
      constructor
      · rw [e1]
        have h1 : p.μ * -(Cψ * D * (exp (ω * s) / ω)) ≤
            p.μ * ∫ x in (0 : ℝ)..p.xI, p.ψ x * transport p.KI wI bI s x :=
          mul_le_mul_of_nonneg_left hI hμ.le
        have h1' : p.μ * -(Cψ * D * (exp (ω * s) / ω)) =
            -(p.μ * Cψ / ω * (D * exp (ω * s))) := by
          field_simp
        have h3 := mul_le_mul_of_nonneg_right hq1 hEs
        linarith
      · rw [e2]
        rw [hes] at hlast
        have h2 : CE * D * (exp (ω * s) / ω) = CE / ω * (D * exp (ω * s)) := by field_simp
        have h4 : D * (exp (ω * s) * exp (-(ω * p.xE))) =
            exp (-(ω * p.xE)) * (D * exp (ω * s)) := by ring
        have h3 := mul_le_mul_of_nonneg_right hq2 hEs
        rw [add_mul] at h3
        linarith
  have hlim : ∀ u : ℝ, (∀ k : ℕ, u ≤ A * (1 / 2) ^ k * exp (ω * t)) → u ≤ 0 := by
    intro u hu
    have h0 : Tendsto (fun k : ℕ => A * (1 / 2) ^ k * exp (ω * t)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul A).mul_const (exp (ω * t))
    exact ge_of_tendsto' h0 hu
  exact ⟨by linarith [hlim _ fun k => (key k t ⟨ht, le_rfl⟩).1],
    by linarith [hlim _ fun k => (key k t ⟨ht, le_rfl⟩).2]⟩

-- The densities of a solution with nonnegative initial densities stay nonnegative.
private theorem IsSolution.transport_nonneg {wE wI bE bI : ℝ → ℝ} (h : IsSolution p wE wI bE bI)
    (hwE : ∀ x ∈ Icc 0 p.xE, 0 ≤ wE x) (hwI : ∀ x ∈ Icc 0 p.xI, 0 ≤ wI x) {t : ℝ}
    (ht : 0 ≤ t) : (∀ x ∈ Icc 0 p.xE, 0 ≤ transport p.KE wE bE t x) ∧
      ∀ x ∈ Icc 0 p.xI, 0 ≤ transport p.KI wI bI t x :=
  ⟨fun _ hx => TransportSEIR.transport_nonneg ht hwE
      (fun _ hs => (h.inflow_nonneg hwE hwI hs.1).1) hx,
    fun _ hx => TransportSEIR.transport_nonneg ht hwI
      (fun _ hs => (h.inflow_nonneg hwE hwI hs.1).2) hx⟩

-- At a root of the growth equation, the exponential profiles grow like `e^{rt}`.
private theorem isSolution_profile {r : ℝ}
    (hr : p.μ * infectiousLaplace p r * exposureLaplace p r = 1) :
    IsSolution p (fun x => p.μ * infectiousLaplace p r * profile p.KE r x) (profile p.KI r)
      (fun s => p.μ * infectiousLaplace p r * exp (r * s)) (fun s => exp (r * s)) := by
  set c := p.μ * infectiousLaplace p r with hc
  have hE := p.KE.continuous_profile r
  have hI := p.KI.continuous_profile r
  have hexp : Continuous fun s => exp (r * s) := (continuous_const.mul continuous_id).rexp
  refine (isSolution_iff _ _ _ _ _).2 ⟨(continuous_const.mul hE).measurable, hI.measurable,
    (continuous_const.mul hexp).measurable, hexp.measurable, ?_, fun T => ?_,
    fun t _ => ⟨?_, ?_⟩⟩
  · obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_const.mul hE).continuousOn (s := Icc 0 p.xE)
    obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hI.continuousOn
      (s := Icc 0 p.xI)
    exact ⟨max C1 C2, fun x hx => (hC1 x hx).trans (le_max_left _ _),
      fun x hx => (hC2 x hx).trans (le_max_right _ _)⟩
  · obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_const.mul hexp).continuousOn (s := Icc 0 T)
    obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp.continuousOn
      (s := Icc 0 T)
    exact ⟨max C1 C2, fun s hs => ⟨(hC1 s hs).trans (le_max_left _ _),
      (hC2 s hs).trans (le_max_right _ _)⟩⟩
  · rw [show (fun x => p.ψ x * transport p.KI (profile p.KI r) (fun s => exp (r * s)) t x) =
        fun x => exp (r * t) * (p.ψ x * profile p.KI r x) from funext fun x => by
          rw [transport_profile_one]
          ring,
      intervalIntegral.integral_const_mul, ← infectiousLaplace_eq]
    ring
  · have hG := hr
    rw [exposureLaplace_eq] at hG
    rw [show (fun x => p.KE.rate x * transport p.KE (fun y => c * profile p.KE r y)
        (fun s => c * exp (r * s)) t x) =
        fun x => exp (r * t) * c * (p.KE.rate x * profile p.KE r x) from funext fun x => by
          rw [transport_profile]
          ring,
      intervalIntegral.integral_const_mul, transport_profile]
    linear_combination (-exp (r * t)) * hG

-- A nonzero solution growing like `e^{r' t}` has `r'` equal to the growth rate and is a
-- multiple of the exponential profiles.
private theorem eigen_unique {r' : ℝ} {mE mI bE bI : ℝ → ℝ} (h : IsSolution p mE mI bE bI)
    (hne : (∃ x ∈ Icc 0 p.xE, mE x ≠ 0) ∨ ∃ x ∈ Icc 0 p.xI, mI x ≠ 0)
    (hexp : ∀ t, 0 ≤ t → (∀ x ∈ Icc 0 p.xE, transport p.KE mE bE t x = exp (r' * t) * mE x) ∧
      ∀ x ∈ Icc 0 p.xI, transport p.KI mI bI t x = exp (r' * t) * mI x) :
    r' = growthRate p ∧ ∃ c : ℝ,
      (∀ x ∈ Icc 0 p.xE, mE x = c * (p.μ * infectiousLaplace p (growthRate p) *
        profile p.KE (growthRate p) x)) ∧
      ∀ x ∈ Icc 0 p.xI, mI x = c * profile p.KI (growthRate p) x := by
  obtain ⟨-, -, -, -, -, -, hbd⟩ := (isSolution_iff p mE mI bE bI).1 h
  set cE := p.μ * ∫ x in (0 : ℝ)..p.xI, p.ψ x * mI x
  set cI := (∫ x in (0 : ℝ)..p.xE, p.KE.rate x * mE x) + mE p.xE
  have hbE : ∀ t, 0 ≤ t → bE t = cE * exp (r' * t) := by
    intro t ht
    rw [(hbd t ht).1, intervalIntegral.integral_congr (g := fun x => exp (r' * t) * (p.ψ x * mI x))
      fun x hx => by
        rw [uIcc_of_le p.xI_pos.le] at hx
        simp only [(hexp t ht).2 x hx]
        ring, intervalIntegral.integral_const_mul]
    ring
  have hbI : ∀ t, 0 ≤ t → bI t = cI * exp (r' * t) := by
    intro t ht
    rw [(hbd t ht).2, intervalIntegral.integral_congr
      (g := fun x => exp (r' * t) * (p.KE.rate x * mE x))
      fun x hx => by
        rw [uIcc_of_le p.xE_pos.le] at hx
        simp only [(hexp t ht).1 x hx]
        ring, intervalIntegral.integral_const_mul, (hexp t ht).1 p.xE ⟨p.xE_pos.le, le_rfl⟩]
    ring
  -- At time `x + 1` the density at `x` has come in at time `1`.
  have hshape : ∀ {K : Hazard} {m b : ℝ → ℝ} {c : ℝ}, (∀ t, 0 ≤ t → b t = c * exp (r' * t)) →
      ∀ x, 0 ≤ x → transport K m b (x + 1) x = exp (r' * (x + 1)) * m x →
        m x = c * profile K r' x := by
    intro K m b c hb x hx hm
    rw [transport_eq] at hm
    simp only [show x < x + 1 by linarith, ite_true, show x + 1 - x = 1 by ring,
      hb 1 zero_le_one] at hm
    rw [profile_eq]
    have h1 : exp (r' * (x + 1)) = exp (r' * x) * exp (r' * 1) := by
      rw [← exp_add]
      ring_nf
    have h2 : exp (-(r' * x)) * exp (r' * x) = 1 := by
      rw [← exp_add]
      simp
    rw [h1] at hm
    have h3 : exp (r' * x) * m x = c * survival K.rate x :=
      mul_right_cancel₀ (exp_pos (r' * 1)).ne' (by linear_combination -hm)
    calc m x = exp (-(r' * x)) * exp (r' * x) * m x := by rw [h2, one_mul]
      _ = c * (exp (-(r' * x)) * survival K.rate x) := by rw [mul_assoc, h3]; ring
  have hmE : ∀ x ∈ Icc 0 p.xE, mE x = cE * profile p.KE r' x := fun x hx =>
    hshape hbE x hx.1 ((hexp (x + 1) (by linarith [hx.1])).1 x hx)
  have hmI : ∀ x ∈ Icc 0 p.xI, mI x = cI * profile p.KI r' x := fun x hx =>
    hshape hbI x hx.1 ((hexp (x + 1) (by linarith [hx.1])).2 x hx)
  have hcE : cE = p.μ * cI * infectiousLaplace p r' := by
    simp only [cE]
    rw [intervalIntegral.integral_congr (g := fun x => cI * (p.ψ x * profile p.KI r' x))
      fun x hx => by
        rw [uIcc_of_le p.xI_pos.le] at hx
        simp only [hmI x hx]
        ring, intervalIntegral.integral_const_mul, ← infectiousLaplace_eq]
    ring
  have hcI : cI = cE * exposureLaplace p r' := by
    simp only [cI]
    rw [intervalIntegral.integral_congr (g := fun x => cE * (p.KE.rate x * profile p.KE r' x))
      fun x hx => by
        rw [uIcc_of_le p.xE_pos.le] at hx
        simp only [hmE x hx]
        ring, intervalIntegral.integral_const_mul, hmE p.xE ⟨p.xE_pos.le, le_rfl⟩,
      exposureLaplace_eq]
    ring
  have hcE0 : cE ≠ 0 := by
    intro h0
    have hcI0 : cI = 0 := by rw [hcI, h0, zero_mul]
    rcases hne with ⟨x, hx, hm⟩ | ⟨x, hx, hm⟩
    · exact hm (by rw [hmE x hx, h0, zero_mul])
    · exact hm (by rw [hmI x hx, hcI0, zero_mul])
  have hroot : p.μ * infectiousLaplace p r' * exposureLaplace p r' = 1 := by
    have : cE * (p.μ * infectiousLaplace p r' * exposureLaplace p r') = cE * 1 := by
      rw [mul_one]
      conv_rhs => rw [hcE, hcI]
      ring
    exact mul_left_cancel₀ hcE0 this
  have hr := (eq_growthRate_iff p r').1 hroot
  subst hr
  refine ⟨rfl, cI, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hmE x hx, hcE]
    ring
  · exact hmI x hx

/-! ### The eigenpair, comparison and observables -/

/-- **Perron–Frobenius eigenpair, comparison and growth of observables in the transport SEIR
model.** In the linear phase of the transport SEIR model, exposed and infectious individuals have
densities $n_E(x, t)$ on $[0, x_E^*]$ and $n_I(x, t)$ on $[0, x_I^*]$ in the time $x$ since they
entered their compartment, transported by $\partial_t n + \partial_x n + K(x)\,n = 0$ with the
hazards $K_{E\to I}$ and $K_{I\to R}$ and fed by the boundary conditions
$n_E(0, t) = \mu\int_0^{x_I^*}\psi(x)\,n_I(x, t)\,dx$ and
$n_I(0, t) = \int_0^{x_E^*} K_{E\to I}(x)\,n_E(x, t)\,dx + n_E(x_E^*, t)$. Let
$G(\lambda) = \int_0^{x_E^*} K_{E\to I}(x)\,e^{-\lambda x - \int_0^x K_{E\to I}}\,dx +
e^{-\lambda x_E^* - \int_0^{x_E^*} K_{E\to I}}$ and
$\Psi(\lambda) = \int_0^{x_I^*}\psi(x)\,e^{-\lambda x - \int_0^x K_{I\to R}}\,dx$. Then:

1. the equation $\mu\,\Psi(\lambda)\,G(\lambda) = 1$ has exactly one real root $\lambda$; the
   profiles $\bar n_E(x) = \mu\Psi(\lambda)\,e^{-\lambda x - \int_0^x K_{E\to I}}$ and
   $\bar n_I(x) = e^{-\lambda x - \int_0^x K_{I\to R}}$ are continuous and positive, and the
   solution with initial densities $\bar n$ and inflows $\bar n_E(0)e^{\lambda t}$ and
   $\bar n_I(0)e^{\lambda t}$ has the densities $e^{\lambda t}\bar n$ at every time $t \ge 0$; if
   a solution with initial densities $m$, not zero everywhere on the two intervals, has the
   densities $e^{\lambda' t} m$ at every time $t \ge 0$ for a real $\lambda'$, then
   $\lambda' = \lambda$ and $m$ is a multiple of $\bar n$;
2. for $\alpha > 0$ and $\beta > 0$, a solution with initial densities $w$ such that
   $\alpha\bar n \le w \le \beta\bar n$ on the two intervals has densities between
   $\alpha e^{\lambda t}\bar n$ and $\beta e^{\lambda t}\bar n$ on the two intervals at every time
   $t \ge 0$;
3. for $\alpha > 0$ and $\beta > 0$ and a solution whose densities at a time $T \ge 0$ lie
   between $\alpha\bar n$ and $\beta\bar n$ on the two intervals, and for every finite nonzero
   measure $\kappa$ carried by
   $[0, x_I^*]$, the observable $Y_\kappa(t) = \int n_I(x, t)\,d\kappa(x)$ has
   $|\log Y_\kappa(t) - \lambda t|$ bounded for $t \ge T$, so that
   $\frac1t \log Y_\kappa(t) \to \lambda$ as $t \to \infty$.

Solutions are taken along characteristics, with initial densities measurable and bounded on the
two intervals and inflows measurable and bounded on every bounded time interval; the states
$S_t w$ of the page are read as the densities at time $t$ of such solutions.
This reading, the finite measures $\kappa$, the bound on $[T, \infty)$, and initial densities
not zero everywhere for the uniqueness of the eigenpair, are the readings introduced here.

Source: as stated on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
theorem perronFrobenius_comparison_logRate (p : Params) :
    let r := growthRate p
    let nE := fun x => p.μ * infectiousLaplace p r * profile p.KE r x
    let nI := profile p.KI r
    ((p.μ * infectiousLaplace p r * exposureLaplace p r = 1 ∧
        ∀ r' : ℝ, p.μ * infectiousLaplace p r' * exposureLaplace p r' = 1 → r' = r) ∧
      (ContinuousOn nE (Icc 0 p.xE) ∧ ContinuousOn nI (Icc 0 p.xI) ∧
        (∀ x ∈ Icc 0 p.xE, 0 < nE x) ∧ ∀ x ∈ Icc 0 p.xI, 0 < nI x) ∧
      IsSolution p nE nI (fun s => nE 0 * exp (r * s)) (fun s => nI 0 * exp (r * s)) ∧
      (∀ t, 0 ≤ t →
        (∀ x ∈ Icc 0 p.xE,
          transport p.KE nE (fun s => nE 0 * exp (r * s)) t x = exp (r * t) * nE x) ∧
        ∀ x ∈ Icc 0 p.xI,
          transport p.KI nI (fun s => nI 0 * exp (r * s)) t x = exp (r * t) * nI x) ∧
      ∀ (r' : ℝ) (mE mI bE bI : ℝ → ℝ), IsSolution p mE mI bE bI →
        ((∃ x ∈ Icc 0 p.xE, mE x ≠ 0) ∨ ∃ x ∈ Icc 0 p.xI, mI x ≠ 0) →
        (∀ t, 0 ≤ t → (∀ x ∈ Icc 0 p.xE, transport p.KE mE bE t x = exp (r' * t) * mE x) ∧
          ∀ x ∈ Icc 0 p.xI, transport p.KI mI bI t x = exp (r' * t) * mI x) →
        r' = r ∧ ∃ c : ℝ, (∀ x ∈ Icc 0 p.xE, mE x = c * nE x) ∧
          ∀ x ∈ Icc 0 p.xI, mI x = c * nI x) ∧
    (∀ (α β : ℝ) (wE wI bE bI : ℝ → ℝ), 0 < α → 0 < β → IsSolution p wE wI bE bI →
      (∀ x ∈ Icc 0 p.xE, α * nE x ≤ wE x ∧ wE x ≤ β * nE x) →
      (∀ x ∈ Icc 0 p.xI, α * nI x ≤ wI x ∧ wI x ≤ β * nI x) →
      ∀ t, 0 ≤ t →
        (∀ x ∈ Icc 0 p.xE, α * exp (r * t) * nE x ≤ transport p.KE wE bE t x ∧
          transport p.KE wE bE t x ≤ β * exp (r * t) * nE x) ∧
        ∀ x ∈ Icc 0 p.xI, α * exp (r * t) * nI x ≤ transport p.KI wI bI t x ∧
          transport p.KI wI bI t x ≤ β * exp (r * t) * nI x) ∧
    ∀ (α β T : ℝ) (wE wI bE bI : ℝ → ℝ) (κ : Measure ℝ) [IsFiniteMeasure κ],
      0 < α → 0 < β → 0 ≤ T → IsSolution p wE wI bE bI →
      (∀ x ∈ Icc 0 p.xE, α * nE x ≤ transport p.KE wE bE T x ∧
        transport p.KE wE bE T x ≤ β * nE x) →
      (∀ x ∈ Icc 0 p.xI, α * nI x ≤ transport p.KI wI bI T x ∧
        transport p.KI wI bI T x ≤ β * nI x) →
      κ (Icc 0 p.xI)ᶜ = 0 → κ ≠ 0 →
      (∃ C, ∀ t, T ≤ t → |log (∫ x, transport p.KI wI bI t x ∂κ) - r * t| ≤ C) ∧
        Tendsto (fun t => log (∫ x, transport p.KI wI bI t x ∂κ) / t) atTop (𝓝 r) := by
  intro r nE nI
  have hroot : p.μ * infectiousLaplace p r * exposureLaplace p r = 1 :=
    (eq_growthRate_iff p r).2 rfl
  have hE := p.KE.continuous_profile r
  have hI := p.KI.continuous_profile r
  have hG : 0 < exposureLaplace p r := by
    rw [exposureLaplace_eq]
    exact add_pos_of_nonneg_of_pos (intervalIntegral.integral_nonneg p.xE_pos.le fun x _ =>
      mul_nonneg (p.KE.rate_nonneg x) (profile_pos _ _ _).le) (profile_pos _ _ _)
  have hΨ : 0 < infectiousLaplace p r := by
    by_contra hneg
    have : p.μ * infectiousLaplace p r * exposureLaplace p r ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos p.μ_pos.le (not_lt.1 hneg))
        hG.le
    linarith
  have hnE0 : nE 0 = p.μ * infectiousLaplace p r := by simp only [nE, profile_zero, mul_one]
  have hnI0 : nI 0 = 1 := profile_zero _ _
  have hsol : IsSolution p nE nI (fun s => nE 0 * exp (r * s)) (fun s => nI 0 * exp (r * s)) := by
    simp only [hnE0, hnI0, one_mul]
    exact isSolution_profile hroot
  have hstate : ∀ t, 0 ≤ t →
      (∀ x ∈ Icc 0 p.xE,
        transport p.KE nE (fun s => nE 0 * exp (r * s)) t x = exp (r * t) * nE x) ∧
      ∀ x ∈ Icc 0 p.xI,
        transport p.KI nI (fun s => nI 0 * exp (r * s)) t x = exp (r * t) * nI x := by
    intro t _
    refine ⟨fun x _ => ?_, fun x _ => ?_⟩
    · simp only [hnE0]
      exact transport_profile p.KE _ r t x
    · simp only [hnI0, one_mul]
      exact transport_profile_one p.KI r t x
  have hcomp : ∀ (α β : ℝ) (wE wI bE bI : ℝ → ℝ), 0 < α → 0 < β → IsSolution p wE wI bE bI →
      (∀ x ∈ Icc 0 p.xE, α * nE x ≤ wE x ∧ wE x ≤ β * nE x) →
      (∀ x ∈ Icc 0 p.xI, α * nI x ≤ wI x ∧ wI x ≤ β * nI x) →
      ∀ t, 0 ≤ t →
        (∀ x ∈ Icc 0 p.xE, α * exp (r * t) * nE x ≤ transport p.KE wE bE t x ∧
          transport p.KE wE bE t x ≤ β * exp (r * t) * nE x) ∧
        ∀ x ∈ Icc 0 p.xI, α * exp (r * t) * nI x ≤ transport p.KI wI bI t x ∧
          transport p.KI wI bI t x ≤ β * exp (r * t) * nI x := by
    intro α β wE wI bE bI _ _ h hwE hwI t ht
    have hlo := (h.lincomb hsol 1 (-α)).transport_nonneg
      (fun x hx => by linarith [(hwE x hx).1]) (fun x hx => by linarith [(hwI x hx).1]) ht
    have hhi := (hsol.lincomb h β (-1)).transport_nonneg
      (fun x hx => by linarith [(hwE x hx).2]) (fun x hx => by linarith [(hwI x hx).2]) ht
    obtain ⟨hsE, hsI⟩ := hstate t ht
    refine ⟨fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
    · have := hlo.1 x hx
      rw [transport_lincomb, hsE x hx] at this
      linarith
    · have := hhi.1 x hx
      rw [transport_lincomb, hsE x hx] at this
      linarith
    · have := hlo.2 x hx
      rw [transport_lincomb, hsI x hx] at this
      linarith
    · have := hhi.2 x hx
      rw [transport_lincomb, hsI x hx] at this
      linarith
  refine ⟨⟨⟨hroot, fun r' hr' => (eq_growthRate_iff p r').1 hr'⟩,
    ⟨(continuous_const.mul hE).continuousOn, hI.continuousOn,
      fun x _ => mul_pos (mul_pos p.μ_pos hΨ) (profile_pos _ _ _),
      fun x _ => profile_pos _ _ _⟩, hsol, hstate,
    fun r' mE mI bE bI h hne hexp => eigen_unique h hne hexp⟩, hcomp, ?_⟩
  intro α β T wE wI bE bI κ _ hα hβ hT h hTE hTI hκ hκ0
  have hc := hcomp α β _ _ _ _ hα hβ (h.restart hT) hTE hTI
  have hbd : ∀ t, T ≤ t → ∀ x ∈ Icc 0 p.xI,
      α * exp (r * (t - T)) * nI x ≤ transport p.KI wI bI t x ∧
        transport p.KI wI bI t x ≤ β * exp (r * (t - T)) * nI x := by
    intro t ht x hx
    have := (hc (t - T) (by linarith)).2 x hx
    rwa [transport_restart _ _ _ hT, show T + (t - T) = t by ring] at this
  obtain ⟨-, hwI, -, hbI, -⟩ := (isSolution_iff p wE wI bE bI).1 h
  have hae : ∀ᵐ x ∂κ, x ∈ Icc 0 p.xI := by
    rw [ae_iff]
    simpa only [← compl_ofPred, ofPred_mem_eq] using hκ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hI.continuousOn
    (s := Icc 0 p.xI)
  have hintn : Integrable nI κ := Integrable.of_bound hI.measurable.aestronglyMeasurable M
    (by filter_upwards [hae] with x hx using hM x hx)
  have hintY : ∀ t, T ≤ t → Integrable (transport p.KI wI bI t) κ := by
    intro t ht
    refine Integrable.of_bound (p.KI.measurable_transport hwI hbI t).aestronglyMeasurable
      (β * exp (r * (t - T)) * M) ?_
    filter_upwards [hae] with x hx
    obtain ⟨h1, h2⟩ := hbd t ht x hx
    have hpos : 0 ≤ α * exp (r * (t - T)) * nI x :=
      mul_nonneg (mul_nonneg hα.le (exp_pos _).le) (profile_pos _ _ _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos.trans h1)]
    have hMx : nI x ≤ M := (le_abs_self _).trans (hM x hx)
    exact h2.trans (mul_le_mul_of_nonneg_left hMx (mul_nonneg hβ.le (exp_pos _).le))
  set c₀ := ∫ x, nI x ∂κ with hc₀_def
  have hc₀ : 0 < c₀ := by
    rw [hc₀_def, integral_pos_iff_support_of_nonneg (fun x => (profile_pos _ _ _).le) hintn]
    have : Function.support nI = univ := by
      ext x
      simp [nI, (profile_pos p.KI r x).ne']
    rw [this, Measure.measure_univ_pos]
    exact hκ0
  have hY : ∀ t, T ≤ t → α * exp (r * (t - T)) * c₀ ≤ ∫ x, transport p.KI wI bI t x ∂κ ∧
      ∫ x, transport p.KI wI bI t x ∂κ ≤ β * exp (r * (t - T)) * c₀ := by
    intro t ht
    rw [hc₀_def, ← integral_const_mul, ← integral_const_mul]
    exact ⟨integral_mono_ae (hintn.const_mul _) (hintY t ht)
        (by filter_upwards [hae] with x hx using (hbd t ht x hx).1),
      integral_mono_ae (hintY t ht) (hintn.const_mul _)
        (by filter_upwards [hae] with x hx using (hbd t ht x hx).2)⟩
  set C := |log (α * c₀) - r * T| + |log (β * c₀) - r * T|
  have hlog : ∀ t, T ≤ t → |log (∫ x, transport p.KI wI bI t x ∂κ) - r * t| ≤ C := by
    intro t ht
    obtain ⟨h1, h2⟩ := hY t ht
    have hpos : 0 < α * exp (r * (t - T)) * c₀ := by positivity
    have hl1 := log_le_log hpos h1
    have hl2 := log_le_log (hpos.trans_le h1) h2
    have e1 : log (α * exp (r * (t - T)) * c₀) = log (α * c₀) + r * (t - T) := by
      rw [show α * exp (r * (t - T)) * c₀ = α * c₀ * exp (r * (t - T)) by ring,
        log_mul (by positivity) (exp_pos _).ne', log_exp]
    have e2 : log (β * exp (r * (t - T)) * c₀) = log (β * c₀) + r * (t - T) := by
      rw [show β * exp (r * (t - T)) * c₀ = β * c₀ * exp (r * (t - T)) by ring,
        log_mul (by positivity) (exp_pos _).ne', log_exp]
    rw [e1] at hl1
    rw [e2] at hl2
    rw [abs_le]
    constructor <;> linarith [le_abs_self (log (α * c₀) - r * T),
      neg_abs_le (log (α * c₀) - r * T), le_abs_self (log (β * c₀) - r * T),
      neg_abs_le (log (β * c₀) - r * T)]
  refine ⟨⟨C, hlog⟩, ?_⟩
  have hdiv : Tendsto (fun t => (log (∫ x, transport p.KI wI bI t x ∂κ) - r * t) / t) atTop
      (𝓝 0) := by
    have hC0 : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hC0
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with t ht ht0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
    exact div_le_div_of_nonneg_right (hlog t ht) ht0.le
  have hsum := hdiv.add (tendsto_const_nhds (x := r))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  ring

end Domains.Biology.Epidemiology.TransportSEIR
