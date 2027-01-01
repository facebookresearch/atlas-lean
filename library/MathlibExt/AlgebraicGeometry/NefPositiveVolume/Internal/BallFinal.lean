/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallMongeAmpere

/-!
# The Monge-Ampère mass of the envelope on the unit ball

Let `X` be the background form and `G` the logarithmic density of a local problem on the unit ball,
and let `ψ ≥ 0` be a continuous weight supported in a smaller ball. On the smaller ball there are
smooth functions `g` arbitrarily close to the envelope with `X + d dᶜ g` positive, such that the
integral of `ψ * formDet (X + d dᶜ g)` is at most that of `ψ * exp G` plus an arbitrarily small
number (`BallProblem.envelope_final`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology Convolution

variable {n : ℕ}

private theorem ae_avg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {H : En n → V} (hmeas : AEStronglyMeasurable H) {K : ℝ} (hbd : ∀ x, ‖H x‖ ≤ K) {ρ : ℕ → ℝ}
    (hρ : ∀ j, 0 < ρ j) (hρt : Tendsto ρ atTop (𝓝 0)) :
    ∀ᵐ x : En n, Tendsto (fun j ↦ ∫ q, mollifier n (ρ j) (hρ j) q • H (x - q)) atTop (𝓝 (H x)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hbd 0)
  have hH : LocallyIntegrable H :=
    (locallyIntegrable_const K).mono hmeas (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg hK]; exact hbd x)
  let φ : ℕ → ContDiffBump (0 : En n) := fun j ↦
    ⟨ρ j / 2, ρ j, by have := hρ j; positivity, by linarith [hρ j]⟩
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := φ) (l := atTop) (K := 2) hρt (Eventually.of_forall fun j ↦ by
      change ρ j ≤ 2 * (ρ j / 2); linarith) hH

private theorem avg_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : En n → ℝ}
    {f g : En n → V} {x : En n} (h : ∀ q, p q ≠ 0 → f (x - q) = g (x - q)) :
    ∫ q, p q • f (x - q) = ∫ q, p q • g (x - q) := by
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  simp only
  by_cases hq : p q = 0
  · rw [hq, zero_smul, zero_smul]
  · rw [h q hq]

private theorem OneOne.ext_quad {A B : TwoForm n} (hA : OneOne A) (hB : OneOne B)
    (h : ∀ v, A ![v, I • v] = B ![v, I • v]) : A = B := by
  have h0 : ∀ v, (A - B) ![v, I • v] = 0 := fun v ↦ by
    rw [ContinuousAlternatingMap.sub_apply, h, sub_self]
  have h1 : ∀ u v, (A - B) ![u, I • v] = 0 := fun u v ↦ by
    have e1 := h0 (u + v)
    rw [smul_add, ContinuousAlternatingMap.vecCons_add, two_add_right, two_add_right, h0, h0] at e1
    have e2 : (A - B) ![v, I • u] = (A - B) ![u, I • v] := by
      have e3 := (hA.sub hB) v (I • u)
      rw [I_smul_I, two_neg_right, two_swap] at e3
      linarith
    linarith
  apply ContinuousAlternatingMap.ext
  intro v
  have e : v = ![v 0, I • (-(I • v 1))] := by
    funext i; fin_cases i
    · rfl
    · change v 1 = I • (-(I • v 1))
      rw [smul_neg, I_smul_I, neg_neg]
  have h2 := h1 (v 0) (-(I • v 1))
  rw [← e, ContinuousAlternatingMap.sub_apply] at h2
  linarith

theorem ddcEuclid_normSq (c : ℝ) (x z : En n) :
    ddcEuclid (fun y ↦ c * ‖y - x‖ ^ 2) z = (4 * c) • stdForm n := by
  have c1 : ContDiffAt ℝ 2 (fun y : En n ↦ ‖y - x‖ ^ 2) z :=
    ((contDiff_normSq x).of_le (by simp)).contDiffAt
  have c2 : ContDiffAt ℝ 2 (fun y : En n ↦ c * ‖y - x‖ ^ 2) z := contDiffAt_const.mul c1
  refine (ddcEuclid_oneOne c2).ext_quad (stdForm_oneOne.smul _) fun v ↦ ?_
  rw [ddcEuclid_quad c2, secondDeriv_const_mul c1, secondDeriv_const_mul c1, secondDeriv_normSq,
    secondDeriv_normSq, norm_I_smul,
    ContinuousAlternatingMap.smul_apply, stdForm_quad, smul_eq_mul]
  ring

namespace BallProblem

variable (P : BallProblem n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)

include hr0 hr1 in
private theorem envelope_ma {x₀ : En n} (hx₀ : ‖x₀‖ < r + 3 * radiusStep r)
    (hd2 : DifferentiableAt ℝ (fderiv ℝ P.envelope) x₀)
    (hpsd : Psd (P.X x₀ + formOfHessian (fderiv ℝ (fderiv ℝ P.envelope) x₀))) :
    formDet (P.X x₀ + formOfHessian (fderiv ℝ (fderiv ℝ P.envelope) x₀)) ≤ Real.exp (P.G x₀) := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  obtain ⟨-, -, hd⟩ := P.envelope_C11 hr0 hr1
  have hx₀S : x₀ ∈ Metric.ball (0 : En n) (r + 3 * radiusStep r) := by simpa using hx₀
  obtain ⟨hsym, htay⟩ := P.envelope_taylor Metric.isOpen_ball hx₀S hd hd2
  set D := fderiv ℝ P.envelope x₀ with hD
  set H := fderiv ℝ (fderiv ℝ P.envelope) x₀ with hH
  set Q := formOfHessian H with hQ
  by_contra hcon
  push Not at hcon
  have hx₀1 : ‖x₀‖ < 1 := by linarith
  have hx₀c : x₀ ∈ Metric.closedBall (0 : En n) 1 := by simpa using hx₀1.le
  have hpos : Pos (P.X x₀ + Q) := hpsd.pos_of_formDet ((Real.exp_pos _).trans hcon)
  have hq2 : ∀ y, ddcEuclid (taylorTwo x₀ (P.envelope x₀) D H) y = Q := fun y ↦ by
    rw [ddcEuclid_eq ((taylorTwo_contDiff.of_le (by simp)).contDiffAt),
      taylorTwo_hess hsym]
  have hQ1 : OneOne Q := by
    rw [← hq2 x₀]; exact ddcEuclid_oneOne ((taylorTwo_contDiff.of_le (by simp)).contDiffAt)
  -- the strict inequality persists for nearby points and slightly smaller forms
  have hopen : ∀ᶠ y : En n × ℝ in 𝓝 (x₀, 0),
      (P.X y.1 + Q - y.2 • stdForm n, P.G y.1) ∈ mongeAmpereSet n := by
    let A : En n × ℝ → TwoForm n := fun y ↦ P.X y.1 + Q - y.2 • stdForm n
    have cX : ContinuousAt (fun y : En n × ℝ ↦ P.X y.1) (x₀, 0) :=
      ContinuousAt.comp (g := P.X) (f := fun y : En n × ℝ ↦ y.1) (P.X_smooth x₀ hx₀c).continuousAt
        continuousAt_fst
    have cA : ContinuousAt A (x₀, 0) :=
      (cX.add continuousAt_const).sub (continuousAt_snd.smul continuousAt_const)
    have hA0 : A (x₀, 0) = P.X x₀ + Q := by simp [A]
    have e1 : ∀ᶠ y in 𝓝 (x₀, (0 : ℝ)), OneOne (A y) → Psd (A y) :=
      cA.eventually (by rw [hA0]; exact hpos.eventually)
    have cG : ContinuousAt (fun y : En n × ℝ ↦ P.G y.1) (x₀, 0) :=
      ContinuousAt.comp (g := P.G) (f := fun y : En n × ℝ ↦ y.1) (P.G_smooth x₀ hx₀c).continuousAt
        continuousAt_fst
    have cF : ContinuousAt (fun y ↦ formDet (A y) - Real.exp (P.G y.1)) (x₀, 0) :=
      (continuous_formDet.continuousAt.comp cA).sub (Real.continuous_exp.continuousAt.comp cG)
    have e2 : ∀ᶠ y in 𝓝 (x₀, (0 : ℝ)), 0 < formDet (A y) - Real.exp (P.G y.1) :=
      cF.eventually (lt_mem_nhds (by simp only [hA0]; linarith))
    have e3 : ∀ᶠ y : En n × ℝ in 𝓝 (x₀, (0 : ℝ)), ‖y.1‖ < 1 := by
      have : ContinuousAt (fun y : En n × ℝ ↦ ‖y.1‖) (x₀, 0) := by fun_prop
      exact this.eventually (gt_mem_nhds hx₀1)
    filter_upwards [e1, e2, e3] with y h1 h2 h3
    have h4 : OneOne (A y) := ((P.X_type y.1 (by simpa using h3.le)).add hQ1).sub
      (stdForm_oneOne.smul _)
    exact ⟨h1 h4, by linarith⟩
  obtain ⟨s₀, hs₀, hs₀b⟩ := Metric.mem_nhds_iff.mp hopen
  set δ := s₀ / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨s₁, hs₁, hs₁b⟩ := htay (δ / 4) (by positivity)
  set s := min (min s₀ s₁) (r + 3 * radiusStep r - ‖x₀‖) / 2 with hsd
  have hs0 : 0 < s := by
    have : 0 < r + 3 * radiusStep r - ‖x₀‖ := by linarith
    positivity
  have hss0 : s < s₀ := by
    have : min (min s₀ s₁) (r + 3 * radiusStep r - ‖x₀‖) ≤ s₀ :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hss1 : s < s₁ := by
    have : min (min s₀ s₁) (r + 3 * radiusStep r - ‖x₀‖) ≤ s₁ :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hss2 : ‖x₀‖ + s < r + 3 * radiusStep r := by
    have : min (min s₀ s₁) (r + 3 * radiusStep r - ‖x₀‖) ≤ r + 3 * radiusStep r - ‖x₀‖ :=
      min_le_right _ _
    linarith
  have hin : ∀ y, ‖y - x₀‖ ≤ s → ‖y‖ < r + 3 * radiusStep r := fun y hy ↦ by
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < _ := by linarith
  set ε := δ * s ^ 2 / 64 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨h, hh, hhe⟩ := P.envelope_approx_fam (r₀ := r + 3 * radiusStep r) (by positivity)
    (by linarith) hε0
  let q : En n → ℝ := fun y ↦
    taylorTwo x₀ (P.envelope x₀) D H y + (-δ) * ‖y - x₀‖ ^ 2 + δ * s ^ 2 / 4
  have cN : ContDiff ℝ ∞ fun y : En n ↦ (-δ) * ‖y - x₀‖ ^ 2 :=
    contDiff_const.mul (contDiff_normSq x₀)
  have cq : ContDiff ℝ ∞ q := (taylorTwo_contDiff.add cN).add contDiff_const
  have hqd2 : ∀ y u, secondDeriv q y u = H u u + (-δ) * (2 * ‖u‖ ^ 2) := fun y u ↦ by
    have c1 : ContDiffAt ℝ 2 (taylorTwo x₀ (P.envelope x₀) D H) y :=
      (taylorTwo_contDiff.of_le (by simp)).contDiffAt
    have c2 : ContDiffAt ℝ 2 (fun y : En n ↦ (-δ) * ‖y - x₀‖ ^ 2) y :=
      (cN.of_le (by simp)).contDiffAt
    have c3 : ContDiffAt ℝ 2 (fun y : En n ↦ ‖y - x₀‖ ^ 2) y :=
      ((contDiff_normSq x₀).of_le (by simp)).contDiffAt
    have e1 : secondDeriv q y u = _ := secondDeriv_add (c1.add c2) contDiffAt_const u
    rw [e1, secondDeriv_const, add_zero, secondDeriv_add c1 c2, secondDeriv_const_mul c3,
      secondDeriv_normSq, secondDeriv_eq, taylorTwo_hess hsym]
  have hqK : ∀ y, ‖y - x₀‖ < s → (P.X y + ddcEuclid q y, P.G y) ∈ mongeAmpereSet n := fun y hy ↦ by
    have h1 : (y, 4 * δ) ∈ Metric.ball (x₀, (0 : ℝ)) s₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · simp only; rw [dist_eq_norm]; linarith
      · simp only; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
    have h2 : (P.X y + Q - (4 * δ) • stdForm n, P.G y) ∈ mongeAmpereSet n := hs₀b h1
    have cq2 : ContDiffAt ℝ 2 q y := (cq.of_le (by simp)).contDiffAt
    have h3 : Psd (ddcEuclid q y - Q + (4 * δ) • stdForm n) := by
      refine ⟨((ddcEuclid_oneOne cq2).sub hQ1).add (stdForm_oneOne.smul _), fun u ↦ ?_⟩
      have e : (ddcEuclid q y - Q + (4 * δ) • stdForm n) ![u, I • u] =
          ddcEuclid q y ![u, I • u] - Q ![u, I • u] + 4 * δ * stdForm n ![u, I • u] := rfl
      have e2 : Q ![u, I • u] = H u u + H (I • u) (I • u) := by
        rw [← hq2 x₀, ddcEuclid_quad ((taylorTwo_contDiff.of_le (by simp)).contDiffAt),
          secondDeriv_eq, secondDeriv_eq,
          taylorTwo_hess hsym]
      rw [e, ddcEuclid_quad cq2, hqd2, hqd2, e2, stdForm_quad, norm_I_smul]
      linarith
    have h4 := mongeAmpereSet_add_psd h2 h3
    convert h4 using 2
    abel
  -- the glued competitor
  have hglue : ∀ y, ‖y - x₀‖ ≤ s → s ^ 2 / 2 ≤ ‖y - x₀‖ ^ 2 → smoothMax ε (q y) (h y) = h y := by
    intro y hy1 hy2
    refine smoothMax_eq_right hε0 ?_
    have a1 := (abs_le.mp (hs₁b y (hy1.trans_lt hss1))).1
    have a2 := hhe y (by simpa using (hin y hy1).le)
    have a3 : δ * (s ^ 2 / 2) ≤ δ * ‖y - x₀‖ ^ 2 := mul_le_mul_of_nonneg_left hy2 hδ0.le
    simp only [q]
    rw [hε] at a2 ⊢
    nlinarith
  let g : En n → ℝ := fun y ↦ if ‖y - x₀‖ < s then smoothMax ε (q y) (h y) else h y
  have hg1 : ∀ y, ‖y - x₀‖ < s → g =ᶠ[𝓝 y] fun y ↦ smoothMax ε (q y) (h y) := fun y hy ↦ by
    have : {y : En n | ‖y - x₀‖ < s} ∈ 𝓝 y :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hy
    filter_upwards [this] with z hz
    simp only [g]; rw [ite_eq_left hz]
  have hg2 : ∀ y, s ≤ ‖y - x₀‖ → g =ᶠ[𝓝 y] h := fun y hy ↦ by
    have : {y : En n | s ^ 2 / 2 < ‖y - x₀‖ ^ 2} ∈ 𝓝 y := by
      refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
      change s ^ 2 / 2 < ‖y - x₀‖ ^ 2
      nlinarith
    filter_upwards [this] with z hz
    simp only [g]
    by_cases hz2 : ‖z - x₀‖ < s
    · rw [ite_eq_left hz2]; exact hglue z hz2.le (le_of_lt hz)
    · rw [ite_eq_right hz2]
  have hgF : g ∈ LocalFamily P.X P.G P.φ := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hz2 : ‖z - x₀‖ < s
      · have hz3 : ContinuousAt (fun y ↦ smoothMax ε (q y) (h y)) z := by
          have hz4 : ‖z‖ < 1 := (hin z hz2.le).trans (by linarith)
          exact (smoothMax_contDiffAt (m := ⊤) cq.contDiffAt (hh.2.1 z (by simpa using hz4)).1
            ε).continuousAt
        exact (hz3.congr (hg1 z hz2).symm).continuousWithinAt
      · exact ((hh.1 z hz).congr_of_eventuallyEq
          ((hg2 z (not_lt.mp hz2)).filter_mono nhdsWithin_le_nhds)
          (hg2 z (not_lt.mp hz2)).self_of_nhds)
    · obtain ⟨a1, a2⟩ := hh.2.1 z hz
      by_cases hz2 : ‖z - x₀‖ < s
      · have c1 := smoothMax_contDiffAt (m := ⊤) (cq.contDiffAt (x := z)) a1 ε
        refine ⟨c1.congr_of_eventuallyEq (hg1 z hz2), ?_⟩
        rw [ddcEuclid_congr (hg1 z hz2)]
        have := mongeAmpereSet_smoothMax ((cq.of_le (by simp)).contDiffAt) (a1.of_le (by simp)) hε0
          (hqK z hz2) a2
        convert this using 2; ring
      · refine ⟨a1.congr_of_eventuallyEq (hg2 z (not_lt.mp hz2)), ?_⟩
        rw [ddcEuclid_congr (hg2 z (not_lt.mp hz2))]; exact a2
    · have hz1 : ‖z‖ = 1 := by simpa using hz
      have hz2 : ¬ ‖z - x₀‖ < s := fun h1 ↦ by
        have := hin z h1.le
        linarith
      simp only [g]; rw [ite_eq_right hz2]; exact hh.2.2 z hz
  have h1 := P.le_envelope hgF hx₀c
  have h2 : g x₀ = smoothMax ε (q x₀) (h x₀) := by
    simp only [g]; rw [ite_eq_left (by simpa using hs0)]
  have h3 := le_smoothMax_left (a := q x₀) (b := h x₀) hε0
  have h4 : q x₀ = P.envelope x₀ + δ * s ^ 2 / 4 := by simp [q, taylorTwo]
  rw [h2, h4, hε] at h1
  rw [h4, hε] at h3
  have h5 : 0 < δ * s ^ 2 := by positivity
  linarith

include hr0 hr1 in
private theorem envelope_final_aux {ψ : En n → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hψs : ∀ z, r < ‖z‖ → ψ z = 0) {ε : ℝ} (hε : 0 < ε) : ∃ ε₁, 0 < ε₁ ∧ ε₁ ≤ ε ∧
      ∃ g : En n → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, ‖z‖ ≤ r → |g z - P.envelope z| ≤ ε) ∧
      (∀ z, ‖z‖ ≤ r → Psd (P.X z + ddcEuclid g z + ε₁ • stdForm n)) ∧
      ∫ z, ψ z * formDet (P.X z + ddcEuclid g z + (2 * ε₁) • stdForm n) ≤
        (∫ z, ψ z * Real.exp (P.G z)) + ε := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  obtain ⟨L, hL, hcl⟩ := P.mollEnvelope_close hr0 hr1
  obtain ⟨K₁, ρ₁, hK₁, hρ₁, hhess⟩ := P.mollEnvelope_hess hr0 hr1
  obtain ⟨K, hLip, hdiff⟩ := P.envelope_C11 hr0 hr1
  set S := Metric.ball (0 : En n) (r + 3 * radiusStep r) with hS
  have hSo : IsOpen S := Metric.isOpen_ball
  let m := min ρ₁ (radiusStep r / 2)
  have hm : 0 < m := by positivity
  let εs : ℕ → ℝ := fun j ↦ ε / (j + 1)
  have hεs : ∀ j, 0 < εs j := fun j ↦ by positivity
  have hεs1 : ∀ j, εs j ≤ ε := fun j ↦ div_le_self hε.le (by
    have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have hεst : Tendsto εs atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h1.const_div_atTop ε
  have hpsd0 := fun j ↦ P.mollEnvelope_psd hr0 hr1 (hεs j)
  choose R2 hR2 hR2b using hpsd0
  let ρ : ℕ → ℝ := fun j ↦ min m (R2 j) / (j + 2)
  have hm2 : ∀ j, 0 < min m (R2 j) := fun j ↦ lt_min hm (hR2 j)
  have hρ : ∀ j, 0 < ρ j := fun j ↦ div_pos (hm2 j) (by positivity)
  have hρm' : ∀ j, ρ j < min m (R2 j) := fun j ↦ by
    have : (1 : ℝ) < j + 2 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
    exact div_lt_self (hm2 j) this
  have hρm : ∀ j, ρ j < m := fun j ↦ (hρm' j).trans_le (min_le_left _ _)
  have hρR : ∀ j, ρ j < R2 j := fun j ↦ (hρm' j).trans_le (min_le_right _ _)
  have hρ1 : ∀ j, ρ j < ρ₁ := fun j ↦ (hρm j).trans_le (min_le_left _ _)
  have hρ2 : ∀ j, ρ j ≤ radiusStep r / 2 := fun j ↦ (hρm j).le.trans (min_le_right _ _)
  have hρt : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun j ↦ (hρ j).le) (fun j ↦ ?_) (h1.const_div_atTop m)
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  let g : ℕ → En n → ℝ := fun j ↦ P.mollEnvelope hr0 hr1 (ρ j) (hρ j)
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := fun j ↦ P.mollEnvelope_contDiff hr0 hr1 (hρ j)
  have hg2 : ∀ j, ContDiff ℝ 2 (g j) := fun j ↦ (hg j).of_le (by simp)
  set D := fderiv ℝ P.envelope with hD
  have hDm : Measurable D := measurable_fderiv ℝ P.envelope
  -- the second derivatives of the mollifications are averages of those of the envelope
  have hecS : ∀ x ∈ S, P.cutEnvelope hr0 hr1 =ᶠ[𝓝 x] P.envelope := fun x hx ↦ by
    filter_upwards [hSo.mem_nhds hx] with y hy
    have : ‖y‖ < r + 3 * radiusStep r := by simpa [hS] using hy
    exact P.cutEnvelope_eq hr0 hr1 (by linarith)
  obtain ⟨Le, hLe⟩ := P.envelope_lip (r₀ := r + 5 * radiusStep r) (by positivity) (by linarith)
  have hecL : LipschitzOnWith Le (P.cutEnvelope hr0 hr1) S := by
    intro x hx y hy
    have hx1 : ‖x‖ ≤ r + 5 * radiusStep r := by
      have : ‖x‖ < r + 3 * radiusStep r := by simpa [hS] using hx
      linarith
    have hy1 : ‖y‖ ≤ r + 5 * radiusStep r := by
      have : ‖y‖ < r + 3 * radiusStep r := by simpa [hS] using hy
      linarith
    rw [P.cutEnvelope_eq hr0 hr1 hx1, P.cutEnvelope_eq hr0 hr1 hy1]
    exact hLe (by simpa using hx1) (by simpa using hy1)
  have hin : ∀ j x, ‖x‖ ≤ r + 2 * radiusStep r → ∀ q, mollifier n (ρ j) (hρ j) q ≠ 0 → x - q ∈ S :=
    fun j x hx q hq ↦ by
      have hq1 : ‖q‖ ≤ ρ j := by
        by_contra h; exact hq (mollifier_zero (hρ j) (not_le.mp h))
      have := hρ2 j
      have h1 : ‖x - q‖ < r + 3 * radiusStep r := (norm_sub_le _ _).trans_lt (by linarith)
      simpa [hS] using h1
  have hd1 : ∀ j x, ‖x‖ < r + 2 * radiusStep r →
      fderiv ℝ (g j) x = ∫ q, mollifier n (ρ j) (hρ j) q • D (x - q) := fun j x hx ↦ by
    have h1 := hasFDerivAt_mollify_of_lipschitz (V := ℝ) (hρ j) hecL
      (P.cutEnvelope_cont hr0 hr1).aestronglyMeasurable
      (x₀ := x) (by have := hρ2 j; linarith)
    have h2 : (fun x ↦ ∫ q, mollifier n (ρ j) (hρ j) q • P.cutEnvelope hr0 hr1 (x - q)) = g j := rfl
    rw [h2] at h1
    rw [h1.fderiv]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    simp only
    by_cases hq : mollifier n (ρ j) (hρ j) q = 0
    · rw [hq, zero_smul, zero_smul]
    · rw [(hecS _ (hin j x hx.le q hq)).fderiv_eq]
  let Hb : En n → En n →L[ℝ] En n →L[ℝ] ℝ := S.indicator (fderiv ℝ D)
  have hd2 : ∀ j x, ‖x‖ ≤ r → fderiv ℝ (fderiv ℝ (g j)) x =
      ∫ q, mollifier n (ρ j) (hρ j) q • Hb (x - q) := fun j x hx ↦ by
    have h1 := hasFDerivAt_mollify_of_lipschitz (V := En n →L[ℝ] ℝ) (hρ j) hLip
      hDm.aestronglyMeasurable (x₀ := x) (by have := hρ2 j; linarith)
    have h2 : fderiv ℝ (g j) =ᶠ[𝓝 x] fun x ↦ ∫ q, mollifier n (ρ j) (hρ j) q • D (x - q) := by
      have : {y : En n | ‖y‖ < r + 2 * radiusStep r} ∈ 𝓝 x :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by
          change ‖x‖ < r + 2 * radiusStep r; linarith)
      filter_upwards [this] with y hy using hd1 j y hy
    rw [h2.fderiv_eq, h1.fderiv]
    exact avg_congr (V := En n →L[ℝ] En n →L[ℝ] ℝ) fun q hq ↦
      (indicator_of_mem (hin j x (by linarith) q hq) _).symm
  have hbd : ∀ x, ‖Hb x‖ ≤ K := fun x ↦ by
    by_cases hx : x ∈ S
    · have h1 : Hb x = fderiv ℝ D x := indicator_of_mem hx _
      rw [h1]
      exact norm_fderiv_le_of_lipschitzOn ℝ (hSo.mem_nhds hx) hLip
    · have h1 : Hb x = 0 := indicator_of_notMem hx _
      rw [h1]
      exact (norm_zero (E := En n →L[ℝ] En n →L[ℝ] ℝ)).le.trans K.2
  have hmeas : AEStronglyMeasurable Hb :=
    ((measurable_fderiv ℝ D).indicator hSo.measurableSet).aestronglyMeasurable
  have hae := ae_avg (V := En n →L[ℝ] En n →L[ℝ] ℝ) hmeas hbd hρ hρt
  have hconv : ∀ᵐ x : En n, ‖x‖ ≤ r →
      Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (g j)) x) atTop (𝓝 (fderiv ℝ D x)) := by
    filter_upwards [hae] with x hx hxr
    have hxS : x ∈ S := by
      have : ‖x‖ < r + 3 * radiusStep r := by linarith
      simpa [hS] using this
    have h1 : Hb x = fderiv ℝ D x := indicator_of_mem hxS _
    rw [h1] at hx
    refine hx.congr fun j ↦ ?_
    rw [hd2 j x hxr]
  have hdd : ∀ᵐ x : En n, ‖x‖ ≤ r → DifferentiableAt ℝ D x := by
    filter_upwards [hLip.ae_differentiableWithinAt_of_mem] with x hx hxr
    have hxS : x ∈ S := by
      have : ‖x‖ < r + 3 * radiusStep r := by linarith
      simpa [hS] using this
    exact (hx hxS).differentiableAt (hSo.mem_nhds hxS)
  have hddc : ∀ j x, ddcEuclid (g j) x = formOfHessian (fderiv ℝ (fderiv ℝ (g j)) x) := fun j x ↦
    ddcEuclid_eq (hg2 j).contDiffAt
  let Q : En n → TwoForm n := fun x ↦ P.X x + formOfHessian (fderiv ℝ D x)
  let F : ℕ → En n → TwoForm n := fun j x ↦ P.X x + ddcEuclid (g j) x + (2 * εs j) • stdForm n
  have hlimF : ∀ᵐ x : En n, ‖x‖ ≤ r → Tendsto (fun j ↦ F j x) atTop (𝓝 (Q x)) := by
    filter_upwards [hconv] with x hx hxr
    simp only [F, hddc]
    have h1 := ((formOfHessian_continuous.tendsto _).comp (hx hxr)).const_add (P.X x)
    have h2 : Tendsto (fun j ↦ (2 * εs j) • stdForm n) atTop (𝓝 ((0 : ℝ) • stdForm n)) := by
      have h4 : Tendsto (fun j ↦ 2 * εs j) atTop (𝓝 0) := by simpa using hεst.const_mul 2
      exact h4.smul_const (stdForm n)
    have h3 := h1.add h2
    rw [zero_smul, add_zero] at h3
    exact h3
  have hpsd1 : ∀ j, ∀ x : En n, ‖x‖ ≤ r → Psd (P.X x + ddcEuclid (g j) x + εs j • stdForm n) :=
    fun j x hx ↦ hR2b j (ρ j) (hρ j) (hρR j) x (by linarith)
  have hpsdj : ∀ j, ∀ x : En n, ‖x‖ ≤ r → Psd (F j x) := fun j x hx ↦ by
    have h1 := (hpsd1 j x hx).add (stdForm_pos.psd.smul (hεs j).le)
    have h2 : F j x = P.X x + ddcEuclid (g j) x + εs j • stdForm n + εs j • stdForm n := by
      simp only [F]; module
    rw [h2]; exact h1
  have hQpsd : ∀ᵐ x : En n, ‖x‖ ≤ r → Psd (Q x) := by
    filter_upwards [hlimF] with x hx hxr
    exact isClosed_psd.mem_of_tendsto (hx hxr) (Eventually.of_forall fun j ↦ hpsdj j x hxr)
  have hQdt : ∀ᵐ x : En n, ‖x‖ ≤ r → 0 ≤ formDet (Q x) ∧ formDet (Q x) ≤ Real.exp (P.G x) := by
    filter_upwards [hQpsd, hdd] with x hx1 hx2 hxr
    refine ⟨?_, P.envelope_ma hr0 hr1 (by linarith) (hx2 hxr) (hx1 hxr)⟩
    have := (hx1 hxr).posSemidef.det_nonneg
    exact (Complex.nonneg_iff.mp this).1
  -- dominated convergence
  have hXc : ContinuousOn P.X (Metric.closedBall (0 : En n) 1) := fun z hz ↦
    (P.X_smooth z hz).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : En n) 1).exists_bound_of_continuousOn hXc
  obtain ⟨C, hC, hCb⟩ := norm_formOfHessian_le (n := n)
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : En n) r)
      fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff]
    by_contra h; exact hz (hψs z (not_le.mp h))
  have hψt : tsupport ψ ⊆ Metric.closedBall 0 r := by
    refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h; exact hz (hψs z (not_le.mp h))
  have hr1' : Metric.closedBall (0 : En n) r ⊆ Metric.closedBall 0 1 :=
    Metric.closedBall_subset_closedBall hr1.le
  set M : ℝ := n.factorial * (2 * (|B| + C * K₁ + 2 * ε * ‖stdForm n‖)) ^ n with hM
  have hbound : ∀ j x, ‖ψ x * formDet (F j x)‖ ≤ ψ x * M := fun j x ↦ by
    rw [norm_mul, Real.norm_of_nonneg (hψ0 x)]
    by_cases hx : r < ‖x‖
    · rw [hψs x hx]; simp
    push Not at hx
    refine mul_le_mul_of_nonneg_left ?_ (hψ0 x)
    rw [Real.norm_eq_abs]
    refine (abs_formDet_le _).trans ?_
    have h1 : ‖F j x‖ ≤ |B| + C * K₁ + 2 * ε * ‖stdForm n‖ := by
      refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · exact (hB x (hr1' (by simpa using hx))).trans (le_abs_self B)
      · rw [hddc]
        exact (hCb _).trans (mul_le_mul_of_nonneg_left
          (hhess (ρ j) (hρ j) (hρ1 j) x (by linarith)) hC)
      · rw [norm_smul, Real.norm_of_nonneg (by linarith [hεs j] : 0 ≤ 2 * εs j)]
        exact mul_le_mul_of_nonneg_right (by linarith [hεs1 j]) (norm_nonneg _)
    rw [hM]
    gcongr
  have hmeasj : ∀ j, AEStronglyMeasurable fun x ↦ ψ x * formDet (F j x) := fun j ↦ by
    have hc : ContinuousOn (fun x ↦ formDet (F j x)) (tsupport ψ) :=
      continuous_formDet.comp_continuousOn (((hXc.mono (hψt.trans hr1')).add
        (continuous_ddcEuclid (hg2 j)).continuousOn).add continuousOn_const)
    exact (integrable_kernel_smul (G := ℝ) hψ hψc hc).aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun j x ↦ ψ x * formDet (F j x)) (f := fun x ↦ ψ x * formDet (Q x))
    (fun x ↦ ψ x * M) hmeasj ((hψ.integrable_of_hasCompactSupport hψc).mul_const M)
    (fun j ↦ Eventually.of_forall (hbound j)) (by
      filter_upwards [hlimF] with x hx
      by_cases hxr : r < ‖x‖
      · rw [hψs x hxr]; simp
      · exact ((continuous_formDet.tendsto _).comp (hx (not_lt.mp hxr))).const_mul _)
  have hGc : ContinuousOn P.G (Metric.closedBall (0 : En n) 1) := fun z hz ↦
    (P.G_smooth z hz).continuousAt.continuousWithinAt
  have hle : ∫ x, ψ x * formDet (Q x) ≤ ∫ x, ψ x * Real.exp (P.G x) := by
    refine integral_mono_of_nonneg ?_ (integrable_kernel_smul (G := ℝ) hψ hψc
      (Real.continuous_exp.comp_continuousOn (hGc.mono (hψt.trans hr1')))) ?_
    · filter_upwards [hQdt] with x hx
      by_cases hxr : r < ‖x‖
      · rw [hψs x hxr]; simp
      · exact mul_nonneg (hψ0 x) (hx (not_lt.mp hxr)).1
    · filter_upwards [hQdt] with x hx
      by_cases hxr : r < ‖x‖
      · rw [hψs x hxr]; simp
      · exact mul_le_mul_of_nonneg_left (hx (not_lt.mp hxr)).2 (hψ0 x)
  have ev1 : ∀ᶠ j in atTop, ∫ x, ψ x * formDet (F j x) < (∫ x, ψ x * Real.exp (P.G x)) + ε :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ j in atTop, L * ρ j < ε := by
    have : Tendsto (fun j ↦ L * ρ j) atTop (𝓝 0) := by simpa using hρt.const_mul L
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨j, h1, h2⟩ := (ev1.and ev2).exists
  exact ⟨εs j, hεs j, hεs1 j, g j, hg j, fun z hz ↦ (hcl (ρ j) (hρ j)
    ((hρ2 j).trans (by linarith)) z (by linarith)).trans h2.le, hpsd1 j, h1.le⟩

include hr0 hr1 in
theorem envelope_final {ψ : En n → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hψs : ∀ z, r < ‖z‖ → ψ z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : En n → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, ‖z‖ ≤ r → |g z - P.envelope z| ≤ ε) ∧
      (∀ z, ‖z‖ ≤ r → Pos (P.X z + ddcEuclid g z)) ∧
      ∫ z, ψ z * formDet (P.X z + ddcEuclid g z) ≤ (∫ z, ψ z * Real.exp (P.G z)) + ε := by
  obtain ⟨ε₁, hε₁, hε₁', g, hg, h1, h2, h3⟩ :=
    envelope_final_aux P hr0 hr1 hψ hψ0 hψs (half_pos hε)
  have hg2 : ∀ z, ContDiffAt ℝ 2 g z := fun z ↦ (hg.of_le (by simp)).contDiffAt
  have cN : ContDiff ℝ ∞ fun y : En n ↦ (ε₁ / 2) * ‖y - 0‖ ^ 2 :=
    contDiff_const.mul (contDiff_normSq 0)
  have hdd : ∀ z, ddcEuclid (fun y ↦ g y + (ε₁ / 2) * ‖y - 0‖ ^ 2) z =
    ddcEuclid g z + (2 * ε₁) • stdForm n :=
    fun z ↦ by
      have e1 : ddcEuclid (fun y ↦ g y + (ε₁ / 2) * ‖y - 0‖ ^ 2) z = _ :=
        ddcEuclid_add (hg2 z) ((cN.of_le (by simp)).contDiffAt)
      rw [e1, ddcEuclid_normSq]
      congr 2; ring
  have hX : ∀ z, P.X z + (ddcEuclid g z + (2 * ε₁) • stdForm n) =
      P.X z + ddcEuclid g z + (2 * ε₁) • stdForm n := fun z ↦ (add_assoc _ _ _).symm
  refine ⟨fun y ↦ g y + (ε₁ / 2) * ‖y - 0‖ ^ 2, hg.add cN, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · have a1 := abs_le.mp (h1 z hz)
    have a2 : ‖z - 0‖ ^ 2 ≤ 1 := by
      rw [sub_zero]; exact pow_le_one₀ (norm_nonneg _) (hz.trans hr1.le)
    have a3 : 0 ≤ ε₁ / 2 * ‖z - 0‖ ^ 2 := by positivity
    have a4 : ε₁ / 2 * ‖z - 0‖ ^ 2 ≤ ε₁ / 2 * 1 := mul_le_mul_of_nonneg_left a2 (by positivity)
    rw [abs_le]; constructor <;> linarith
  · rw [hdd, hX]
    have e : P.X z + ddcEuclid g z + (2 * ε₁) • stdForm n =
        ε₁ • stdForm n + (P.X z + ddcEuclid g z + ε₁ • stdForm n) := by module
    rw [e]; exact (stdForm_pos.smul hε₁).add_psd (h2 z hz)
  · simp only [hdd, hX]
    linarith

end BallProblem

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
