/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Dissipation
import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Scalar updates for the go-or-grow system

Use the entropy variable to keep the migrating density strictly between zero and the cutoff.
Each of the other two updates is a quadratic with positive linear coefficient. The rationalized
root remains smooth even when the right hand side is zero.
-/

open Set Filter Topology Real
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Biology.Dynamics.Logistic

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

variable {n : ℕ} {Ω : Set (E n)} {p₀ε v₀ε : ℝ → E n → ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}

/-- Migrating density with cutoff `K` as a function of the entropy variable `q`. -/
@[expose] public noncomputable def cutoffDensity (K q : ℝ) : ℝ := K * exp q / (K + exp q)

/-- At positive cutoff `K`, the density lies strictly between zero and `K` for all `q`. -/
public lemma cutoffDensity_mem {K : ℝ} (hK : 0 < K) (q : ℝ) : cutoffDensity K q ∈ Ioo 0 K := by
  unfold cutoffDensity
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith only [sq_pos_of_pos hK]

/-- For `K > 0` the derivative of the density in the entropy variable is `m(1−m/K)`.
This is `hasDerivAt_logistic` at rate one with initial density `K/(K+1)`. -/
public lemma cutoffDensity_deriv {K : ℝ} (hK : 0 < K) (q : ℝ) :
    HasDerivAt (cutoffDensity K) (cutoffDensity K q * (1 - cutoffDensity K q / K)) q := by
  have hle : K / (K + 1) ≤ K := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hd (x : ℝ) := logistic_denom_pos (r := 1) (t := x) hK
    (show 0 < K / (K + 1) by positivity) (.inr hle)
  have he : cutoffDensity K = logistic 1 K (K / (K + 1)) := by
    funext x
    unfold cutoffDensity logistic
    have h := hd x
    rw [div_eq_div_iff (by positivity) h.ne']
    rw [one_mul]
    field_simp
    ring
  rw [he]
  simpa only [one_mul] using hasDerivAt_logistic hK.ne' (hd q).ne'

/-- The rationalized nonnegative branch for `a x² + b x = e`, intended for `a, e ≥ 0`, `b > 0`. -/
@[expose] public noncomputable def reactionRoot (a b e : ℝ) : ℝ :=
  2 * e / (b + √(b ^ 2 + 4 * a * e))

private lemma root_spec {a b e A : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (he : 0 ≤ e) (hA : 0 ≤ A)
    (h : e ≤ a * A ^ 2 + b * A) :
    let x := reactionRoot a b e
    x ∈ Icc 0 A ∧ a * x ^ 2 + b * x = e := by
  intro x
  have hx : 0 ≤ x := by unfold x reactionRoot; positivity
  have hsol : a * x ^ 2 + b * x = e := by
    let r := √(b ^ 2 + 4 * a * e)
    have hr : 0 ≤ r := sqrt_nonneg _
    have hsq : r ^ 2 = b ^ 2 + 4 * a * e := Real.sq_sqrt (by positivity)
    change a * (2 * e / (b + r)) ^ 2 + b * (2 * e / (b + r)) = e
    field_simp
    linarith only [congrArg (fun y => e * y) hsq]
  refine ⟨⟨hx, ?_⟩, hsol⟩
  by_contra! hlt
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hlt.le 2) ha
  linarith only [h, hsol, hm, mul_lt_mul_of_pos_left hlt hb]

private lemma root_smooth {a : ℝ} (ha : 0 ≤ a) {b e : X → ℝ}
    (hb : ContDiffOn ℝ 1 b S) (he : ContDiffOn ℝ 1 e S)
    (hb₀ : ∀ x ∈ S, 0 < b x) (he₀ : ∀ x ∈ S, 0 ≤ e x) :
    ContDiffOn ℝ 1 (fun x => reactionRoot a (b x) (e x)) S := by
  have hd : ContDiffOn ℝ 1 (fun x => b x ^ 2 + 4 * a * e x) S := by fun_prop
  have hs := hd.sqrt (fun x hx => by
    have := hb₀ x hx
    have := he₀ x hx
    exact (show 0 < b x ^ 2 + 4 * a * e x by positivity).ne')
  exact (contDiffOn_const.mul he).fun_div (hb.add hs) fun x hx =>
    (add_pos_of_pos_of_nonneg (hb₀ x hx) (sqrt_nonneg _)).ne'

/-- Proliferating density after a step of length `h`, with new migrating density `m`,
old proliferating density `u`, and old tissue density `w`. -/
@[expose] public noncomputable def pUpdate (P : Parameters) (h m u w : ℝ) : ℝ :=
  reactionRoot (h * P.μ) (1 - h * (P.μ * (1 - m - P.η₁ * w) - P.lam)) (u + h * P.γ * m)

/-- Tissue density after a step of length `h`, with new migrating density `m`, old proliferating
density `u`, and old tissue density `w`. -/
@[expose] public noncomputable def vUpdate (P : Parameters) (h m u w : ℝ) : ℝ :=
  reactionRoot (h * P.μv) (1 - h * (P.μv - P.α * m - P.β * u)) w

private lemma p_linear_pos (P : Parameters) {h m w : ℝ} (hh : 0 ≤ h) (hμ : h * P.μ < 1)
    (hm : 0 ≤ m) (hw : 0 ≤ w) : 0 < 1 - h * (P.μ * (1 - m - P.η₁ * w) - P.lam) := by
  apply sub_pos.mpr
  apply lt_of_le_of_lt _ hμ
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ P.lam_pos.le).trans
    (mul_le_of_le_one_right P.μ_pos.le ((sub_le_self _ (mul_nonneg P.η₁_pos.le hw)).trans
      (sub_le_self _ hm)))) hh

private lemma v_linear_pos (P : Parameters) {h m u : ℝ} (hh : 0 ≤ h) (hμ : h * P.μv < 1)
    (hm : 0 ≤ m) (hu : 0 ≤ u) : 0 < 1 - h * (P.μv - P.α * m - P.β * u) := by
  apply sub_pos.mpr
  apply lt_of_le_of_lt _ hμ
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg P.β_pos.le hu)).trans
    (sub_le_self _ (mul_nonneg P.α_pos.le hm))) hh

/-- For `h ≥ 0` with `hμ, hμv < 1`, `m ≥ 0` and old values `u, w` in the closed boxes
`[0, pBound]` and `[0, vBound]`, the updates belong to the same boxes and solve the two
implicit reaction equations with the cross variable evaluated at its old value. -/
public lemma update_spec (P : Parameters) {h m u w : ℝ} (hh : 0 ≤ h) (hμ : h * P.μ < 1)
    (hμv : h * P.μv < 1) (hm : 0 ≤ m) (hu : u ∈ Icc 0 (pBound P Ω p₀ε))
    (hw : w ∈ Icc 0 (vBound Ω v₀ε)) :
    let p := pUpdate P h m u w
    let v := vUpdate P h m u w
    p ∈ Icc 0 (pBound P Ω p₀ε) ∧ v ∈ Icc 0 (vBound Ω v₀ε) ∧
    p - u = h * (P.μ * p * (1 - (m + p) - P.η₁ * w) - P.lam * p + P.γ * m) ∧
    v - w = h * (-P.α * m * v - P.β * u * v + P.μv * v * (1 - v)) := by
  have hAp := mul_nonpos_of_nonneg_of_nonpos hh (pReaction_nonpos_at_pBound P Ω p₀ε hm hw.1)
  have hAv := mul_nonpos_of_nonneg_of_nonpos hh (vReaction_nonpos_at_vBound P Ω v₀ε hm hu.1)
  have hp := root_spec (mul_nonneg hh P.μ_pos.le) (p_linear_pos P hh hμ hm hw.1)
    (add_nonneg hu.1 (mul_nonneg (mul_nonneg hh P.γ_pos.le) hm)) (pBound_pos P Ω p₀ε).le
    (by linarith only [hu.2, hAp])
  have hv := root_spec (mul_nonneg hh P.μv_pos.le) (v_linear_pos P hh hμv hm hu.1) hw.1
    (zero_le_one.trans (one_le_vBound Ω v₀ε)) (by linarith only [hw.2, hAv])
  refine ⟨hp.1, hv.1, ?_, ?_⟩
  · unfold pUpdate
    linarith only [hp.2]
  · unfold vUpdate
    linarith only [hv.2]

/-- For `K > 0` and `h ≥ 0` with `hμ, hμv < 1`, `C¹` entropy variable `q` and nonnegative
`C¹` old values `u, w` on a subset of a real normed space give `C¹` cutoff density and
implicit reaction updates on the same set. -/
public lemma update_contDiffOn (P : Parameters) {K h : ℝ} (hK : 0 < K) (hh : 0 ≤ h)
    (hμ : h * P.μ < 1) (hμv : h * P.μv < 1) {q u w : X → ℝ} (hq : ContDiffOn ℝ 1 q S)
    (hu : ContDiffOn ℝ 1 u S) (hw : ContDiffOn ℝ 1 w S)
    (hu₀ : ∀ x ∈ S, 0 ≤ u x) (hw₀ : ∀ x ∈ S, 0 ≤ w x) :
    let m := fun x => cutoffDensity K (q x)
    ContDiffOn ℝ 1 m S ∧ ContDiffOn ℝ 1 (fun x => pUpdate P h (m x) (u x) (w x)) S ∧
    ContDiffOn ℝ 1 (fun x => vUpdate P h (m x) (u x) (w x)) S := by
  let m := fun x => cutoffDensity K (q x)
  have hm : ContDiffOn ℝ 1 m S := (contDiffOn_const.mul hq.exp).div
    (contDiffOn_const.add hq.exp) (fun x _ => (add_pos hK (exp_pos (q x))).ne')
  have hm₀ (x : X) := (cutoffDensity_mem hK (q x)).1.le
  refine ⟨hm, ?_, ?_⟩
  · apply root_smooth (mul_nonneg hh P.μ_pos.le)
    · change ContDiffOn ℝ 1 (fun x => 1 - h * (P.μ * (1 - m x - P.η₁ * w x) - P.lam)) S
      fun_prop
    · change ContDiffOn ℝ 1 (fun x => u x + h * P.γ * m x) S
      fun_prop
    · exact fun x hx => p_linear_pos P hh hμ (hm₀ x) (hw₀ x hx)
    · exact fun x hx => add_nonneg (hu₀ x hx) (mul_nonneg (mul_nonneg hh P.γ_pos.le) (hm₀ x))
  · apply root_smooth (mul_nonneg hh P.μv_pos.le)
    · change ContDiffOn ℝ 1 (fun x => 1 - h * (P.μv - P.α * m x - P.β * u x)) S
      fun_prop
    · exact hw
    · exact fun x hx => v_linear_pos P hh hμv (hm₀ x) (hu₀ x hx)
    · exact hw₀

private lemma p_derivative (P : Parameters) {h : ℝ} {m p u w : X → ℝ} {r : X}
    (hm : DifferentiableAt ℝ m r) (hp : DifferentiableAt ℝ p r) (hu : DifferentiableAt ℝ u r)
    (hw : DifferentiableAt ℝ w r) (d : X)
    (he : ∀ᶠ x in 𝓝 r, p x - u x = h * (P.μ * p x * (1 - (m x + p x) - P.η₁ * w x) -
      P.lam * p x + P.γ * m x)) :
    fderiv ℝ p r d - fderiv ℝ u r d = h * ((P.γ - P.μ * p r) * fderiv ℝ m r d +
      (P.μ * (1 - m r - 2 * p r - P.η₁ * w r) - P.lam) * fderiv ℝ p r d -
      P.μ * P.η₁ * p r * fderiv ℝ w r d) := by
  have h₁ := ((hm.hasFDerivAt.fun_add hp.hasFDerivAt).const_sub 1).fun_sub
    (hw.hasFDerivAt.const_mul P.η₁)
  have h₂ := ((((hp.hasFDerivAt.const_mul P.μ).fun_mul h₁).fun_sub
    (hp.hasFDerivAt.const_mul P.lam)).fun_add (hm.hasFDerivAt.const_mul P.γ)).const_mul h
  have h₃ := (hp.hasFDerivAt.fun_sub hu.hasFDerivAt).unique (h₂.congr_of_eventuallyEq he)
  have h₄ := congrArg (fun L : X →L[ℝ] ℝ => L d) h₃
  simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul] at h₄
  linarith only [h₄]

private lemma v_derivative (P : Parameters) {h : ℝ} {m v u w : X → ℝ} {r : X}
    (hm : DifferentiableAt ℝ m r) (hv : DifferentiableAt ℝ v r) (hu : DifferentiableAt ℝ u r)
    (hw : DifferentiableAt ℝ w r) (d : X)
    (he : ∀ᶠ x in 𝓝 r, v x - w x = h * (-P.α * m x * v x - P.β * u x * v x +
      P.μv * v x * (1 - v x))) :
    fderiv ℝ v r d - fderiv ℝ w r d = h * (-P.α * v r * fderiv ℝ m r d +
      (-P.α * m r - P.β * u r + P.μv * (1 - 2 * v r)) * fderiv ℝ v r d -
      P.β * v r * fderiv ℝ u r d) := by
  have h₁ := ((hm.hasFDerivAt.const_mul (-P.α)).fun_mul hv.hasFDerivAt).fun_sub
    ((hu.hasFDerivAt.const_mul P.β).fun_mul hv.hasFDerivAt)
  have h₂ := (h₁.fun_add ((hv.hasFDerivAt.const_mul P.μv).fun_mul
    (hv.hasFDerivAt.const_sub 1))).const_mul h
  have h₃ := (hv.hasFDerivAt.fun_sub hw.hasFDerivAt).unique (h₂.congr_of_eventuallyEq he)
  have h₄ := congrArg (fun L : X →L[ℝ] ℝ => L d) h₃
  simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul] at h₄
  linarith only [h₄]

/-- For a positive cutoff `K` and a step `h ≥ 0` with `hμ, hμv < 1`, suppose the entropy
variable `q` and the old fields `u, w` are `C¹` on `S`, with `u, w` in the closed boxes
`[0, pBound]`, `[0, vBound]`. At each interior point `r`, in any direction `d`, the derivative
of the cutoff density is the mobility times the derivative of `q`, and the updated fields
satisfy both directional identities for the discrete dissipation estimate. -/
public theorem update_derivatives (P : Parameters) {K h : ℝ} (hK : 0 < K) (hh : 0 ≤ h)
    (hμ : h * P.μ < 1) (hμv : h * P.μv < 1) {q u w : X → ℝ} (hq : ContDiffOn ℝ 1 q S)
    (hu : ContDiffOn ℝ 1 u S) (hw : ContDiffOn ℝ 1 w S)
    (hu₀ : ∀ x ∈ S, u x ∈ Icc 0 (pBound P Ω p₀ε)) (hw₀ : ∀ x ∈ S, w x ∈ Icc 0 (vBound Ω v₀ε))
    {r : X} (hr : S ∈ 𝓝 r) (d : X) :
    let m := fun x => cutoffDensity K (q x)
    let p := fun x => pUpdate P h (m x) (u x) (w x)
    let v := fun x => vUpdate P h (m x) (u x) (w x)
    let a := m r * (1 - m r / K)
    let x := fderiv ℝ q r d
    let y := fderiv ℝ p r d
    let z := fderiv ℝ v r d
    fderiv ℝ m r d = a * x ∧
    y - fderiv ℝ u r d = h * ((P.γ - P.μ * p r) * a * x +
      (P.μ * (1 - m r - 2 * p r - P.η₁ * w r) - P.lam) * y - P.μ * P.η₁ * p r * fderiv ℝ w r d) ∧
    z - fderiv ℝ w r d = h * (-P.α * v r * a * x +
      (-P.α * m r - P.β * u r + P.μv * (1 - 2 * v r)) * z - P.β * v r * fderiv ℝ u r d) := by
  intro m p v a x y z
  obtain ⟨hm, hp, hv⟩ := update_contDiffOn P hK hh hμ hμv hq hu hw (fun t ht => (hu₀ t ht).1)
    (fun t ht => (hw₀ t ht).1)
  have hd (f : X → ℝ) (hf : ContDiffOn ℝ 1 f S) :=
    (hf.differentiableOn one_ne_zero).differentiableAt hr
  have hdq := (cutoffDensity_deriv hK (q r)).comp_hasFDerivAt r (hd q hq).hasFDerivAt
  have he : fderiv ℝ m r d = a * x := by
    change fderiv ℝ (cutoffDensity K ∘ q) r d = _
    rw [hdq.fderiv]
    rfl
  have hs (t : X) (ht : t ∈ S) := update_spec P hh hμ hμv (cutoffDensity_mem hK (q t)).1.le
    (hu₀ t ht) (hw₀ t ht)
  have hy := p_derivative P (hd m hm) (hd p hp) (hd u hu) (hd w hw) d (h := h)
    (mem_of_superset hr fun t ht => (hs t ht).2.2.1)
  have hz := v_derivative P (hd m hm) (hd v hv) (hd u hu) (hd w hw) d (h := h)
    (mem_of_superset hr fun t ht => (hs t ht).2.2.2)
  rw [he, ← mul_assoc (P.γ - P.μ * p r)] at hy
  rw [he, ← mul_assoc (-P.α * v r)] at hz
  exact ⟨he, hy, hz⟩

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
