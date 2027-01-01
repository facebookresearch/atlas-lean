/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.EpistasisPropagation
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Relative effects, control coefficients and the propagation of epistasis

The relative effects of mutations on a phenotype `g`, its first- and second-order control
coefficients, and the limit of the output epistasis for small mutation effects.
-/

@[expose] public section

namespace WantedExt.Biology.EpistasisPropagationWanted

open Finset Matrix Filter Topology

/-- The relative effect `(g (y * (1 + d)) - g y) / g y` on the phenotype `g` of changing its
argument `y` by the relative amount `d`, that is `g (y * (1 + d)) / g y - 1`. Meaningful when
`g y ≠ 0`. -/
noncomputable def relativeEffect (g : ℝ → ℝ) (y d : ℝ) : ℝ :=
  (g (y * (1 + d)) - g y) / g y

/-- The output reaction has unit enzyme level and steady flux `g y`; the other enzyme
coordinate is the input effective rate `y`. This uses the systems-biology
flux control coefficient. -/
noncomputable def firstControl (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  MathlibExt.Biology.Dynamics.SystemsBiology.fluxControl
    (fun (r : Bool) (s : Unit → ℝ) => if r then s () else 1)
    (fun e (_ : Unit) => g (e false))
    (fun r => if r then 1 else y) true false

noncomputable def secondControl (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv g) y * y ^ 2 / g y

noncomputable def affinePropagation (C H ε : ℝ) : ℝ :=
  ε / C + H / (2 * C ^ 2)

/-- The epistasis at the output `g` of two mutations with relative effects `d.1`, `d.2` on the input
`y` and the parameter `ε`. We prescribe the joint input effect as
`d.1 + d.2 + 2 * ε * d.1 * d.2`. When both input effects are nonzero, `ε` is the input epistasis
`epistasis d.1 d.2 (d.1 + d.2 + 2 * ε * d.1 * d.2)`; when one of them is zero, that coefficient is
`0` by convention, whatever `ε` is. The value is `epistasis` of `relativeEffect g y d.1`,
`relativeEffect g y d.2` and `relativeEffect g y (d.1 + d.2 + 2 * ε * d.1 * d.2)`. -/
noncomputable def outputEpistasis (g : ℝ → ℝ) (y ε : ℝ) (d : ℝ × ℝ) : ℝ :=
  epistasis (relativeEffect g y d.1) (relativeEffect g y d.2)
    (relativeEffect g y (d.1 + d.2 + 2 * ε * d.1 * d.2))

/-- A mean value estimate: if `f'` stays within `δ` of `c` on `|x| < r`, then `f u - f v` is
within `δ * |u - v|` of `(u - v) * c` for `|u|, |v| < r`. -/
private lemma abs_sub_sub_mul_le {f f' : ℝ → ℝ} {c δ r : ℝ}
    (hf : ∀ x, |x| < r → HasDerivAt f (f' x) x) (hb : ∀ x, |x| < r → |f' x - c| ≤ δ)
    {u v : ℝ} (hu : |u| < r) (hv : |v| < r) :
    |f u - f v - (u - v) * c| ≤ δ * |u - v| := by
  have hmem : ∀ {x : ℝ}, x ∈ Metric.ball (0 : ℝ) r ↔ |x| < r := by
    intro x
    simp [Metric.mem_ball]
  have key := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => f x - x * c) (f' := fun x => f' x - c)
    (fun x hx => (((hf x (hmem.1 hx)).sub ((hasDerivAt_id' x).mul_const c)).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun x hx => hb x (hmem.1 hx)) (hmem.2 hv) (hmem.2 hu)
  simp only [Real.norm_eq_abs] at key
  convert key using 2
  ring

/-- An eventual property at `0` holds on some interval `|x| < r`. -/
private lemma exists_abs_lt_of_eventually {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), P x) :
    ∃ r > 0, ∀ x, |x| < r → P x := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨r, hr, fun x hx => h (by simpa [Real.dist_eq] using hx)⟩

/-- A uniform first-order estimate near `0` for a function with a derivative continuous at `0`. -/
private lemma exists_abs_sub_sub_le {R R' : ℝ → ℝ} {C δ : ℝ}
    (hR : ∀ᶠ x in 𝓝 0, HasDerivAt R (R' x) x) (hc : ContinuousAt R' 0) (hC : R' 0 = C)
    (hδ : 0 < δ) :
    ∃ r > 0, ∀ u v, |u| < r → |v| < r → |R u - R v - (u - v) * C| ≤ δ * |u - v| := by
  have hb : ∀ᶠ x in 𝓝 (0 : ℝ), |R' x - C| < δ := by
    have := hc.eventually (Metric.ball_mem_nhds _ hδ)
    simpa [Metric.mem_ball, Real.dist_eq, hC] using this
  obtain ⟨r, hr, h⟩ := exists_abs_lt_of_eventually (hR.and hb)
  exact ⟨r, hr, fun u v hu hv =>
    abs_sub_sub_mul_le (fun x hx => (h x hx).1) (fun x hx => (h x hx).2.le) hu hv⟩

/-- A uniform second-difference estimate near `0` for a function `R` with `R 0 = 0` and a second
derivative continuous at `0`. -/
private lemma exists_abs_second_diff_le {R R' R'' : ℝ → ℝ} {H δ : ℝ} (hR0 : R 0 = 0)
    (hR : ∀ᶠ x in 𝓝 0, HasDerivAt R (R' x) x) (hR' : ∀ᶠ x in 𝓝 0, HasDerivAt R' (R'' x) x)
    (hc : ContinuousAt R'' 0) (hH : R'' 0 = H) (hδ : 0 < δ) :
    ∃ r > 0, ∀ a b, |a| < r → |b| < r →
      |R (a + b) - R a - R b - a * b * H| ≤ δ * (|a| * |b|) := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_abs_sub_sub_le hR' hc hH hδ
  obtain ⟨r₂, hr₂, h₂⟩ := exists_abs_lt_of_eventually hR
  refine ⟨min r₁ r₂ / 2, by positivity, fun a b ha hb => ?_⟩
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hsum : ∀ x, |x| < min r₁ r₂ / 2 → |x + b| < min r₁ r₂ :=
    fun x hx => lt_of_le_of_lt (abs_add_le x b) (by linarith)
  have hle : ∀ x, |x| < min r₁ r₂ / 2 → |x| < min r₁ r₂ := fun x hx => by linarith
  have key := abs_sub_sub_mul_le (f := fun x => R (x + b) - R x)
    (f' := fun x => R' (x + b) - R' x) (c := b * H) (δ := δ * |b|) (r := min r₁ r₂ / 2) (v := 0)
    (fun x hx => ((HasDerivAt.comp (x := x)
      (h₂ (x + b) (lt_of_lt_of_le (hsum x hx) (min_le_right _ _)))
      ((hasDerivAt_id' x).add_const b)).sub
      (h₂ x (lt_of_lt_of_le (hle x hx) (min_le_right _ _)))).congr_deriv (by ring))
    (fun x hx => by
      have := h₁ (x + b) x (lt_of_lt_of_le (hsum x hx) (min_le_left _ _))
        (lt_of_lt_of_le (hle x hx) (min_le_left _ _))
      simpa using this)
    ha (by rw [abs_zero]; positivity)
  simp only [zero_add, hR0, sub_zero] at key
  calc |R (a + b) - R a - R b - a * b * H| = |R (a + b) - R a - R b - a * (b * H)| := by
        ring_nf
    _ ≤ δ * |b| * |a| := key
    _ = δ * (|a| * |b|) := by ring

/-- Near `(0, 0)`, off the coordinate axes, both coordinates are small and nonzero. -/
private lemma eventually_abs_lt_of_pos {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d : ℝ × ℝ in 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0),
      |d.1| < r ∧ |d.2| < r ∧ d.1 ≠ 0 ∧ d.2 ≠ 0 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ((0, 0) : ℝ × ℝ) hr),
    self_mem_nhdsWithin] with d hd hd'
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hd
  simp only [Real.dist_eq, sub_zero] at hd
  exact ⟨hd.1, hd.2, hd'.1, hd'.2⟩

private lemma tendsto_fst_punctured :
    Tendsto Prod.fst (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝[≠] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hd => hd.1⟩

private lemma tendsto_snd_punctured :
    Tendsto Prod.snd (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝[≠] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hd => hd.2⟩

/-- The limit of the epistasis of `R d.1`, `R d.2` and `R (d.1 + d.2 + 2 * E d * d.1 * d.2)`
when `E d → ε` as `d → (0, 0)` through pairs with both coordinates nonzero. Here `R` is twice
differentiable near `0`, with `R 0 = 0`, `R' 0 > 0` and second derivative continuous at `0`. -/
private lemma epistasis_tendsto_of_hasDerivAt {R R' R'' : ℝ → ℝ} {C H : ℝ} (ε : ℝ)
    (hR0 : R 0 = 0) (hR : ∀ᶠ x in 𝓝 0, HasDerivAt R (R' x) x)
    (hR' : ∀ᶠ x in 𝓝 0, HasDerivAt R' (R'' x) x) (hc : ContinuousAt R'' 0) (hC : R' 0 = C)
    (hH : R'' 0 = H) (hCpos : 0 < C) :
    (∀ᶠ d : ℝ × ℝ in 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0), R d.1 ≠ 0 ∧ R d.2 ≠ 0) ∧
      (∀ E : (ℝ × ℝ) → ℝ,
        Tendsto E (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 ε) →
        Tendsto (fun d => epistasis (R d.1) (R d.2) (R (d.1 + d.2 + 2 * E d * d.1 * d.2)) -
            affinePropagation C H (E d)) (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 0) ∧
        Tendsto (fun d => epistasis (R d.1) (R d.2) (R (d.1 + d.2 + 2 * E d * d.1 * d.2)))
          (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 (affinePropagation C H ε))) := by
  set L := 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] ((0 : ℝ), (0 : ℝ))
  have hslope : Tendsto (fun x => R x / x) (𝓝[≠] 0) (𝓝 C) := by
    refine (hasDerivAt_iff_tendsto_slope.1 (hC ▸ hR.self_of_nhds)).congr fun x => ?_
    simp [slope_def_field, hR0]
  have hQ₁ : Tendsto (fun d : ℝ × ℝ => R d.1 / d.1) L (𝓝 C) :=
    hslope.comp tendsto_fst_punctured
  have hQ₂ : Tendsto (fun d : ℝ × ℝ => R d.2 / d.2) L (𝓝 C) :=
    hslope.comp tendsto_snd_punctured
  have hne : ∀ᶠ d in L, R d.1 ≠ 0 ∧ R d.2 ≠ 0 := by
    filter_upwards [hQ₁.eventually (eventually_ne_nhds hCpos.ne'),
      hQ₂.eventually (eventually_ne_nhds hCpos.ne')] with d h₁ h₂
    exact ⟨(div_ne_zero_iff.1 h₁).1, (div_ne_zero_iff.1 h₂).1⟩
  refine ⟨hne, fun E hE => ?_⟩
  have hM₀ : Tendsto (fun d : ℝ × ℝ => (R (d.1 + d.2) - R d.1 - R d.2) / (d.1 * d.2)) L
      (𝓝 H) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨r, hr, h⟩ := exists_abs_second_diff_le hR0 hR hR' hc hH (half_pos hδ)
    filter_upwards [eventually_abs_lt_of_pos hr] with d ⟨h₁, h₂, h₁', h₂'⟩
    rw [Real.dist_eq]
    have hpos : 0 < |d.1 * d.2| := abs_pos.2 (mul_ne_zero h₁' h₂')
    have := h d.1 d.2 h₁ h₂
    calc |(R (d.1 + d.2) - R d.1 - R d.2) / (d.1 * d.2) - H|
        = |R (d.1 + d.2) - R d.1 - R d.2 - d.1 * d.2 * H| / |d.1 * d.2| := by
          rw [← abs_div]
          congr 1
          field_simp
      _ ≤ δ / 2 := by
          rw [div_le_iff₀ hpos, abs_mul]
          linarith
      _ < δ := half_lt_self hδ
  have hR'c : ContinuousAt R' 0 := hR'.self_of_nhds.continuousAt
  have hfst : Tendsto (fun d : ℝ × ℝ => d.1) L (𝓝 0) :=
    (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun d : ℝ × ℝ => d.2) L (𝓝 0) :=
    (continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun d : ℝ × ℝ => d.1 + d.2 + 2 * E d * d.1 * d.2) L (𝓝 0) := by
    simpa using (hfst.add hsnd).add (((tendsto_const_nhds (x := (2 : ℝ))).mul hE).mul
      hfst |>.mul hsnd)
  have ht : Tendsto (fun d : ℝ × ℝ => d.1 + d.2) L (𝓝 0) := by
    simpa using hfst.add hsnd
  have hEb : ∀ᶠ d in L, |E d| < |ε| + 1 := by
    filter_upwards [hE.eventually (Metric.ball_mem_nhds ε one_pos)] with d hd
    rw [Real.dist_eq] at hd
    calc |E d| = |(E d - ε) + ε| := by ring_nf
      _ ≤ |E d - ε| + |ε| := abs_add_le _ _
      _ < |ε| + 1 := by linarith
  have hM₁ : Tendsto (fun d : ℝ × ℝ =>
      (R (d.1 + d.2 + 2 * E d * d.1 * d.2) - R (d.1 + d.2)) / (d.1 * d.2) - 2 * E d * C) L
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hK : 0 < |ε| + 1 := by positivity
    obtain ⟨r, hr, h⟩ := exists_abs_sub_sub_le hR hR'c hC
      (show 0 < δ / (4 * (|ε| + 1)) by positivity)
    filter_upwards [eventually_abs_lt_of_pos one_pos, hs.eventually (Metric.ball_mem_nhds 0 hr),
      ht.eventually (Metric.ball_mem_nhds 0 hr), hEb] with d ⟨_, _, h₁, h₂⟩ hsd htd hEd
    rw [Real.dist_eq, sub_zero] at hsd htd
    have key := h _ _ hsd htd
    have hpos : 0 < |d.1 * d.2| := abs_pos.2 (mul_ne_zero h₁ h₂)
    have hst : d.1 + d.2 + 2 * E d * d.1 * d.2 - (d.1 + d.2) = 2 * E d * (d.1 * d.2) := by ring
    rw [hst] at key
    rw [Real.dist_eq, sub_zero]
    calc |(R (d.1 + d.2 + 2 * E d * d.1 * d.2) - R (d.1 + d.2)) / (d.1 * d.2) - 2 * E d * C|
        = |R (d.1 + d.2 + 2 * E d * d.1 * d.2) - R (d.1 + d.2) -
            2 * E d * (d.1 * d.2) * C| / |d.1 * d.2| := by
          rw [← abs_div]
          congr 1
          field_simp
      _ ≤ δ / (4 * (|ε| + 1)) * |2 * E d * (d.1 * d.2)| / |d.1 * d.2| := by gcongr
      _ = δ / (4 * (|ε| + 1)) * (2 * |E d|) := by
          rw [abs_mul, abs_mul 2, abs_two, mul_div_assoc, mul_div_cancel_right₀ _ hpos.ne']
      _ ≤ δ / (4 * (|ε| + 1)) * (2 * (|ε| + 1)) := by gcongr
      _ = δ / 2 := by
          field_simp
          ring
      _ < δ := half_lt_self hδ
  have hM : Tendsto (fun d : ℝ × ℝ =>
      (R (d.1 + d.2 + 2 * E d * d.1 * d.2) - R d.1 - R d.2) / (d.1 * d.2)) L
      (𝓝 (H + (0 + 2 * ε * C))) := by
    refine (hM₀.add (hM₁.add (((tendsto_const_nhds (x := (2 : ℝ))).mul hE).mul
      tendsto_const_nhds))).congr fun d => ?_
    ring
  rw [zero_add] at hM
  have hOE : Tendsto (fun d => epistasis (R d.1) (R d.2) (R (d.1 + d.2 + 2 * E d * d.1 * d.2)))
      L (𝓝 ((H + 2 * ε * C) / (2 * C * C))) := by
    have hdiv : Tendsto (fun d : ℝ × ℝ =>
        (R (d.1 + d.2 + 2 * E d * d.1 * d.2) - R d.1 - R d.2) / (d.1 * d.2) /
          (2 * (R d.1 / d.1) * (R d.2 / d.2))) L (𝓝 ((H + 2 * ε * C) / (2 * C * C))) :=
      hM.div (((tendsto_const_nhds (x := (2 : ℝ))).mul hQ₁).mul hQ₂) (by positivity)
    refine hdiv.congr' ?_
    filter_upwards [eventually_abs_lt_of_pos one_pos, hne] with d ⟨_, _, h₁, h₂⟩ ⟨h₃, h₄⟩
    unfold epistasis
    field_simp
  have haff : affinePropagation C H ε = (H + 2 * ε * C) / (2 * C * C) := by
    unfold affinePropagation
    field_simp
    ring
  have hA : Tendsto (fun d => affinePropagation C H (E d)) L
      (𝓝 ((H + 2 * ε * C) / (2 * C * C))) := by
    rw [← haff]
    exact (hE.div_const C).add tendsto_const_nhds
  rw [haff]
  refine ⟨?_, hOE⟩
  simpa using hOE.sub hA

theorem differentiableAt_steadyFlux_controlModel (g : ℝ → ℝ) (y : ℝ)
    (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℝ
      (fun e : Bool → ℝ =>
        MathlibExt.Biology.Dynamics.SystemsBiology.steadyFlux
          (fun (r : Bool) (s : Unit → ℝ) => if r then s () else 1)
          (fun e (_ : Unit) => g (e false)) e true)
      (fun r => if r then 1 else y) := by
  change DifferentiableAt ℝ (fun e : Bool → ℝ => e true * g (e false)) _
  have h1 : DifferentiableAt ℝ (fun e : Bool → ℝ => e true) (fun r => if r then 1 else y) :=
    differentiableAt_apply true _
  have h2 : DifferentiableAt ℝ (fun e : Bool → ℝ => e false) (fun r => if r then 1 else y) :=
    differentiableAt_apply false _
  exact DifferentiableAt.mul h1 (DifferentiableAt.comp (g := g) _ hg h2)

theorem firstControl_eq (g : ℝ → ℝ) (y : ℝ) (hg : DifferentiableAt ℝ g y) :
    firstControl g y = deriv g y * y / g y := by
  set e₀ : Bool → ℝ := fun r => if r then 1 else y
  have h1 : HasFDerivAt (fun e : Bool → ℝ => e true)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true) e₀ :=
    hasFDerivAt_apply true _
  have h2 : HasFDerivAt (fun e : Bool → ℝ => e false)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) false) e₀ :=
    hasFDerivAt_apply false _
  have hF : HasFDerivAt (fun e : Bool → ℝ => e true * g (e false)) _ e₀ :=
    HasFDerivAt.mul h1 (HasFDerivAt.comp (g := g) e₀ hg.hasDerivAt.hasFDerivAt h2)
  unfold firstControl MathlibExt.Biology.Dynamics.SystemsBiology.fluxControl
  change y / (1 * g y) * fderiv ℝ (fun e : Bool → ℝ => e true * g (e false)) e₀ _ = _
  rw [hF.fderiv]
  simp [e₀]
  ring

theorem outputEpistasis_tendsto (g : ℝ → ℝ) (y : ℝ)
    (hg : ContDiffAt ℝ 2 g y) (hC : 0 < deriv g y * y / g y) (ε : ℝ) :
    (∀ᶠ d : ℝ × ℝ in 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0),
        relativeEffect g y d.1 ≠ 0 ∧ relativeEffect g y d.2 ≠ 0) ∧
      (∀ E : (ℝ × ℝ) → ℝ,
        Tendsto E (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 ε) →
        Tendsto (fun d => outputEpistasis g y (E d) d -
            affinePropagation (deriv g y * y / g y) (secondControl g y) (E d))
          (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 0) ∧
        Tendsto (fun d => outputEpistasis g y (E d) d)
          (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0))
          (𝓝 (affinePropagation (deriv g y * y / g y) (secondControl g y) ε))) := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨v, hvu, hvo, hyv⟩ := mem_nhds_iff.1 hu
  have hgv : ContDiffOn ℝ (1 + 1) g v := hgu.mono hvu
  obtain ⟨hd1, -, hc1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hvo).1 hgv
  have hc1' : ContDiffOn ℝ (0 + 1) (deriv g) v := by simpa using hc1
  obtain ⟨hd2, -, hc2⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hvo).1 hc1'
  have hcont : ContinuousAt (deriv (deriv g)) y :=
    hc2.continuousOn.continuousAt (hvo.mem_nhds hyv)
  have hlin : ∀ x : ℝ, HasDerivAt (fun x => y * (1 + x)) y x := fun x => by
    simpa using ((hasDerivAt_id' x).const_add 1).const_mul y
  have hlin0 : Tendsto (fun x : ℝ => y * (1 + x)) (𝓝 0) (𝓝 y) := by
    simpa using (hlin 0).continuousAt.tendsto
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), y * (1 + x) ∈ v := hlin0 (hvo.mem_nhds hyv)
  have hR : ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt (relativeEffect g y) (deriv g (y * (1 + x)) * y / g y) x := by
    filter_upwards [hev] with x hx
    have hgx : HasDerivAt g (deriv g (y * (1 + x))) (y * (1 + x)) :=
      (hd1.differentiableAt (hvo.mem_nhds hx)).hasDerivAt
    exact ((HasDerivAt.comp (x := x) hgx (hlin x)).sub_const (g y)).div_const (g y)
  have hR' : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (fun x => deriv g (y * (1 + x)) * y / g y)
      (deriv (deriv g) (y * (1 + x)) * y * y / g y) x := by
    filter_upwards [hev] with x hx
    have hgx : HasDerivAt (deriv g) (deriv (deriv g) (y * (1 + x))) (y * (1 + x)) :=
      (hd2.differentiableAt (hvo.mem_nhds hx)).hasDerivAt
    exact ((HasDerivAt.comp (x := x) hgx (hlin x)).mul_const y).div_const (g y)
  have hc : ContinuousAt (fun x => deriv (deriv g) (y * (1 + x)) * y * y / g y) 0 :=
    (((hcont.comp_of_eq (hlin 0).continuousAt (by simp)).mul continuousAt_const).mul
      continuousAt_const).div_const _
  exact epistasis_tendsto_of_hasDerivAt ε (by simp [relativeEffect]) hR hR' hc (by simp)
    (by simp [secondControl]; ring) hC

end WantedExt.Biology.EpistasisPropagationWanted
