/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.Complex.UnivalentImageBoundaryDistLeOne

/-!
# Univalent self-maps of the disc and quadratic Blaschke products

A holomorphic injective map `ω` of the open unit disc into itself, with `ω 0 = 0` and
`ω' 0 = α > 0`, that omits a point of modulus `r` is the composition `s ∘ ω₁` of a quadratic
Blaschke product `s z = z (a - κ z) / (1 - a κ z)`, with `a = 2 √r / (1 + r)` and `|κ| = 1`, and of
another such map `ω₁`, whose derivative `α / a` at the origin is larger. If the image of `ω` misses
a point of modulus less than `r`, it misses one of modulus exactly `r`, so the same `a` serves again
and again until the image contains the whole disc of radius `r`, and then `r ≤ α`.

## Main definitions and results

* `MathlibExt.Analysis.Complex.MilinInequality.IsUnivalentSelfMap`: these maps.
* `MathlibExt.Analysis.Complex.MilinInequality.IsUnivalentSelfMap.exists_norm_eq_notMem_image`: the
  omitted point of modulus `r`.
* `MathlibExt.Analysis.Complex.MilinInequality.IsUnivalentSelfMap.exists_eq_quadratic`: the
  factorization.
* `MathlibExt.Analysis.Complex.MilinInequality.IsUnivalentSelfMap.le_deriv_of_ball_subset_image`:
  the bound `r ≤ α` once the image contains the disc of radius `r`.
* `MathlibExt.Analysis.Complex.MilinInequality.IsUnivalentSelfMap.exists_log`: the logarithm of
  `ω z / (α z)`, with a bound on the disc of radius `1 / 2`.
* `MathlibExt.Analysis.Complex.MilinInequality.exists_isUnivalentSelfMap_dilate`: the dilates of a
  normalized univalent function are multiples of such maps.
-/

@[expose] public section

open Filter Topology Metric

namespace MathlibExt.Analysis.Complex.MilinInequality

/-- **Univalent self-maps of the disc that fix the origin.** Let $\mathbb{D}$ be the open unit disc
in $\mathbb{C}$. A function $\omega : \mathbb{C} \to \mathbb{C}$ is a univalent self-map of
$\mathbb{D}$ with derivative $\alpha$ at the origin, for a real number $\alpha$, when $\omega$ is
holomorphic and injective on $\mathbb{D}$, maps $\mathbb{D}$ into $\mathbb{D}$, and satisfies
$\omega(0) = 0$ and $\omega'(0) = \alpha > 0$. The values of $\omega$ off $\mathbb{D}$ play no role.

Source: derived here. -/
structure IsUnivalentSelfMap (ω : ℂ → ℂ) (α : ℝ) : Prop where
  /-- The map is holomorphic on the disc. -/
  differentiableOn : DifferentiableOn ℂ ω (ball 0 1)
  /-- The map is injective on the disc. -/
  injOn : Set.InjOn ω (ball 0 1)
  /-- The map sends the disc into itself. -/
  mapsTo : Set.MapsTo ω (ball 0 1) (ball 0 1)
  /-- The map fixes the origin. -/
  map_zero : ω 0 = 0
  /-- The derivative at the origin is `α`. -/
  hasDerivAt : HasDerivAt ω α 0
  /-- The derivative at the origin is positive. -/
  deriv_pos : 0 < α

variable {ω : ℂ → ℂ} {α : ℝ}

/-- A compact part of the image is already covered by a smaller disc. -/
private theorem IsUnivalentSelfMap.exists_subset_image_ball (h : IsUnivalentSelfMap ω α) {K : Set ℂ}
    (hK : IsCompact K) (hKs : K ⊆ ω '' ball 0 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ K ⊆ ω '' ball 0 s := by
  set S : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with hS
  have hS0 : ∀ n, 0 < S n := by
    intro n
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hS]; linarith
  have hS1 : ∀ n, S n < 1 := by
    intro n
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hS]; linarith
  have hmono : Monotone S := by
    intro m n hmn
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                                                   linarith)
    simp only [hS]; linarith
  have hopen : ∀ n, IsOpen (ω '' ball 0 (S n)) := fun n =>
    Complex.isOpen_image_of_injOn isOpen_ball
      (h.differentiableOn.mono (ball_subset_ball (hS1 n).le))
      (h.injOn.mono (ball_subset_ball (hS1 n).le))
  have hcover : K ⊆ ⋃ n, ω '' ball 0 (S n) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hKs hw
    rw [mem_ball_zero_iff] at hz
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖z‖))
    refine Set.mem_iUnion.mpr ⟨n, z, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    have h1 : 0 < 1 - ‖z‖ := by linarith
    have h2 : 1 / ((n : ℝ) + 2) < 1 - ‖z‖ := by
      rw [div_lt_comm₀ (by positivity) h1]; linarith
    simp only [hS]; linarith
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ hopen hcover
    (directed_of_isDirected_le fun m n hmn => Set.image_mono (ball_subset_ball (hmono hmn)))
  exact ⟨S n, hS0 n, hS1 n, hn⟩

/-- The maximum modulus principle on a disc of radius `s < 1`. -/
private theorem norm_le_of_sphere {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {s C : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hC : ∀ z, ‖z‖ = s → ‖g z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ s) :
    ‖g z‖ ≤ C := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) s)
    isBounded_ball ?_ ?_ ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hs0.ne']
    exact hg.mono (closedBall_subset_ball hs1)
  · intro w hw
    rw [frontier_ball _ hs0.ne', mem_sphere_zero_iff_norm] at hw
    exact hC w hw
  · rw [closure_ball _ hs0.ne', mem_closedBall_zero_iff]; exact hz

/-- **Omitted values on every circle outside a missing point.** Let $\mathbb{D}$ be the open unit
disc in $\mathbb{C}$, let $\omega$ be a univalent self-map of $\mathbb{D}$ with $\omega(0) = 0$ and
$\omega'(0) = \alpha > 0$, and let $r > 0$. If $\omega(\mathbb{D})$ does not contain the whole disc
$\{|w| < r\}$, then there is a point $w$ with $|w| = r$ and $w \notin \omega(\mathbb{D})$.

Source: derived here. -/
theorem IsUnivalentSelfMap.exists_norm_eq_notMem_image (h : IsUnivalentSelfMap ω α) {r : ℝ}
    (hr0 : 0 < r) (hr : ¬ ball 0 r ⊆ ω '' ball 0 1) :
    ∃ w : ℂ, ‖w‖ = r ∧ w ∉ ω '' ball 0 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w₀, hw₀r, hw₀⟩ := Set.not_subset.mp hr
  rw [mem_ball_zero_iff] at hw₀r
  have hw₀0 : w₀ ≠ 0 := by
    rintro rfl; exact hw₀ ⟨0, by simp, h.map_zero⟩
  obtain ⟨s, hs0, hs1, hs⟩ := h.exists_subset_image_ball (isCompact_sphere (0 : ℂ) r)
    (fun w hw => hcon w (mem_sphere_zero_iff_norm.mp hw))
  set s' := (s + 1) / 2 with hs'
  have hs's : s < s' := by rw [hs']; linarith
  have hs'1 : s' < 1 := by rw [hs']; linarith
  have hs'0 : 0 < s' := hs0.trans hs's
  have hne : ∀ z, ‖z‖ = s' → ‖ω z‖ ≠ r := by
    intro z hz hzr
    obtain ⟨z', hz', hzz⟩ := hs (mem_sphere_zero_iff_norm.mpr hzr)
    rw [mem_ball_zero_iff] at hz'
    have := h.injOn (mem_ball_zero_iff.mpr (hz'.trans hs1)) (mem_ball_zero_iff.mpr (hz ▸ hs'1)) hzz
    rw [this, hz] at hz'; linarith
  have hsub : sphere (0 : ℂ) s' ⊆ ball 0 1 := by
    intro z hz; rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact hs'1
  have hcont : ContinuousOn (fun z => ‖ω z‖) (sphere (0 : ℂ) s') :=
    (h.differentiableOn.continuousOn.mono hsub).norm
  have hconn : IsPreconnected (sphere (0 : ℂ) s') :=
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
      0 hs'0.le).isPreconnected
  have hdich : (∀ z, ‖z‖ = s' → ‖ω z‖ < r) ∨ ∀ z, ‖z‖ = s' → r < ‖ω z‖ := by
    by_contra hd
    push Not at hd
    obtain ⟨⟨z₁, hz₁, h₁⟩, z₂, hz₂, h₂⟩ := hd
    obtain ⟨z₃, hz₃, h₃⟩ := hconn.intermediate_value (mem_sphere_zero_iff_norm.mpr hz₂)
      (mem_sphere_zero_iff_norm.mpr hz₁) hcont ⟨h₂, h₁⟩
    exact hne z₃ (mem_sphere_zero_iff_norm.mp hz₃) h₃
  rcases hdich with hlt | hgt
  · obtain ⟨m, hm, hmax⟩ := (isCompact_sphere (0 : ℂ) s').exists_isMaxOn
      ((isConnected_sphere (by
        rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 0 hs'0.le).nonempty)
      hcont
    obtain ⟨z, hz, hzr⟩ := hs (mem_sphere_zero_iff_norm.mpr
      (show ‖(r : ℂ)‖ = r by simp [abs_of_pos hr0]))
    rw [mem_ball_zero_iff] at hz
    have h1 := norm_le_of_sphere h.differentiableOn hs'0 hs'1 (C := ‖ω m‖)
      (fun z hz => hmax (mem_sphere_zero_iff_norm.mpr hz)) (z := z) (hz.trans hs's).le
    rw [hzr] at h1
    have h2 := hlt m (mem_sphere_zero_iff_norm.mp hm)
    have h3 : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr0]
    linarith
  · set g : ℂ → ℂ := fun z => ((r : ℂ) ^ 2 - (starRingEnd ℂ) w₀ * ω z) / (r * (ω z - w₀)) with hg
    have hden : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * (ω z - w₀) ≠ 0 := by
      intro z hz
      refine mul_ne_zero (by exact_mod_cast hr0.ne') (sub_ne_zero.mpr ?_)
      rintro h1; exact hw₀ ⟨z, hz, h1⟩
    have hgd : DifferentiableOn ℂ g (ball 0 1) :=
      ((h.differentiableOn.const_mul _).const_sub _).fun_div
        ((h.differentiableOn.sub_const _).const_mul _) hden
    have hgs : ∀ z, ‖z‖ = s' → ‖g z‖ ≤ 1 := by
      intro z hz
      have h1 := hgt z hz
      have h2 := hden z (mem_ball_zero_iff.mpr (hz ▸ hs'1))
      rw [hg]
      simp only
      rw [norm_div, div_le_one (norm_pos_iff.mpr h2)]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      have e : ‖(r : ℂ) * (ω z - w₀)‖ ^ 2 - ‖(r : ℂ) ^ 2 - (starRingEnd ℂ) w₀ * ω z‖ ^ 2 =
          (‖ω z‖ ^ 2 - r ^ 2) * (r ^ 2 - ‖w₀‖ ^ 2) := by
        rw [← Complex.ofReal_pow]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im]
        ring
      have h3 : 0 ≤ (‖ω z‖ ^ 2 - r ^ 2) * (r ^ 2 - ‖w₀‖ ^ 2) := by
        apply mul_nonneg
        · nlinarith [norm_nonneg (ω z)]
        · nlinarith [norm_nonneg w₀]
      linarith
    have h4 := norm_le_of_sphere hgd hs'0 hs'1 hgs (z := 0) (by simp [hs'0.le])
    have h5 : ‖g 0‖ = r / ‖w₀‖ := by
      simp only [hg, h.map_zero, mul_zero, sub_zero, zero_sub, norm_div, norm_mul, norm_neg,
        norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀0
      field_simp
    rw [h5, div_le_one (norm_pos_iff.mpr hw₀0)] at h4
    linarith

private theorem IsUnivalentSelfMap.ne_zero (h : IsUnivalentSelfMap ω α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) : ω z ≠ 0 := by
  intro h1
  exact hz0 (h.injOn hz (by simp) (h1.trans h.map_zero.symm))

private theorem IsUnivalentSelfMap.dslope_ne_zero (h : IsUnivalentSelfMap ω α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : dslope ω 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · rw [hz0, dslope_same, h.hasDerivAt.deriv]; exact_mod_cast h.deriv_pos.ne'
  · rw [dslope_of_ne _ hz0, slope_def_field, h.map_zero, sub_zero, sub_zero]
    exact div_ne_zero (h.ne_zero hz hz0) hz0

private theorem IsUnivalentSelfMap.differentiableOn_dslope (h : IsUnivalentSelfMap ω α) :
    DifferentiableOn ℂ (dslope ω 0) (ball 0 1) :=
  (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr h.differentiableOn

/-- **A large image forces a large derivative.** Let $\mathbb{D}$ be the open unit disc in
$\mathbb{C}$, let $\omega$ be a univalent self-map of $\mathbb{D}$ with $\omega(0) = 0$ and
$\omega'(0) = \alpha > 0$, and let $r$ be a real number. If $\omega(\mathbb{D})$ contains the disc
$\{|w| < r\}$, then $r \le \alpha$.

Source: derived here. -/
theorem IsUnivalentSelfMap.le_deriv_of_ball_subset_image (h : IsUnivalentSelfMap ω α) {r : ℝ}
    (hr : ball 0 r ⊆ ω '' ball 0 1) : r ≤ α := by
  have hα : (α : ℂ) ≠ 0 := by exact_mod_cast h.deriv_pos.ne'
  have hαn : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.deriv_pos]
  -- `ω / α` is normalized, so the boundary of its image comes within distance `1` of the origin
  set f : ℂ → ℂ := fun z => ω z / α with hf
  have hfd : DifferentiableOn ℂ f (ball 0 1) := h.differentiableOn.div_const _
  have hfi : Set.InjOn f (ball 0 1) := fun z hz w hw hzw =>
    h.injOn hz hw ((div_left_inj₀ hα).mp hzw)
  have hopen := Complex.isOpen_image_of_injOn isOpen_ball hfd hfi
  have hne : (frontier (f '' ball 0 1)).Nonempty := by
    refine nonempty_frontier_iff.mpr ⟨⟨f 0, 0, by simp, rfl⟩, fun huniv => ?_⟩
    obtain ⟨z, hz, hz1⟩ := huniv.ge (Set.mem_univ (α : ℂ)⁻¹)
    have h1 : ω z = 1 := by
      rw [← div_mul_cancel₀ (ω z) hα]
      exact (congrArg (· * (α : ℂ)) hz1).trans (inv_mul_cancel₀ hα)
    have h2 := mem_ball_zero_iff.mp (h.mapsTo hz)
    rw [h1, norm_one] at h2
    exact lt_irrefl _ h2
  -- while the image contains the disc of radius `r / α`
  have h1 : r / α ≤ infDist 0 (frontier (f '' ball 0 1)) := by
    refine (le_infDist hne).mpr fun y hy => ?_
    rw [dist_zero_left]
    by_contra hlt
    rw [not_le, lt_div_iff₀ h.deriv_pos] at hlt
    obtain ⟨z, hz, hzy⟩ := hr (mem_ball_zero_iff.mpr
      (show ‖y * α‖ < r by rwa [norm_mul, hαn]))
    refine (hopen.frontier_eq ▸ hy).2 ⟨z, hz, ?_⟩
    simp only [hf, hzy]; field_simp
  have h2 := UnivalentImageBoundaryDistLeOneWanted.infDist_zero_frontier_image_ball_le_one f hfd hfi
    (by simp [hf, h.map_zero]) (by rw [(h.hasDerivAt.div_const _).deriv, div_self hα])
  exact (div_le_one h.deriv_pos).mp (h1.trans h2)

/-- The quadratic Blaschke product with zeros `0` and `a / κ`, for `0 < a < 1` and `‖κ‖ = 1`. -/
private noncomputable def bl (a : ℝ) (κ z : ℂ) : ℂ := z * (a - κ * z) / (1 - a * κ * z)

private theorem hasDerivAt_bl (a : ℝ) (κ : ℂ) : HasDerivAt (bl a κ) a 0 := by
  have h1 : HasDerivAt (fun z : ℂ => z * (a - κ * z)) a 0 := by
    have h2 : HasDerivAt (fun z : ℂ => (a : ℂ) - κ * z) (-κ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul κ).const_sub (a : ℂ)
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul h2
  have h3 : HasDerivAt (fun z : ℂ => (1 : ℂ) - a * κ * z) (-(a * κ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul ((a : ℂ) * κ)).const_sub (1 : ℂ)
  refine (h1.fun_div h3 (by simp)).congr_deriv ?_
  simp

/-- **Factoring a univalent self-map through a quadratic Blaschke product.** Let $\mathbb{D}$ be the
open unit disc in $\mathbb{C}$ and let $\omega$ be a univalent self-map of $\mathbb{D}$ with
$\omega(0) = 0$ and $\omega'(0) = \alpha > 0$. Suppose that $\omega$ omits a point $w$ with
$|w| = r$, where $0 < r < 1$, and put $a = 2\sqrt{r}/(1 + r)$, so that $0 < a < 1$. Then there are
$\kappa \in \mathbb{C}$ with $|\kappa| = 1$ and a univalent self-map $\omega_1$ of $\mathbb{D}$ with
$\omega_1(0) = 0$ and $\omega_1'(0) = \alpha/a$ such that
$$\omega(z) = \frac{\omega_1(z)\,(a - \kappa\,\omega_1(z))}{1 - a\,\kappa\,\omega_1(z)}
\qquad (z \in \mathbb{D}).$$

Source: derived here. -/
theorem IsUnivalentSelfMap.exists_eq_quadratic (h : IsUnivalentSelfMap ω α) {r a : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ha : a = 2 * √r / (1 + r)) {w : ℂ} (hw : ‖w‖ = r)
    (hw' : w ∉ ω '' ball 0 1) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∃ ω₁ : ℂ → ℂ, IsUnivalentSelfMap ω₁ (α / a) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ω z = ω₁ z * (a - κ * ω₁ z) / (1 - a * κ * ω₁ z) := by
  have hsr : 0 < √r := Real.sqrt_pos.mpr hr0
  have hsr2 : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha2 : a ^ 2 * (1 + r) ^ 2 = 4 * r := by
    rw [ha]; field_simp; rw [hsr2]; ring
  have ha1 : a < 1 := by
    have : a ^ 2 < 1 := by
      have h1 : 0 < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith
                                      positivity
      have h2 : 0 < (1 + r) ^ 2 := by positivity
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    nlinarith
  set κ : ℂ := (starRingEnd ℂ) w / r with hκ
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hκ1 : ‖κ‖ = 1 := by
    rw [hκ, norm_div, Complex.norm_conj, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      div_self hr0.ne']
  have hκ0 : κ ≠ 0 := by rintro h1; rw [h1] at hκ1; simp at hκ1
  have hκw : κ * w = r := by
    rw [hκ, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    push_cast; field_simp
  -- the discriminant
  set D : ℂ → ℂ := fun z => (a : ℂ) ^ 2 * (1 + κ * ω z) ^ 2 - 4 * (κ * ω z) with hD
  have ha2C : (a : ℂ) ^ 2 * (1 + r) ^ 2 = 4 * r := by exact_mod_cast ha2
  have h1r : ((1 : ℂ) + r) ≠ 0 := by
    have : (1 : ℝ) + r ≠ 0 := by positivity
    exact_mod_cast this
  have hωlt : ∀ z ∈ ball (0 : ℂ) 1, ‖κ * ω z‖ < 1 := by
    intro z hz
    rw [norm_mul, hκ1, one_mul]
    exact mem_ball_zero_iff.mp (h.mapsTo hz)
  have hDne : ∀ z ∈ ball (0 : ℂ) 1, D z ≠ 0 := by
    intro z hz h1
    have h2 : (1 + (r : ℂ)) ^ 2 * D z = 4 * ((r - κ * ω z) * (1 - r * (κ * ω z))) := by
      simp only [hD]; linear_combination (1 + κ * ω z) ^ 2 * ha2C
    rw [h1, mul_zero] at h2
    rcases mul_eq_zero.mp (((mul_eq_zero.mp h2.symm).resolve_left (by norm_num))) with h3 | h3
    · apply hw'
      refine ⟨z, hz, ?_⟩
      have : κ * ω z = κ * w := by rw [hκw]; exact (sub_eq_zero.mp h3).symm
      exact mul_left_cancel₀ hκ0 this
    · have h4 : (r : ℂ) * (κ * ω z) = 1 := (sub_eq_zero.mp h3).symm
      have h5 := congrArg norm h4
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_one] at h5
      have := hωlt z hz
      nlinarith [norm_nonneg (κ * ω z)]
  have hDd : DifferentiableOn ℂ D (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun z => κ * ω z) (ball 0 1) := h.differentiableOn.const_mul κ
    exact (((h1.const_add 1).fun_pow 2).const_mul _).fun_sub (h1.const_mul 4)
  have hD0 : D 0 = (a : ℂ) ^ 2 := by simp [hD, h.map_zero]
  obtain ⟨L, hLd, hL0, hL⟩ := exists_log_of_ne_zero_on_ball 0 1 D hDd
    hDne (2 * (Real.log a : ℂ)) (by
      rw [hD0, two_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ha0, pow_two])
    (by simp)
  set R : ℂ → ℂ := fun z => Complex.exp (L z / 2) with hR
  have hR2 : ∀ z ∈ ball (0 : ℂ) 1, R z ^ 2 = D z := by
    intro z hz
    rw [← hL z hz, hR, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hR0 : R 0 = a := by
    simp only [hR, hL0]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0), ← Complex.ofReal_exp, Real.exp_log ha0]
  set u : ℂ → ℂ := fun z => (a * (1 + κ * ω z) - R z) / 2 with hu
  have hquad : ∀ z ∈ ball (0 : ℂ) 1, u z * (a - u z) = κ * ω z * (1 - a * u z) := by
    intro z hz
    have := hR2 z hz
    simp only [hu, hD] at this ⊢
    linear_combination (-1 / 4 : ℂ) * this
  have hu1 : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ < 1 := by
    intro z hz
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := hquad z hz
    have h2 : ‖1 - a * u z‖ ^ 2 ≤ ‖(a : ℂ) - u z‖ ^ 2 := by
      have e : ‖(a : ℂ) - u z‖ ^ 2 - ‖1 - a * u z‖ ^ 2 = (‖u z‖ ^ 2 - 1) * (1 - a ^ 2) := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
          Complex.one_im]
        ring
      have : 0 ≤ (‖u z‖ ^ 2 - 1) * (1 - a ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
      linarith
    have h3 : ‖1 - a * u z‖ ≤ ‖(a : ℂ) - u z‖ := le_of_sq_le_sq h2 (norm_nonneg _)
    have h4 := congrArg norm h1
    rw [norm_mul, norm_mul] at h4
    have h5 := hωlt z hz
    by_cases h6 : 1 - a * u z = 0
    · have h7 : ‖(a : ℂ) - u z‖ = 0 := by
        rw [h6, norm_zero, mul_zero] at h4
        rcases mul_eq_zero.mp h4 with h8 | h8
        · rw [h8] at hcon; linarith
        · exact h8
      have h8 : u z = a := (sub_eq_zero.mp (norm_eq_zero.mp h7)).symm
      rw [h8, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at hcon
      linarith
    · have h7 : 0 < ‖1 - a * u z‖ := norm_pos_iff.mpr h6
      nlinarith [norm_nonneg (κ * ω z), norm_nonneg ((a : ℂ) - u z)]
  have hud : DifferentiableOn ℂ u (ball 0 1) :=
    ((((h.differentiableOn.const_mul κ).const_add 1).const_mul _).fun_sub
      ((hLd.div_const 2).cexp)).div_const 2
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ω z = bl a κ (κ⁻¹ * u z) := by
    intro z hz
    have h1 := hquad z hz
    have h2 : (1 : ℂ) - a * u z ≠ 0 := by
      intro h3
      have h4 : (a : ℂ) * u z = 1 := (sub_eq_zero.mp h3).symm
      have h5 := congrArg norm h4
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, norm_one] at h5
      have := hu1 z hz
      nlinarith [norm_nonneg (u z)]
    have e1 : κ * (κ⁻¹ * u z) = u z := mul_inv_cancel_left₀ hκ0 _
    have e2 : (a : ℂ) * κ * (κ⁻¹ * u z) = a * u z := by rw [mul_assoc, e1]
    rw [bl, e1, e2, eq_div_iff h2, mul_assoc, h1]
    field_simp
  have hω₁d : DifferentiableOn ℂ (fun z => κ⁻¹ * u z) (ball 0 1) := hud.const_mul _
  have hu0 : u 0 = 0 := by simp [hu, h.map_zero, hR0]
  refine ⟨κ, hκ1, fun z => κ⁻¹ * u z,
    ⟨hω₁d, ?_, ?_, by simp [hu0], ?_, div_pos h.deriv_pos ha0⟩, heq⟩
  · intro z₁ hz₁ z₂ hz₂ h12
    apply h.injOn hz₁ hz₂
    rw [heq z₁ hz₁, heq z₂ hz₂]
    exact congrArg _ h12
  · intro z hz
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hκ1, inv_one, one_mul]
    exact hu1 z hz
  · have h1 : HasDerivAt (fun z => κ⁻¹ * u z) (deriv (fun z => κ⁻¹ * u z) 0) 0 :=
      (hω₁d.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
    have h2 : HasDerivAt (bl a κ) a ((fun z => κ⁻¹ * u z) 0) := by
      simpa [hu0] using hasDerivAt_bl a κ
    have h3 := HasDerivAt.comp (0 : ℂ) (h := fun z => κ⁻¹ * u z) h2 h1
    have h4 : HasDerivAt ω (a * deriv (fun z => κ⁻¹ * u z) 0) 0 :=
      h3.congr_of_eventuallyEq (eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz => heq z hz)
    have h5 := h.hasDerivAt.unique h4
    have h6 : deriv (fun z => κ⁻¹ * u z) 0 = ((α / a : ℝ) : ℂ) := by
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      push_cast; rw [h5]; field_simp
    rw [← h6]; exact h1

/-- **Schwarz's bound for the derivative at the origin.** If $\omega$ is a univalent self-map of the
open unit disc with $\omega(0) = 0$ and $\omega'(0) = \alpha > 0$, then $\alpha \le 1$.

Source: derived here. -/
theorem IsUnivalentSelfMap.le_one (h : IsUnivalentSelfMap ω α) : α ≤ 1 := by
  have h1 := Complex.norm_deriv_le_one_of_mapsTo_ball h.differentiableOn (by
    rw [h.map_zero]; exact h.mapsTo.mono_right ball_subset_closedBall) one_pos
  rw [h.hasDerivAt.deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.deriv_pos] at h1
  exact h1

/-- **The logarithm of a univalent self-map.** Let $\mathbb{D}$ be the open unit disc in
$\mathbb{C}$ and let $\omega$ be a univalent self-map of $\mathbb{D}$ with $\omega(0) = 0$ and
$\omega'(0) = \alpha > 0$. There is a function $\ell$, holomorphic on $\mathbb{D}$, with
$\ell(0) = 0$ and $\omega(z) = \alpha z e^{\ell(z)}$ for every $z \in \mathbb{D}$, such that for
every real $T > 0$ with $-\log \alpha \le T$ one has $|\ell(z)| \le 2T$ whenever $|z| \le 1/2$.

Source: derived here. -/
theorem IsUnivalentSelfMap.exists_log (h : IsUnivalentSelfMap ω α) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ (ball 0 1) ∧ ℓ 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ω z = α * z * Complex.exp (ℓ z)) ∧
      ∀ T : ℝ, 0 < T → -Real.log α ≤ T → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖ℓ z‖ ≤ 2 * T := by
  have hαC : (α : ℂ) ≠ 0 := by exact_mod_cast h.deriv_pos.ne'
  have hexpα : Complex.exp (Real.log α : ℂ) = α := by
    rw [← Complex.ofReal_exp, Real.exp_log h.deriv_pos]
  obtain ⟨L, hLd, hL0, hL⟩ := exists_log_of_ne_zero_on_ball 0 1
    (dslope ω 0) h.differentiableOn_dslope (fun z hz => h.dslope_ne_zero hz) (Real.log α : ℂ)
    (by rw [dslope_same, h.hasDerivAt.deriv, hexpα]) (by simp)
  have hq : ∀ z ∈ ball (0 : ℂ) 1, ‖dslope ω 0 z‖ ≤ 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, dslope_same, h.hasDerivAt.deriv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos h.deriv_pos]
      exact h.le_one
    · rw [dslope_of_ne _ hz0, slope_def_field, h.map_zero, sub_zero, sub_zero, norm_div,
        div_le_one (norm_pos_iff.mpr hz0)]
      exact Complex.norm_le_norm_of_mapsTo_ball h.differentiableOn
        (h.mapsTo.mono_right ball_subset_closedBall) h.map_zero (mem_ball_zero_iff.mp hz)
  refine ⟨fun z => L z - (Real.log α : ℂ), hLd.sub_const _, by simp [hL0], ?_, ?_⟩
  · intro z hz
    rw [Complex.exp_sub, hL z hz, hexpα]
    have h1 := sub_smul_dslope ω 0 z
    rw [h.map_zero, sub_zero, sub_zero, smul_eq_mul] at h1
    rw [← h1]; field_simp
  · intro T hT0 hT z hz
    have hz1 : ‖z‖ < 1 := by linarith
    have h1 := Complex.borelCaratheodory_zero (f := fun z => L z - (Real.log α : ℂ)) (M := T)
      (R := 1) hT0 (hLd.sub_const _) (by
        intro w hw
        have h2 := hq w hw
        rw [← hL w hw, Complex.norm_exp, Real.exp_le_one_iff] at h2
        simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re]
        linarith) one_pos (mem_ball_zero_iff.mpr hz1) (by simp [hL0])
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg z]

/-- **Dilates of a normalized univalent function.** Let $\mathbb{D}$ be the open unit disc in
$\mathbb{C}$, let $f$ be holomorphic and injective on $\mathbb{D}$ with $f(0) = 0$ and $f'(0) = 1$,
and let $0 < \rho < 1$. Then there is a real number $R > 0$ such that $z \mapsto f(\rho z)/R$ is a
univalent self-map of $\mathbb{D}$ that fixes the origin and has derivative $\rho/R > 0$ there.

Source: derived here. -/
theorem exists_isUnivalentSelfMap_dilate {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : Set.InjOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hf1 : HasDerivAt f 1 0) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ R : ℝ, 0 < R ∧ IsUnivalentSelfMap (fun z => f (ρ * z) / (R : ℂ)) (ρ / R) := by
  have hmaps : Set.MapsTo (fun z : ℂ => (ρ : ℂ) * z) (ball 0 1) (closedBall 0 ρ) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    nlinarith [norm_nonneg z]
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hρ0.le]))
  have hR : 0 < M + 1 := by linarith
  have hRC : ((M + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  refine ⟨M + 1, hR, ?_, ?_, ?_, by simp [hf0], ?_, by positivity⟩
  · exact (hf.comp (by fun_prop) fun z hz => hsub (hmaps hz)).div_const _
  · intro z hz w hw hzw
    have h1 := hinj (hsub (hmaps hz)) (hsub (hmaps hw)) ((div_left_inj₀ hRC).mp hzw)
    exact mul_left_cancel₀ hρC h1
  · intro z hz
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      div_lt_one hR]
    linarith [hM _ (hmaps hz)]
  · have h1 : HasDerivAt (fun z : ℂ => (ρ : ℂ) * z) ρ 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (ρ : ℂ)
    have h2 : HasDerivAt f 1 ((fun z : ℂ => (ρ : ℂ) * z) 0) := by simpa using hf1
    have h3 := (HasDerivAt.comp (0 : ℂ) (h := fun z : ℂ => (ρ : ℂ) * z) h2 h1).div_const
      ((M + 1 : ℝ) : ℂ)
    refine h3.congr_deriv ?_
    push_cast; ring

end MathlibExt.Analysis.Complex.MilinInequality
