/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.WindingNumber
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Change of parameter for one-form integrals

After removing the breakpoints of the clock and the preimages of the breakpoints of the path,
the chain rule contributes the *signed* velocity of the clock. One-dimensional substitution
accounts for its absolute value; the remaining sign records the orientation.
-/

public section

open Set MeasureTheory Filter Function
open scoped Topology

namespace OneFormReparam

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {a b : E}

/-- **Finitely many interior points of nondifferentiability of a piecewise C¹ path.**
Let a continuous path in a real normed space be continuously differentiable on the closed
pieces of a finite, nondecreasing subdivision of the unit interval. The set of interior
parameters where it is not differentiable is finite. Constant pieces and repeated partition
points are allowed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Definition
9.2.1, p. 71. The finite exceptional-set statement for normed-space paths, without the source's
nonvanishing speed condition, is derived here. -/
theorem finite_interior_nondifferentiability {γ : Path a b} (hγ : γ.IsPiecewiseC1) :
    {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ γ.extend t}.Finite := by
  classical
  obtain ⟨n, p, hm, h0, h1, hc⟩ := hγ
  refine ((finite_Iic n).image p).subset ?_
  rintro t ⟨ht, hbad⟩
  by_contra hn
  let k := Nat.findGreatest (fun j => p j < t) n
  have hk : p k < t := Nat.findGreatest_spec (P := fun j => p j < t) (Nat.zero_le n) (h0 ▸ ht.1)
  have hk_le : k ≤ n := Nat.findGreatest_le n
  have hkn : k < n := hk_le.lt_of_ne (fun e => by rw [e, h1] at hk; exact lt_asymm hk ht.2)
  have hle : t ≤ p (k+1) := not_lt.mp (Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hkn)
  have hlt := hle.lt_of_ne (fun e => hn ⟨_, hkn, e.symm⟩)
  exact hbad (((hc k hkn).differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hk hlt))

private abbrev T := Ioo (0 : ℝ) 1

private theorem signed_substitution {c d : ℝ} (ω : E → E →L[ℝ] F) {x y : E}
    {γ : Path a b} (hγ : γ.IsPiecewiseC1) {η : Path x y}
    {h : Path c d} (hh : h.IsPiecewiseC1) (hb : BijOn h.extend T T)
    (he : EqOn η.extend (γ.extend ∘ h.extend) T) (ε : ℝ)
    (hsign : ∀ t ∈ T, deriv h.extend t = ε * |deriv h.extend t|) :
    curveIntegral ω η = ε • curveIntegral ω γ := by
  let N₁ := {t ∈ T | ¬DifferentiableAt ℝ h.extend t}
  let N₂ := {t ∈ T | ¬DifferentiableAt ℝ γ.extend t}
  let N := N₁ ∪ (T ∩ (h.extend ⁻¹' N₂))
  have hN₂ : N₂.Finite := finite_interior_nondifferentiability hγ
  have hpre : (T ∩ (h.extend ⁻¹' N₂)).Finite := by
    apply Finite.of_finite_image _ (hb.injOn.mono inter_subset_left)
    exact hN₂.subset (fun _ ⟨_, hx, heq⟩ => heq ▸ hx.2)
  have hN : N.Finite := (finite_interior_nondifferentiability hh).union hpre
  let S := T \ N
  have hm : MeasurableSet S := measurableSet_Ioo.diff hN.measurableSet
  have hS : S =ᵐ[volume] T := sdiff_null_ae_eq_self (hN.measure_zero _)
  have hJ : h.extend '' S =ᵐ[volume] T := by
    dsimp only [S]
    rw [hb.injOn.image_sdiff, hb.image_eq]
    exact sdiff_null_ae_eq_self (((hN.subset inter_subset_right).image h.extend).measure_zero _)
  have hd (t) (ht : t ∈ S) :
      DifferentiableAt ℝ h.extend t ∧ DifferentiableAt ℝ γ.extend (h.extend t) := by
    constructor
    · by_contra H; exact ht.2 (Or.inl ⟨ht.1, H⟩)
    · by_contra H; exact ht.2 (Or.inr ⟨ht.1, hb.mapsTo ht.1, H⟩)
  let G := fun u => ω (γ.extend u) (deriv γ.extend u)
  have H := integral_image_eq_integral_abs_deriv_smul hm
    (fun t ht => (hd t ht).1.hasDerivAt.hasDerivWithinAt) (hb.injOn.mono sdiff_subset) G
  simp only [curveIntegral_eq_intervalIntegral_deriv, intervalIntegral.integral_of_le zero_le_one]
  rw [← setIntegral_congr_set (hS.trans Ioo_ae_eq_Ioc),
    ← setIntegral_congr_set (hJ.trans Ioo_ae_eq_Ioc)]
  change _ = ε • ∫ t in h.extend '' S, G t
  rw [H, ← integral_smul]
  apply setIntegral_congr_fun hm
  intro t ht
  have heq : η.extend =ᶠ[𝓝 t] γ.extend ∘ h.extend :=
    by filter_upwards [isOpen_Ioo.mem_nhds ht.1] with z hz using he hz
  have hdη := ((hd t ht).2.hasDerivAt.scomp t (hd t ht).1.hasDerivAt).congr_of_eventuallyEq heq
  simp only [heq.eq_of_nhds, comp_apply, hdη.deriv, map_smul, G, ← mul_smul]
  rw [← hsign t ht.1]

/-- **Integral of a one-form under an increasing change of parameter.**
Let $\gamma,\eta$ be continuous paths with the same endpoints in a real normed space, and let
$h$ be a continuous path on the unit interval from zero to one, strictly increasing there.
Suppose $h$ and $\gamma$ are continuously differentiable on the pieces of finite subdivisions,
and $\eta(t)=\gamma(h(t))$ for $0<t<1$. Then every field of bounded real-linear maps into a real
normed space has the same line integral along $\eta$ and $\gamma$. These integrals integrate the
form applied to the velocity, with zero assigned by the Lebesgue integral when nonintegrable.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Proposition
9.2.12, pp. 76–77. The book uses Euclidean paths with nonzero speed on smooth pieces and
real-valued one-forms; the normed-space and total-integral version is derived here. -/
theorem curveIntegral_of_increasing {γ η : Path a b} (ω : E → E →L[ℝ] F)
    (hγ : γ.IsPiecewiseC1) {h : Path (0 : ℝ) 1} (hh : h.IsPiecewiseC1)
    (hm : StrictMonoOn h.extend (Icc 0 1))
    (he : EqOn η.extend (γ.extend ∘ h.extend) (Ioo 0 1)) :
    curveIntegral ω η = curveIntegral ω γ := by
  have himg := h.extend.continuous.continuousOn.image_Ioo_of_strictMonoOn zero_le_one hm
  have hb : BijOn h.extend T T := by
    have hIm : h.extend '' T = T := by simpa [T] using himg
    exact ⟨image_subset_iff.mp hIm.le, hm.injOn.mono Ioo_subset_Icc_self, hIm.ge⟩
  simpa only [one_smul] using signed_substitution ω hγ hh hb he 1 (by
    intro t ht
    have H := hm.monotoneOn.derivWithin_nonneg (x := t)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at H
    simp [abs_of_nonneg H])

/-- **Integral of a one-form under a decreasing change of parameter.**
Let $\gamma$ be a continuous path in a real normed space and $\eta$ a path with its endpoints
interchanged. Let $h$ be a continuous path from one to zero, strictly decreasing on the unit
interval. Suppose $h$ and $\gamma$ are continuously differentiable on the pieces of finite
subdivisions, and $\eta(t)=\gamma(h(t))$ for $0<t<1$. Then the line integral of a field of
bounded real-linear maps into a real normed space along $\eta$ is the negative of its integral
along $\gamma$. The integrals use the velocity and the Lebesgue integral, zero if nonintegrable.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Proposition
9.2.12, pp. 76–77. The source uses piecewise regular Euclidean paths and real-valued forms;
the version admitting stops and normed-space values is derived here. -/
theorem curveIntegral_of_decreasing {γ : Path a b} {η : Path b a} (ω : E → E →L[ℝ] F)
    (hγ : γ.IsPiecewiseC1) {h : Path (1 : ℝ) 0} (hh : h.IsPiecewiseC1)
    (hm : StrictAntiOn h.extend (Icc 0 1))
    (he : EqOn η.extend (γ.extend ∘ h.extend) (Ioo 0 1)) :
    curveIntegral ω η = -curveIntegral ω γ := by
  have himg := h.extend.continuous.continuousOn.image_Ioo_of_strictAntiOn zero_le_one hm
  have hb : BijOn h.extend T T := by
    have hIm : h.extend '' T = T := by simpa [T] using himg
    exact ⟨image_subset_iff.mp hIm.le, hm.injOn.mono Ioo_subset_Icc_self, hIm.ge⟩
  simpa only [neg_one_smul] using signed_substitution ω hγ hh hb he (-1) (by
    intro t ht
    have H := hm.antitoneOn.derivWithin_nonpos (x := t)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at H
    simp [abs_of_nonpos H])

end OneFormReparam
