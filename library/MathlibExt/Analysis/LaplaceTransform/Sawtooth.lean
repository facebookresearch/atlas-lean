/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LaplaceTransform.Periodic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Laplace transform of a unit-period sawtooth

The ramp $t$ on $[0, 1)$, repeated with period one on $[0, \infty)$, has Laplace transform
$\frac{1}{s^2} - \frac{e^{-s}}{s (1 - e^{-s})}$ at every real $s > 0$.

## Main results

* `MathlibExt.Analysis.LaplaceTransform.Sawtooth.hasLaplace_sawtooth`: the transform.

## References

* [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.2.6, Example 6.2.6,
  p. 306)][leblDiffyQsV611] (not read; unverified)
-/

public section

namespace MathlibExt.Analysis.LaplaceTransform.Sawtooth

open Filter MeasureTheory Set
open scoped Topology
open WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted (PiecewiseContinuousOnNonneg)

private theorem eq_fract_of_nonneg {f : ℝ → ℝ} (h01 : ∀ t ∈ Ico (0 : ℝ) 1, f t = t)
    (hper : ∀ t, 0 ≤ t → f (t + 1) = f t) {t : ℝ} (ht : 0 ≤ t) : f t = Int.fract t := by
  have key : ∀ n : ℕ, ∀ u ∈ Ico (0 : ℝ) 1, f (u + n) = u := by
    intro n
    induction n with
    | zero => intro u hu; simpa using h01 u hu
    | succ n ih =>
      intro u hu
      have h0 : 0 ≤ u + n := add_nonneg hu.1 (Nat.cast_nonneg n)
      rw [Nat.cast_succ, ← add_assoc, hper _ h0, ih u hu]
  have hfl : ((⌊t⌋₊ : ℕ) : ℝ) = (⌊t⌋ : ℝ) := by
    rw [← Int.natCast_floor_eq_floor ht]; rfl
  have := key ⌊t⌋₊ (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  rwa [hfl, Int.fract_add_floor] at this

private theorem piecewiseContinuous {f : ℝ → ℝ} (h01 : ∀ t ∈ Ico (0 : ℝ) 1, f t = t)
    (hper : ∀ t, 0 ≤ t → f (t + 1) = f t) :
    PiecewiseContinuousOnNonneg f := by
  have hf : ∀ t, 0 ≤ t → f t = Int.fract t := fun t ht => eq_fract_of_nonneg h01 hper ht
  refine ⟨fun T _ => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine ⟨Set.range (fun n : Fin (⌊T⌋₊ + 1) => ((n : ℕ) : ℝ)), Set.finite_range _, ?_⟩
    intro x hx
    have hx0 : 0 ≤ x := hx.1.1
    have hxint : x ≠ ⌊x⌋ := by
      intro h
      apply hx.2
      have hfl : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.2 hx0
      refine ⟨⟨⌊x⌋.toNat, ?_⟩, ?_⟩
      · have : (⌊x⌋.toNat : ℝ) ≤ T := by
          rw [show ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) by exact_mod_cast Int.toNat_of_nonneg hfl]
          rw [← h]; exact hx.1.2
        have := Nat.le_floor this
        omega
      · simp only
        rw [show ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) by exact_mod_cast Int.toNat_of_nonneg hfl]
        exact h.symm
    exact ((continuousAt_fract hxint).continuousWithinAt).congr
      (fun y hy => hf y hy.1.1) (hf x hx0)
  · have hev : f =ᶠ[𝓝[<] t] Int.fract := by
      filter_upwards [Ioo_mem_nhdsLT ht] with y hy using hf y hy.1.le
    by_cases hint : t = ⌊t⌋
    · refine ⟨1, ?_⟩
      have := tendsto_fract_left' (α := ℝ) ⌊t⌋
      rw [← hint] at this
      exact this.congr' hev.symm
    · exact ⟨Int.fract t, ((continuousAt_fract hint).tendsto.mono_left nhdsWithin_le_nhds).congr'
        hev.symm⟩
  · have hev : f =ᶠ[𝓝[>] t] Int.fract := by
      filter_upwards [self_mem_nhdsWithin] with y hy using hf y (ht.trans (le_of_lt hy))
    by_cases hint : t = ⌊t⌋
    · refine ⟨0, ?_⟩
      have := tendsto_fract_right' (α := ℝ) ⌊t⌋
      rw [← hint] at this
      exact (this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' hev.symm
    · exact ⟨Int.fract t, ((continuousAt_fract hint).tendsto.mono_left nhdsWithin_le_nhds).congr'
        hev.symm⟩

private theorem integral_exp_mul_id (s : ℝ) (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, Complex.exp (-(s : ℂ) * t) * (t : ℂ) =
      (1 - Complex.exp (-(s : ℂ))) / (s : ℂ) ^ 2 - Complex.exp (-(s : ℂ)) / s := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let F : ℝ → ℂ := fun t => -((t : ℂ) / s + 1 / (s : ℂ) ^ 2) * Complex.exp (-(s : ℂ) * t)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (Complex.exp (-(s : ℂ) * x) * (x : ℂ)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => -(s : ℂ) * t) (-(s : ℂ)) x := by
      simpa using h1.const_mul (-(s : ℂ))
    have h3 := h2.cexp
    have h4 : HasDerivAt (fun t : ℝ => -((t : ℂ) / s + 1 / (s : ℂ) ^ 2)) (-(1 / (s : ℂ))) x :=
      ((h1.div_const (s : ℂ)).add_const (1 / (s : ℂ) ^ 2)).neg
    convert h4.mul h3 using 1
    field_simp
    ring
  have hcont : Continuous fun t : ℝ => Complex.exp (-(s : ℂ) * t) * (t : ℂ) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- **One-sided Laplace transform of a unit-period sawtooth.** Let $f : \mathbb R \to \mathbb R$
satisfy $f(t) = t$ for $0 \le t < 1$ and $f(t + 1) = f(t)$ for $t \ge 0$, so that it repeats these
values with period one on $[0, \infty)$. For real $s > 0$ its Laplace transform is

$$
\mathcal L f(s) = \frac{1}{s^2} - \frac{e^{-s}}{s (1 - e^{-s})}.
$$

This is the ramp which resets to zero at each positive integer, not the ramp $t$ on the whole
half-line. The values of $f$ at negative times play no role. The transform is main's `HasLaplace`
of $t \mapsto f(t)$ as a complex function at $s$, which includes the convergence of the Laplace
integral. It is derived from main's `laplace_of_periodic` with period one.

Source: as stated on the repository page `graph/roadmap/Analysis/harmonic-analysis/`
`integral-transforms/laplace-transform/one-period-inputs/unit-period-sawtooth.md`, which credits
[Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.2.6, Example 6.2.6,
p. 306)][leblDiffyQsV611] (not read; unverified). -/
theorem hasLaplace_sawtooth {f : ℝ → ℝ} (h01 : ∀ t ∈ Ico (0 : ℝ) 1, f t = t)
    (hper : ∀ t, 0 ≤ t → f (t + 1) = f t) {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => (f t : ℂ)) s
      (1 / (s : ℂ) ^ 2 - Complex.exp (-(s : ℂ)) / ((s : ℂ) * (1 - Complex.exp (-(s : ℂ))))) := by
  obtain ⟨hconv, hval⟩ := laplace_of_periodic (piecewiseContinuous h01 hper) one_pos
    (by simpa using hper) hs
  refine ⟨hconv, ?_⟩
  rw [hval]
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      Complex.exp (-(s : ℂ) * t) * (f t : ℂ) = Complex.exp (-(s : ℂ) * t) * (t : ℂ) := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [h01 t ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩]
  rw [intervalIntegral.integral_congr_ae hae, integral_exp_mul_id s hs, Complex.ofReal_one,
    mul_one]
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have he : 1 - Complex.exp (-(s : ℂ)) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact_mod_cast (Real.exp_lt_one_iff.2 (by linarith : -s < 0)).ne
  field_simp

end MathlibExt.Analysis.LaplaceTransform.Sawtooth
