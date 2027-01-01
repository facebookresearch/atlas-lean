/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import MathlibExt.Analysis.ODE.DelayInstability

/-!
# Stationary waves for the Newell–Whitehead–Segel equation

The complex amplitude is independent of time. Its spatial phase has positive period
$2π/|k|$ for nonzero wave number $k$, and the zero mode is constant.
-/

@[expose] public section

open Complex MetaMathlibExt MathlibExt.Analysis.ODE.DelayInstability

namespace MathlibExt.Analysis.PDE.GinzburgLandau

/-- The stationary wave of amplitude $\sqrt{ε-k^2}$ and phase $kx$. The time argument is
retained so that the time derivative in the evolution equation is defined on the same field. -/
noncomputable def stationaryWave (ε k x _t : ℝ) : ℂ :=
  Real.sqrt (ε - k ^ 2) * exp (I * (k * (x : ℂ)))

variable (ε k x t : ℝ)

/-- At nonzero wave number, $2π/|k|$ is a positive spatial period at every time. -/
theorem stationaryWave_periodic (hk : k ≠ 0) :
    0 < 2 * Real.pi / |k| ∧
      Function.Periodic (fun y => stationaryWave ε k y t) (2 * Real.pi / |k|) := by
  refine ⟨div_pos Real.two_pi_pos (abs_pos.mpr hk), ?_⟩
  have hp : Function.Periodic (fun y => stationaryWave ε k y t) (2 * Real.pi / k) := by
    intro y
    unfold stationaryWave
    push_cast
    have hk' := ofReal_ne_zero.mpr hk
    rw [show I * ((k : ℂ) * (y + 2 * Real.pi / k)) =
      I * (k * (y : ℂ)) + 2 * Real.pi * I by field_simp, Complex.exp_periodic]
  rcases lt_or_gt_of_ne hk with h | h
  · rw [abs_of_neg h, div_neg_eq_neg_div]
    exact hp.neg
  · rwa [abs_of_pos h]

/-- At wave number zero the field is constant in both position and time. -/
theorem stationaryWave_zero : stationaryWave ε 0 x t = (Real.sqrt ε : ℂ) := by
  simp [stationaryWave]

private theorem stationaryWave_eq_expSolution :
    (fun y => stationaryWave ε k y t) = ⇑(expSolution (I * k) (Real.sqrt (ε - k ^ 2) : ℂ)) := by
  funext y
  rw [stationaryWave, expSolution_apply, smul_eq_mul,
    show I * (k * (y : ℂ)) = y * (I * k) by ring, mul_comm]

private theorem hasDerivAt_space :
    HasDerivAt (fun y => stationaryWave ε k y t) (I * k * stationaryWave ε k x t) x := by
  have h := stationaryWave_eq_expSolution ε k t
  rw [h, congrFun h x, expSolution_apply, smul_eq_mul, mul_left_comm]
  exact hasDerivAt_expSolution _ _ x

private theorem hasDerivAt_space_deriv :
    HasDerivAt (deriv (fun y => stationaryWave ε k y t))
      (-(k : ℂ) ^ 2 * stationaryWave ε k x t) x := by
  rw [show deriv (fun y => stationaryWave ε k y t) =
    fun y => I * k * stationaryWave ε k y t from
      funext fun y => (hasDerivAt_space ε k y t).deriv]
  convert (hasDerivAt_space ε k x t).const_mul (I * k) using 1
  rw [← mul_assoc, ← sq, mul_pow, I_sq, neg_one_mul]

private theorem norm_stationaryWave_sq (hk : k ^ 2 < ε) :
    ‖stationaryWave ε k x t‖ ^ 2 = ε - k ^ 2 := by
  rw [stationaryWave, norm_mul, Complex.norm_exp]
  simp [Real.sq_sqrt (sub_nonneg.mpr hk.le)]

private theorem deriv_component (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ} {z : ℂ} {s : ℝ}
    (hf : HasDerivAt f z s) :
    deriv (fun u => L (f (s + u))) 0 = L z := by
  rw [deriv_comp_const_add (fun u => L (f u)) s, add_zero]
  exact (HasFDerivAt.comp_hasDerivAt s L.hasFDerivAt hf).deriv

/-- In position-time coordinates, each continuous real-linear component of the wave
has zero time partial derivative and second space partial derivative equal to the
corresponding component of $-k^2 A$. This includes the real and imaginary parts. -/
theorem stationaryWave_partialDeriv (L : ℂ →L[ℝ] ℝ) (p : Fin 2 → ℝ) :
    let f := fun q : Fin 2 → ℝ => L (stationaryWave ε k (q 0) (q 1))
    partialDeriv f 1 p = 0 ∧
      partialDeriv (partialDeriv f 0) 0 p = L (-(k : ℂ) ^ 2 * stationaryWave ε k (p 0) (p 1)) := by
  intro f
  constructor
  · simp [partialDeriv_spec, f, stationaryWave]
  · have h : partialDeriv f 0 =
        fun q => L (deriv (fun y => stationaryWave ε k y (q 1)) (q 0)) := by
      funext q
      rw [(hasDerivAt_space ε k (q 0) (q 1)).deriv]
      simpa [partialDeriv_spec, Pi.single_apply, f] using
        deriv_component L (hasDerivAt_space ε k (q 0) (q 1))
    rw [h]
    simpa [partialDeriv_spec, Pi.single_apply] using
      deriv_component L (hasDerivAt_space_deriv ε k (p 0) (p 1))

/-- For $k^2 < ε$ the stationary wave never vanishes, has the same value at every time
at each fixed position, and solves the one-dimensional Newell–Whitehead–Segel equation
pointwise. Positivity of $ε$ states the model's onset regime explicitly, although it also
follows from $k^2 < ε$.

Source: M. C. Cross and P. C. Hohenberg,
[*Pattern formation outside of equilibrium*](https://authors.library.caltech.edu/records/kpr6z-ndm09),
*Reviews of Modern Physics* **65** (1993), 851–1112, §IV.A.1.a, pp. 875–877, (4.3),
(4.13)–(4.16) and (4.23). Only the longitudinal coordinate is retained, in the units of
(4.13). (not read; unverified) -/
theorem stationaryWave_solution (_hε : 0 < ε) (hk : k ^ 2 < ε) :
    stationaryWave ε k x t ≠ 0 ∧
      (∀ s, stationaryWave ε k x s = stationaryWave ε k x t) ∧
      deriv (stationaryWave ε k x) t =
        ε * stationaryWave ε k x t + deriv (deriv (fun y => stationaryWave ε k y t)) x -
          (‖stationaryWave ε k x t‖ ^ 2 : ℝ) * stationaryWave ε k x t := by
  have hn := norm_stationaryWave_sq ε k x t hk
  refine ⟨?_, fun _ => rfl, ?_⟩
  · intro hz
    rw [hz, norm_zero, zero_pow (by decide)] at hn
    exact (sub_pos.mpr hk).ne hn
  · have ht : deriv (stationaryWave ε k x) t = 0 := deriv_const t (stationaryWave ε k x 0)
    rw [ht, (hasDerivAt_space_deriv ε k x t).deriv, hn]
    push_cast
    ring

end MathlibExt.Analysis.PDE.GinzburgLandau
