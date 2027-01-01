/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.ODE.DelayInstability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Plane waves for the complex Ginzburg–Landau equation

The space and time slices are exponential paths. Differentiation is over the reals
in each variable, with values in the complex plane.
-/

@[expose] public section

open Complex MetaMathlibExt MathlibExt.Analysis.ODE.DelayInstability

namespace MathlibExt.Analysis.PDE.GinzburgLandau

/-- Angular frequency for the phase $kx - Ωt$ with cubic coefficient $-(1-ic₃)$. -/
noncomputable def frequency (ε c₁ c₃ k : ℝ) : ℝ :=
  -c₃ * ε + (c₁ + c₃) * k ^ 2

/-- The complex plane wave at position $x$ and time $t$, with real amplitude
$\sqrt{ε-k^2}$ and phase $kx - Ωt$. -/
noncomputable def planeWave (ε c₁ c₃ k x t : ℝ) : ℂ :=
  Real.sqrt (ε - k ^ 2) * exp (I * (k * (x : ℂ) - frequency ε c₁ c₃ k * (t : ℂ)))

variable (ε c₁ c₃ k x t : ℝ)

/-- At fixed time the wave is the exponential path with exponent $ik$ and initial
value equal to its value at the spatial origin. -/
theorem planeWave_space_eq_expSolution :
    (fun y => planeWave ε c₁ c₃ k y t) =
      ⇑(expSolution (I * k) (planeWave ε c₁ c₃ k 0 t)) := by
  funext y
  simp only [expSolution_apply, smul_eq_mul, planeWave, ofReal_zero, mul_zero]
  rw [show I * (k * (y : ℂ) - frequency ε c₁ c₃ k * (t : ℂ)) =
    y * (I * k) + I * (0 - frequency ε c₁ c₃ k * (t : ℂ)) by ring, exp_add]
  ring

/-- At fixed position the wave is the exponential path with exponent $-iΩ$. -/
theorem planeWave_time_eq_expSolution :
    planeWave ε c₁ c₃ k x =
      ⇑(expSolution (-I * frequency ε c₁ c₃ k) (planeWave ε c₁ c₃ k x 0)) := by
  funext s
  simp only [expSolution_apply, smul_eq_mul, planeWave, ofReal_zero, mul_zero, sub_zero]
  rw [show I * (k * (x : ℂ) - frequency ε c₁ c₃ k * (s : ℂ)) =
    s * (-I * frequency ε c₁ c₃ k) + I * (k * (x : ℂ)) by ring, exp_add]
  ring

private theorem hasDerivAt_mode (a v : ℂ) (s : ℝ) :
    HasDerivAt (expSolution a v) (a * expSolution a v s) s := by
  rw [expSolution_apply, smul_eq_mul, mul_left_comm]
  exact hasDerivAt_expSolution a v s

private theorem hasDerivAt_space :
    HasDerivAt (fun y => planeWave ε c₁ c₃ k y t) (I * k * planeWave ε c₁ c₃ k x t) x := by
  have h := planeWave_space_eq_expSolution ε c₁ c₃ k t
  rw [h, congrFun h x]
  exact hasDerivAt_mode _ _ _

private theorem hasDerivAt_time :
    HasDerivAt (planeWave ε c₁ c₃ k x)
      (-I * frequency ε c₁ c₃ k * planeWave ε c₁ c₃ k x t) t := by
  rw [planeWave_time_eq_expSolution]
  exact hasDerivAt_mode _ _ _

private theorem hasDerivAt_space_deriv :
    HasDerivAt (deriv (fun y => planeWave ε c₁ c₃ k y t))
      (-(k : ℂ) ^ 2 * planeWave ε c₁ c₃ k x t) x := by
  rw [show deriv (fun y => planeWave ε c₁ c₃ k y t) =
    fun y => I * k * planeWave ε c₁ c₃ k y t from
      funext fun y => (hasDerivAt_space ε c₁ c₃ k y t).deriv]
  convert (hasDerivAt_space ε c₁ c₃ k x t).const_mul (I * k) using 1
  rw [← mul_assoc, ← sq, mul_pow, I_sq, neg_one_mul]

private theorem norm_planeWave_sq (hk : k ^ 2 < ε) :
    ‖planeWave ε c₁ c₃ k x t‖ ^ 2 = ε - k ^ 2 := by
  rw [planeWave, norm_mul, Complex.norm_exp]
  simp [Real.sq_sqrt (sub_nonneg.mpr hk.le)]

private theorem deriv_component (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ} {z : ℂ} {s : ℝ}
    (hf : HasDerivAt f z s) :
    deriv (fun u => L (f (s + u))) 0 = L (deriv f s) := by
  rw [deriv_comp_const_add (fun u => L (f u)) s, add_zero, hf.deriv]
  exact (HasFDerivAt.comp_hasDerivAt s L.hasFDerivAt hf).deriv

/-- With coordinates ordered as position and time, the first time and second space
derivatives agree with `MetaMathlibExt.partialDeriv` after any continuous real-linear
projection to the reals, in particular the real or imaginary part. -/
theorem planeWave_partialDeriv (L : ℂ →L[ℝ] ℝ) (p : Fin 2 → ℝ) :
    let f := fun q : Fin 2 → ℝ => L (planeWave ε c₁ c₃ k (q 0) (q 1))
    partialDeriv f 1 p = L (deriv (planeWave ε c₁ c₃ k (p 0)) (p 1)) ∧
      partialDeriv (partialDeriv f 0) 0 p =
        L (deriv (deriv (fun y => planeWave ε c₁ c₃ k y (p 1))) (p 0)) := by
  intro f
  constructor
  · simpa [partialDeriv_spec, Pi.single_apply, f] using
      deriv_component L (hasDerivAt_time ε c₁ c₃ k (p 0) (p 1))
  · have h : partialDeriv f 0 =
        fun q => L (deriv (fun y => planeWave ε c₁ c₃ k y (q 1)) (q 0)) := by
      funext q
      simpa [partialDeriv_spec, Pi.single_apply, f] using
        deriv_component L (hasDerivAt_space ε c₁ c₃ k (q 0) (q 1))
    rw [h]
    simpa [partialDeriv_spec, Pi.single_apply] using
      deriv_component L (hasDerivAt_space_deriv ε c₁ c₃ k (p 0) (p 1))

/-- For real coefficients $c₁,c₃$ and $k^2 < ε$, the wave solves the complex
Ginzburg–Landau equation at every real position and time. The positive onset parameter
is explicit as in the model, although $k^2 < ε$ already implies $ε > 0$.

Source: M. C. Cross and P. C. Hohenberg,
[*Pattern formation outside of equilibrium*](https://authors.library.caltech.edu/records/kpr6z-ndm09),
*Reviews of Modern Physics* **65** (1993), 851–1112, §IV.A.1.c, p. 880,
(4.49)–(4.53b), specialised to one space dimension. (not read; unverified) -/
theorem planeWave_solution (_hε : 0 < ε) (hk : k ^ 2 < ε) :
    deriv (planeWave ε c₁ c₃ k x) t =
      ε * planeWave ε c₁ c₃ k x t +
        (1 + I * c₁) * deriv (deriv (fun y => planeWave ε c₁ c₃ k y t)) x -
        (1 - I * c₃) * (‖planeWave ε c₁ c₃ k x t‖ ^ 2 : ℝ) * planeWave ε c₁ c₃ k x t := by
  rw [(hasDerivAt_time ε c₁ c₃ k x t).deriv, (hasDerivAt_space_deriv ε c₁ c₃ k x t).deriv,
    norm_planeWave_sq ε c₁ c₃ k x t hk]
  unfold frequency
  push_cast
  ring

/-- At wave number zero the frequency is $-c₃ε$ and the wave is spatially uniform. -/
theorem planeWave_zero :
    frequency ε c₁ c₃ 0 = -c₃ * ε ∧ planeWave ε c₁ c₃ 0 x t = planeWave ε c₁ c₃ 0 0 t := by
  simp [frequency, planeWave]

end MathlibExt.Analysis.PDE.GinzburgLandau
