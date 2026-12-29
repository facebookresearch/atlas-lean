/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.ODE.ScalarLinearODE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness

/-!
# Time to first spike of a theta-modulated theta neuron

An excitatory theta neuron has a phase $\theta_E \in [-\pi, \pi)$ on the circle and spikes when
$\theta_E$ crosses $\pi$. A slow phase $\Theta(t) = \varepsilon\omega t - \pi$, with
$\Theta(0) = -\pi$, feeds it the input $I(t) = I_E + \lambda(1 + \cos\Theta(t))$, where $I_E$ is
a constant drive and $\lambda$ a coupling strength. Without inhibition the phase evolves by
$\theta_E' = (1 - \cos\theta_E) + I(t)(1 + \cos\theta_E)$. Phases are written here as real lifts
$\theta$ of $\theta_E$, so that a spike is a time at which $\theta$ is an odd multiple of $\pi$.

Fontolan, Krupa, Hyafil and Gutkin compute the first spike time of an intrinsically oscillating
cell ($I_E > 0$) by turning the model into the Mathieu equation. The theorems below state the
steps of that computation; they hold for all real $I_E$ and $\lambda$, with no sign condition.
For the slow parameter they assume $\varepsilon\omega \neq 0$ where the Mathieu time
$z = \varepsilon\omega t / 2$ is used, and $\varepsilon\omega > 0$ for first positive times.

## Main definitions

* `drive I_E lam ε ω`: the input $I(t) = I_E + \lambda(1 + \cos(\varepsilon\omega t - \pi))$.
* `IsPhase I θ`: the real function $\theta$ solves the theta-neuron equation with input $I$.
* `IsSpike θ t`: $\theta(t)$ is an odd multiple of $\pi$.
* `SolvesLinear Q u`: the real function $u$ solves $u'' = -Q u$.

## Main results

* `hasDerivAt_tan_half`: away from spikes, $V = \tan(\theta/2)$ solves the quadratic
  integrate-and-fire equation $V' = V^2 + I$.
* `hasDerivAt_two_mul_arctan`: conversely, where $V' = V^2 + I$, the phase $2\arctan V$ solves
  the theta-neuron equation.
* `tendsto_tan_half_of_isSpike`: at a spike, $V$ tends to $+\infty$ from the left and to
  $-\infty$ from the right.
* `hasDerivAt_neg_div_iff`: where $u \neq 0$, $V = -u'/u$ solves $V' = V^2 + I(t)$ if and only
  if $u'' = -I(t)\,u$.
* `solvesLinear_drive_iff_mathieu`: $u'' = -I(t)\,u$ if and only if
  $w(z) = u(2z/(\varepsilon\omega))$ solves the Mathieu equation $w'' = -(a - 2q\cos 2z)\,w$.
* `isSpike_iff_eq_zero`: for a phase starting at the reset, the spike times are the zeros of a
  solution $u$ of $u'' = -I(t)\,u$ with $u(0) = 0$ and $u'(0) \neq 0$, and $\tan(\theta/2) = -u'/u$
  at the other times.
* `isSpike_iff_mathieu_eq_zero`: the same in the Mathieu time, with the first positive spike time
  matching the first positive zero.

## Implementation notes

* A phase is a real function solving the model at every real time, so that spikes need no
  reset; the circle phase $\theta_E$ is its reduction modulo $2\pi$ into $[-\pi, \pi)$.
* Derivatives are Mathlib's `HasDerivAt`; `SolvesLinear` asks for $u$ to be differentiable at
  every time with its derivative function `deriv u` differentiable there.
* `SolvesLinear Q u` keeps the source's form $u'' = -Q u$. It is the homogeneous scalar linear
  equation of order $2$ with coefficients $(Q, 0, 1)$ on $\mathbb{R}$, that is
  `MathlibExt.Analysis.ODE.IsHomogeneousScalarLinearODESolution Set.univ 2 ![Q, 0, 1] u`; the
  theorem `solvesLinear_iff_isHomogeneousScalarLinearODESolution` states the equivalence.
* The slow-passage results of the source for the excitable cell ($I_E < 0 < 2\lambda + I_E$) are
  not stated here.

## References

* [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma Coupled
  Neural Oscillators* (Sect. 2, Eq. (1); Sect. 3, Eqs. (2)–(7))][fontolan2013analytical]
-/

public noncomputable section

open Filter Set Topology Real

namespace Domains.Biology.Neuroscience.ThetaModulatedThetaNeuron

/-- **Input to the theta-modulated cell.** For real numbers $I_E$ (the constant drive),
$\lambda$ (the coupling strength), $\varepsilon$ and $\omega$ (the slow phase
$\Theta(t) = \varepsilon\omega t - \pi$ has angular velocity $\varepsilon\omega$ and starts at
$\Theta(0) = -\pi$), the input at time $t$ is
$I(t) = I_E + \lambda(1 + \cos(\varepsilon\omega t - \pi))$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, Eq. (3))][fontolan2013analytical]. -/
def drive (I_E lam ε ω t : ℝ) : ℝ := I_E + lam * (1 + cos (ε * ω * t - π))

-- Unfolds `drive`.
theorem drive_def (I_E lam ε ω t : ℝ) :
    drive I_E lam ε ω t = I_E + lam * (1 + cos (ε * ω * t - π)) := by
  rw [drive]

/-- **Phase of a theta neuron with a time-dependent input.** For a real function $I$ (the input),
a real function $\theta$ is a phase of the theta neuron if at every time $t$ it has derivative
$\theta'(t) = (1 - \cos\theta(t)) + I(t)(1 + \cos\theta(t))$. The function $\theta$ is a real
lift of the circle phase $\theta_E \in [-\pi, \pi)$, which is $\theta$ reduced modulo $2\pi$
into $[-\pi, \pi)$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 2, Eq. (1) with no inhibitory input; Sect. 3, before
Eq. (3))][fontolan2013analytical]. -/
def IsPhase (I θ : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt θ (1 - cos (θ t) + I t * (1 + cos (θ t))) t

-- Unfolds `IsPhase`.
theorem isPhase_iff {I θ : ℝ → ℝ} :
    IsPhase I θ ↔ ∀ t, HasDerivAt θ (1 - cos (θ t) + I t * (1 + cos (θ t))) t := by
  rw [IsPhase]

/-- **Spike of a lifted theta-neuron phase.** For a real function $\theta$ (a real lift of the
circle phase $\theta_E \in [-\pi, \pi)$) and a time $t$, the phase spikes at $t$ if
$\theta(t) = (2k + 1)\pi$ for an integer $k$, that is, if the circle phase $\theta_E$ is at
the point $\pi \equiv -\pi$ of the circle.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 2, before Eq. (1))][fontolan2013analytical]. -/
def IsSpike (θ : ℝ → ℝ) (t : ℝ) : Prop := ∃ k : ℤ, θ t = (2 * k + 1) * π

-- Unfolds `IsSpike`.
theorem isSpike_iff {θ : ℝ → ℝ} {t : ℝ} : IsSpike θ t ↔ ∃ k : ℤ, θ t = (2 * k + 1) * π := by
  rw [IsSpike]

/-- **Solution of a linear second-order equation $u'' = -Q u$.** For real functions $Q$ and $u$,
$u$ solves $u'' = -Q u$ if at every time $t$ the function $u$ has derivative $u'(t)$, where $u'$
is the derivative function of $u$, and $u'$ has derivative $-Q(t)\,u(t)$ at $t$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, Eqs. (5) and (7))][fontolan2013analytical]. -/
def SolvesLinear (Q u : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt u (deriv u t) t ∧ HasDerivAt (deriv u) (-(Q t * u t)) t

-- Unfolds `SolvesLinear`.
theorem solvesLinear_iff {Q u : ℝ → ℝ} :
    SolvesLinear Q u ↔ ∀ t, HasDerivAt u (deriv u t) t ∧ HasDerivAt (deriv u) (-(Q t * u t)) t := by
  rw [SolvesLinear]

-- `SolvesLinear Q u` is main's homogeneous scalar linear equation of order two with coefficients
-- `(Q, 0, 1)` on `ℝ`.
theorem solvesLinear_iff_isHomogeneousScalarLinearODESolution {Q u : ℝ → ℝ} :
    SolvesLinear Q u ↔
      MathlibExt.Analysis.ODE.IsHomogeneousScalarLinearODESolution Set.univ 2 ![Q, 0, 1] u := by
  have h2 : iteratedDeriv 2 u = deriv (deriv u) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [SolvesLinear]
  constructor
  · intro h
    refine ⟨⟨isOpen_univ, ordConnected_univ, by norm_num, 0, mem_univ 0, by simp⟩,
      fun m hm ↦ ?_, fun t _ ↦ ?_⟩
    · interval_cases m
      · rw [iteratedDeriv_zero]
        exact fun t _ ↦ (h t).1.differentiableAt.differentiableWithinAt
      · rw [iteratedDeriv_one]
        exact fun t _ ↦ (h t).2.differentiableAt.differentiableWithinAt
    · simp [Fin.sum_univ_succ, h2, (h t).2.deriv]
  · rintro ⟨-, hdiff, heq⟩ t
    have hu : DifferentiableAt ℝ u t := by
      have h0 := hdiff 0 (by norm_num)
      rw [iteratedDeriv_zero] at h0
      exact h0.differentiableAt univ_mem
    have hu' : DifferentiableAt ℝ (deriv u) t := by
      have h1 := hdiff 1 (by norm_num)
      rw [iteratedDeriv_one] at h1
      exact h1.differentiableAt univ_mem
    refine ⟨hu.hasDerivAt, ?_⟩
    have ht := heq t (mem_univ t)
    simp [Fin.sum_univ_succ, h2] at ht
    refine hu'.hasDerivAt.congr_deriv ?_
    linarith

private lemma cos_half_eq_zero_iff {θ : ℝ → ℝ} {t : ℝ} : cos (θ t / 2) = 0 ↔ IsSpike θ t := by
  rw [Real.cos_eq_zero_iff, IsSpike]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

/-- **Theta neuron to quadratic integrate-and-fire.** Let $I$ be a real function and $\theta$ a
phase of the theta neuron with input $I$, so that
$\theta'(t) = (1 - \cos\theta(t)) + I(t)(1 + \cos\theta(t))$ at every time $t$. At every time
$t$ with $\cos(\theta(t)/2) \neq 0$ (that is, at every time that is not a spike), the function
$V(s) = \tan(\theta(s)/2)$ has derivative $V(t)^2 + I(t)$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, Eq. (2))][fontolan2013analytical], for the input
$I(t) = I_E + \lambda(1 + \cos\Theta(t))$; the statement for every real input is derived here. -/
theorem hasDerivAt_tan_half {I θ : ℝ → ℝ} (hθ : IsPhase I θ) {t : ℝ}
    (ht : cos (θ t / 2) ≠ 0) :
    HasDerivAt (fun s ↦ tan (θ s / 2)) (tan (θ t / 2) ^ 2 + I t) t := by
  refine ((Real.hasDerivAt_tan ht).comp t ((hθ t).div_const 2)).congr_deriv ?_
  have hc : cos (θ t) = 2 * cos (θ t / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  have hsc := Real.sin_sq_add_cos_sq (θ t / 2)
  rw [hc, Real.tan_eq_sin_div_cos]
  field_simp
  linear_combination (-2 : ℝ) * hsc

/-- **Quadratic integrate-and-fire to theta neuron.** Let $I$ and $V$ be real functions and $t$ a
time at which $V$ has derivative $V(t)^2 + I(t)$. Then the function $\theta(s) = 2\arctan V(s)$,
the phase in $(-\pi, \pi)$ with $\tan(\theta(s)/2) = V(s)$, has derivative
$(1 - \cos\theta(t)) + I(t)(1 + \cos\theta(t))$ at $t$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, Eq. (2) and the reset conditions after
it)][fontolan2013analytical], for the input $I(t) = I_E + \lambda(1 + \cos\Theta(t))$; the
statement for every real input is derived here. -/
theorem hasDerivAt_two_mul_arctan {I V : ℝ → ℝ} {t : ℝ} (hV : HasDerivAt V (V t ^ 2 + I t) t) :
    HasDerivAt (fun s ↦ 2 * arctan (V s))
      (1 - cos (2 * arctan (V t)) + I t * (1 + cos (2 * arctan (V t)))) t := by
  refine (((Real.hasDerivAt_arctan (V t)).comp t hV).const_mul 2).congr_deriv ?_
  have hc : cos (2 * arctan (V t)) = 2 / (1 + V t ^ 2) - 1 := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    ring
  have hpos : 0 < 1 + V t ^ 2 := by positivity
  rw [hc]
  field_simp
  ring

/-- **Reset of the quadratic integrate-and-fire variable at a spike.** Let $I$ be a real function
and $\theta$ a phase of the theta neuron with input $I$. At a spike time $t_0$ (with
$\theta(t_0)$ an odd multiple of $\pi$), the function $V(t) = \tan(\theta(t)/2)$ tends to
$+\infty$ as $t$ tends to $t_0$ from the left and to $-\infty$ as $t$ tends to $t_0$ from the
right.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, reset conditions after Eq. (2))][fontolan2013analytical],
for the input $I(t) = I_E + \lambda(1 + \cos\Theta(t))$; the statement for every real input is
derived here. -/
theorem tendsto_tan_half_of_isSpike {I θ : ℝ → ℝ} (hθ : IsPhase I θ) {t₀ : ℝ}
    (h : IsSpike θ t₀) :
    Tendsto (fun t ↦ tan (θ t / 2)) (𝓝[<] t₀) atTop ∧
      Tendsto (fun t ↦ tan (θ t / 2)) (𝓝[>] t₀) atBot := by
  obtain ⟨k, hk⟩ := h
  have hcos : cos (θ t₀) = -1 := by
    rw [hk, show (2 * (k : ℝ) + 1) * π = k * (2 * π) + π by ring]
    exact Real.cos_int_mul_two_pi_add_pi k
  have hd : HasDerivAt θ 2 t₀ := by
    have := hθ t₀
    rw [hcos] at this
    convert this using 1
    ring
  have hslope : ∀ᶠ t in 𝓝[≠] t₀, 0 < slope θ t₀ t :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds two_pos)
  have hcont : Tendsto θ (𝓝 t₀) (𝓝 (θ t₀)) := hd.continuousAt.tendsto
  constructor
  · have hlt : ∀ᶠ t in 𝓝[<] t₀, θ t < θ t₀ := by
      filter_upwards [nhdsWithin_mono t₀ (fun _ hx ↦ ne_of_lt hx) hslope,
        self_mem_nhdsWithin] with t hpos (ht : t < t₀)
      rw [slope_def_field] at hpos
      rcases div_pos_iff.mp hpos with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    have hlim : Tendsto (fun t ↦ θ t / 2 - k * π) (𝓝[<] t₀) (𝓝[<] (π / 2)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Tendsto (fun t ↦ θ t / 2 - k * π) (𝓝[<] t₀) (𝓝 (θ t₀ / 2 - k * π)) :=
          ((hcont.mono_left nhdsWithin_le_nhds).div_const 2).sub_const _
        convert h1 using 2
        rw [hk]
        ring
      · filter_upwards [hlt] with t ht
        rw [mem_Iio]
        have : θ t₀ / 2 - k * π = π / 2 := by rw [hk]; ring
        linarith
    refine (Real.tendsto_tan_pi_div_two.comp hlim).congr fun t ↦ ?_
    exact Real.tan_sub_int_mul_pi _ k
  · have hgt : ∀ᶠ t in 𝓝[>] t₀, θ t₀ < θ t := by
      filter_upwards [nhdsWithin_mono t₀ (fun _ hx ↦ ne_of_gt hx) hslope,
        self_mem_nhdsWithin] with t hpos (ht : t₀ < t)
      rw [slope_def_field] at hpos
      rcases div_pos_iff.mp hpos with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    have hlim : Tendsto (fun t ↦ θ t / 2 - ((k + 1 : ℤ) : ℝ) * π) (𝓝[>] t₀)
        (𝓝[>] (-(π / 2))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Tendsto (fun t ↦ θ t / 2 - ((k + 1 : ℤ) : ℝ) * π) (𝓝[>] t₀)
            (𝓝 (θ t₀ / 2 - ((k + 1 : ℤ) : ℝ) * π)) :=
          ((hcont.mono_left nhdsWithin_le_nhds).div_const 2).sub_const _
        convert h1 using 2
        rw [hk]
        push_cast
        ring
      · filter_upwards [hgt] with t ht
        rw [mem_Ioi]
        have : θ t₀ / 2 - ((k + 1 : ℤ) : ℝ) * π = -(π / 2) := by rw [hk]; push_cast; ring
        linarith
    refine (Real.tendsto_tan_neg_pi_div_two.comp hlim).congr fun t ↦ ?_
    exact Real.tan_sub_int_mul_pi _ (k + 1)

/-- **Linearization of the quadratic integrate-and-fire equation.** Let $I_E$, $\lambda$,
$\varepsilon$, $\omega$ be real numbers and $I(t) = I_E + \lambda(1 + \cos(\varepsilon\omega t -
\pi))$. Let $u$ be a real function, $u'$ its derivative function, and $t$ a time with
$u(t) \neq 0$ at which $u$ has derivative $u'(t)$ and $u'$ has derivative $u''$. Then
$V(s) = -u'(s)/u(s)$ has derivative $V(t)^2 + I(t)$ at $t$ if and only if $u'' = -I(t)\,u(t)$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, Eqs. (3)–(5))][fontolan2013analytical], for $I_E > 0$; the
statement for every real $I_E$ and $\lambda$ is derived here. -/
theorem hasDerivAt_neg_div_iff {I_E lam ε ω : ℝ} {u : ℝ → ℝ} {t u'' : ℝ}
    (hu : HasDerivAt u (deriv u t) t) (hu' : HasDerivAt (deriv u) u'' t) (h0 : u t ≠ 0) :
    HasDerivAt (fun s ↦ -deriv u s / u s) ((-deriv u t / u t) ^ 2 + drive I_E lam ε ω t) t ↔
      u'' = -(drive I_E lam ε ω t * u t) := by
  have hV : HasDerivAt (fun s ↦ -deriv u s / u s)
      ((-u'' * u t - -deriv u t * deriv u t) / u t ^ 2) t := hu'.neg.div hu h0
  constructor
  · intro h
    have h' := hV.unique h
    field_simp at h'
    have h'' : u t * (u'' + drive I_E lam ε ω t * u t) = 0 := by linear_combination -h'
    linear_combination (mul_eq_zero.mp h'').resolve_left h0
  · intro h
    convert hV using 1
    rw [h]
    field_simp
    ring

private lemma SolvesLinear.comp_mul {Q u : ℝ → ℝ} (h : SolvesLinear Q u) (c : ℝ) :
    SolvesLinear (fun z ↦ c ^ 2 * Q (c * z)) (fun z ↦ u (c * z)) := by
  have hd : ∀ z, HasDerivAt (fun z ↦ u (c * z)) (deriv u (c * z) * c) z := fun z ↦
    ((h (c * z)).1.comp z ((hasDerivAt_id' z).const_mul c)).congr_deriv (by ring)
  have hdd : deriv (fun z ↦ u (c * z)) = fun z ↦ deriv u (c * z) * c :=
    funext fun z ↦ (hd z).deriv
  intro z
  refine ⟨by rw [hdd]; exact hd z, ?_⟩
  rw [hdd]
  exact (((h (c * z)).2.comp z ((hasDerivAt_id' z).const_mul c)).mul_const c).congr_deriv
    (by beta_reduce; ring)

/-- **The Mathieu form of the linearized equation.** Let $I_E$, $\lambda$, $\varepsilon$, $\omega$
be real numbers with $\varepsilon\omega \neq 0$, let
$I(t) = I_E + \lambda(1 + \cos(\varepsilon\omega t - \pi))$, and let
$a = 4(I_E + \lambda)/(\varepsilon\omega)^2$ and $q = 2\lambda/(\varepsilon\omega)^2$. A real
function $u$ solves $u'' = -I(t)\,u$ if and only if the function
$w(z) = u(2z/(\varepsilon\omega))$ of the Mathieu time $z = \varepsilon\omega t/2$ solves the
Mathieu equation $w'' = -(a - 2q\cos 2z)\,w$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, Eqs. (5)–(7))][fontolan2013analytical], for $I_E > 0$; the
statement for every real $I_E$ and $\lambda$ is derived here. -/
theorem solvesLinear_drive_iff_mathieu {I_E lam ε ω : ℝ} (hεω : ε * ω ≠ 0) {u : ℝ → ℝ} :
    SolvesLinear (drive I_E lam ε ω) u ↔
      SolvesLinear
        (fun z ↦ 4 * (I_E + lam) / (ε * ω) ^ 2 - 2 * (2 * lam / (ε * ω) ^ 2) * cos (2 * z))
        (fun z ↦ u (2 * z / (ε * ω))) := by
  have hε : ε ≠ 0 := left_ne_zero_of_mul hεω
  have hω : ω ≠ 0 := right_ne_zero_of_mul hεω
  constructor
  · intro h
    convert h.comp_mul (2 / (ε * ω)) using 1
    · funext z
      rw [drive, show ε * ω * (2 / (ε * ω) * z) - π = 2 * z - π by field_simp, Real.cos_sub_pi]
      field_simp
      ring
    · funext z
      congr 1
      field_simp
  · intro h
    convert h.comp_mul (ε * ω / 2) using 1
    · funext t
      rw [drive, Real.cos_sub_pi, show 2 * (ε * ω / 2 * t) = ε * ω * t by ring]
      field_simp
      ring
    · funext t
      congr 1
      field_simp

private lemma continuous_drive (I_E lam ε ω : ℝ) : Continuous (drive I_E lam ε ω) := by
  rw [show drive I_E lam ε ω = fun t ↦ I_E + lam * (1 + cos (ε * ω * t - π)) from
    funext (drive_def I_E lam ε ω)]
  fun_prop

-- For a continuous input, `u sin(θ/2) + u' cos(θ/2)` vanishes and `u cos(θ/2) - u' sin(θ/2)`
-- does not.
private lemma rotated_of_continuous {I θ u : ℝ → ℝ} (hI : Continuous I)
    (hθ : IsPhase I θ) (hθ0 : θ 0 = -π) (hu : SolvesLinear I u) (hu0 : u 0 = 0)
    (hu0' : deriv u 0 ≠ 0) (t : ℝ) :
    u t * sin (θ t / 2) + deriv u t * cos (θ t / 2) = 0 ∧
      u t * cos (θ t / 2) - deriv u t * sin (θ t / 2) ≠ 0 := by
  -- the derivatives of `sin (θ / 2)` and `cos (θ / 2)`, and the double-angle identities
  have hs : ∀ t, HasDerivAt (fun s ↦ sin (θ s / 2))
      (cos (θ t / 2) * ((1 - cos (θ t) + I t * (1 + cos (θ t))) / 2)) t :=
    fun t ↦ ((hθ t).div_const 2).sin
  have hc : ∀ t, HasDerivAt (fun s ↦ cos (θ s / 2))
      (-sin (θ t / 2) * ((1 - cos (θ t) + I t * (1 + cos (θ t))) / 2)) t :=
    fun t ↦ ((hθ t).div_const 2).cos
  have hcos : ∀ t, cos (θ t) = cos (θ t / 2) ^ 2 - sin (θ t / 2) ^ 2 := fun t ↦ by
    rw [← Real.cos_two_mul']
    ring_nf
  have hsc : ∀ t, sin (θ t / 2) ^ 2 + cos (θ t / 2) ^ 2 = 1 := fun t ↦
    Real.sin_sq_add_cos_sq _
  -- `Q = u sin(θ/2) + u' cos(θ/2)` solves a scalar linear equation and vanishes at `0`
  set Q : ℝ → ℝ := fun t ↦ u t * sin (θ t / 2) + deriv u t * cos (θ t / 2) with hQdef
  have hQ' : ∀ t, HasDerivAt Q ((1 - I t) * sin (θ t / 2) * cos (θ t / 2) * Q t) t := fun t ↦ by
    have := (((hu t).1.mul (hs t)).add ((hu t).2.mul (hc t)))
    convert this using 1
    rw [hcos t]
    simp only [hQdef]
    linear_combination ((1 - I t) * (deriv u t * sin (θ t / 2) + u t * cos (θ t / 2)) / 2) *
      hsc t
  have hQ0 : Q 0 = 0 := by
    simp only [hQdef, hθ0, hu0, zero_mul, zero_add, neg_div, Real.cos_neg, Real.cos_pi_div_two,
      mul_zero]
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ t).continuousAt
  have hgQ : Continuous fun t ↦ (1 - I t) * sin (θ t / 2) * cos (θ t / 2) := by fun_prop
  have hQt : ∀ t, Q t = 0 := fun t ↦
    MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_univ hgQ.continuousOn
      (fun t _ ↦ hQ' t) (mem_univ 0) hQ0 t (mem_univ t)
  refine ⟨hQt t, ?_⟩
  -- `P = u cos(θ/2) - u' sin(θ/2)` solves a scalar linear equation and is `u'(0) ≠ 0` at `0`
  set P : ℝ → ℝ := fun t ↦ u t * cos (θ t / 2) - deriv u t * sin (θ t / 2) with hPdef
  have hP' : ∀ t, HasDerivAt P ((I t - 1) * sin (θ t / 2) * cos (θ t / 2) * P t) t := fun t ↦ by
    have := (((hu t).1.mul (hc t)).sub ((hu t).2.mul (hs t)))
    convert this using 1
    have hq := hQt t
    rw [hcos t]
    simp only [hQdef, hPdef] at hq ⊢
    linear_combination (-((1 - I t) * (u t * sin (θ t / 2) - deriv u t * cos (θ t / 2)) / 2)) *
      hsc t - (1 - I t) * (cos (θ t / 2) ^ 2 - sin (θ t / 2) ^ 2) * hq
  have hP0 : P 0 = deriv u 0 := by
    simp only [hPdef, hθ0, hu0, zero_mul, zero_sub, neg_div, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  intro hPt
  have hgP : Continuous fun t ↦ (I t - 1) * sin (θ t / 2) * cos (θ t / 2) := by fun_prop
  have hP0' := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_univ hgP.continuousOn
    (fun t _ ↦ hP' t) (mem_univ t) hPt 0 (mem_univ 0)
  exact hu0' (hP0 ▸ hP0')

/-- **Spike times are the zeros of the linearized solution.** Let $I_E$, $\lambda$,
$\varepsilon$, $\omega$ be real numbers and $I(t) = I_E + \lambda(1 + \cos(\varepsilon\omega t -
\pi))$. Let $\theta$ be a phase of the theta neuron with input $I$ (at every real time) that
starts at the reset, $\theta(0) = -\pi$, and let $u$ solve $u'' = -I(t)\,u$ with $u(0) = 0$ and
$u'(0) \neq 0$. Then at every time $t$, the phase spikes at $t$ (that is, $\theta(t)$ is an odd
multiple of $\pi$) if and only if $u(t) = 0$; and if $u(t) \neq 0$, then
$\tan(\theta(t)/2) = -u'(t)/u(t)$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, Eq. (4) and the paragraph after the display of
$u(z)$)][fontolan2013analytical], for $I_E > 0$; the statement for every real $I_E$ and
$\lambda$ is derived here. -/
theorem isSpike_iff_eq_zero {I_E lam ε ω : ℝ} {θ u : ℝ → ℝ}
    (hθ : IsPhase (drive I_E lam ε ω) θ) (hθ0 : θ 0 = -π)
    (hu : SolvesLinear (drive I_E lam ε ω) u) (hu0 : u 0 = 0) (hu0' : deriv u 0 ≠ 0) (t : ℝ) :
    (IsSpike θ t ↔ u t = 0) ∧ (u t ≠ 0 → tan (θ t / 2) = -deriv u t / u t) := by
  obtain ⟨hQ, hP⟩ := rotated_of_continuous (continuous_drive I_E lam ε ω) hθ hθ0 hu hu0 hu0' t
  have hsc := Real.sin_sq_add_cos_sq (θ t / 2)
  have hu_eq : u t = (u t * cos (θ t / 2) - deriv u t * sin (θ t / 2)) * cos (θ t / 2) := by
    linear_combination sin (θ t / 2) * hQ - u t * hsc
  constructor
  · rw [← cos_half_eq_zero_iff]
    constructor
    · intro hc
      rw [hu_eq, hc, mul_zero]
    · intro h0
      rw [hu_eq] at h0
      exact (mul_eq_zero.mp h0).resolve_left hP
  · intro hne
    have hc : cos (θ t / 2) ≠ 0 := by
      intro hc
      apply hne
      rw [hu_eq, hc, mul_zero]
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hne]
    linear_combination hQ

/-- **First spike time from the least positive zero of the Mathieu solution.** Let $I_E$, $\lambda$,
$\varepsilon$, $\omega$ be real numbers with $\varepsilon\omega > 0$, let
$I(t) = I_E + \lambda(1 + \cos(\varepsilon\omega t - \pi))$, and let
$a = 4(I_E + \lambda)/(\varepsilon\omega)^2$ and $q = 2\lambda/(\varepsilon\omega)^2$. Let
$\theta$ be a phase of the theta neuron with input $I$ (at every real time) with
$\theta(0) = -\pi$, and let $w$ solve the Mathieu equation $w'' = -(a - 2q\cos 2z)\,w$ with
$w(0) = 0$ and $w'(0) \neq 0$. Then the phase spikes at a time $t$ if and only if
$w(\varepsilon\omega t/2) = 0$; and a time $T$ is the least positive spike time if and only if
$\varepsilon\omega T/2$ is the least positive zero of $w$.

Source: [L. Fontolan, M. Krupa, A. Hyafil and B. Gutkin, *Analytical Insights on Theta-Gamma
Coupled Neural Oscillators* (Sect. 3, Eqs. (6)–(7) and the paragraph after the display of
$u(z)$)][fontolan2013analytical], for $I_E > 0$; the statement for every real $I_E$ and
$\lambda$ is derived here. -/
theorem isSpike_iff_mathieu_eq_zero {I_E lam ε ω : ℝ} (hεω : 0 < ε * ω) {θ w : ℝ → ℝ}
    (hθ : IsPhase (drive I_E lam ε ω) θ) (hθ0 : θ 0 = -π)
    (hw : SolvesLinear
      (fun z ↦ 4 * (I_E + lam) / (ε * ω) ^ 2 - 2 * (2 * lam / (ε * ω) ^ 2) * cos (2 * z)) w)
    (hw0 : w 0 = 0) (hw0' : deriv w 0 ≠ 0) :
    (∀ t, IsSpike θ t ↔ w (ε * ω * t / 2) = 0) ∧
      ∀ T, IsLeast {t | 0 < t ∧ IsSpike θ t} T ↔
        IsLeast {z | 0 < z ∧ w z = 0} (ε * ω * T / 2) := by
  have hε : ε ≠ 0 := left_ne_zero_of_mul hεω.ne'
  have hω : ω ≠ 0 := right_ne_zero_of_mul hεω.ne'
  have hwu : (fun z ↦ w (ε * ω * (2 * z / (ε * ω)) / 2)) = w := funext fun z ↦ by
    congr 1
    field_simp
  have hu : SolvesLinear (drive I_E lam ε ω) (fun t ↦ w (ε * ω * t / 2)) := by
    refine (solvesLinear_drive_iff_mathieu hεω.ne').mpr ?_
    show SolvesLinear _ (fun z ↦ w (ε * ω * (2 * z / (ε * ω)) / 2))
    rw [hwu]
    exact hw
  have h1 : HasDerivAt (fun t : ℝ ↦ ε * ω * t / 2) (ε * ω / 2) 0 :=
    (((hasDerivAt_id' 0).const_mul (ε * ω)).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt w (deriv w 0) (ε * ω * 0 / 2) := by
    rw [mul_zero, zero_div]
    exact (hw 0).1
  have hud : HasDerivAt (fun t ↦ w (ε * ω * t / 2)) (deriv w 0 * (ε * ω / 2)) 0 :=
    h2.comp 0 h1
  have hu0' : deriv (fun t ↦ w (ε * ω * t / 2)) 0 ≠ 0 := by
    rw [hud.deriv]
    exact mul_ne_zero hw0' (by positivity)
  have hu0 : (fun t ↦ w (ε * ω * t / 2)) 0 = 0 := by
    simpa using hw0
  have hspike : ∀ t, IsSpike θ t ↔ w (ε * ω * t / 2) = 0 := fun t ↦
    (isSpike_iff_eq_zero hθ hθ0 hu hu0 hu0' t).1
  refine ⟨hspike, fun T ↦ ?_⟩
  have hpos : ∀ t, 0 < t ↔ 0 < ε * ω * t / 2 := fun t ↦ by
    constructor
    · intro ht; positivity
    · intro ht
      by_contra h
      have : ε * ω * t / 2 ≤ 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos hεω.le (not_lt.mp h)
        linarith
      linarith
  have hmono : ∀ t s, t ≤ s ↔ ε * ω * t / 2 ≤ ε * ω * s / 2 := fun t s ↦ by
    constructor
    · intro h; gcongr
    · intro h
      have := (mul_le_mul_iff_of_pos_left hεω).mp (by linarith : ε * ω * t ≤ ε * ω * s)
      exact this
  have hinv : ∀ z, ε * ω * (2 * z / (ε * ω)) / 2 = z := fun z ↦ by
    field_simp
  constructor
  · rintro ⟨⟨hT, hTs⟩, hlb⟩
    refine ⟨⟨(hpos T).mp hT, (hspike T).mp hTs⟩, fun z ⟨hz, hwz⟩ ↦ ?_⟩
    have hmem : 2 * z / (ε * ω) ∈ {t | 0 < t ∧ IsSpike θ t} := by
      refine ⟨(hpos _).mpr (by rw [hinv]; exact hz), (hspike _).mpr (by rw [hinv]; exact hwz)⟩
    have := (hmono _ _).mp (hlb hmem)
    rwa [hinv] at this
  · rintro ⟨⟨hT, hTs⟩, hlb⟩
    refine ⟨⟨(hpos T).mpr hT, (hspike T).mpr hTs⟩, fun t ⟨ht, hts⟩ ↦ ?_⟩
    exact (hmono _ _).mpr (hlb ⟨(hpos t).mp ht, (hspike t).mp hts⟩)

end Domains.Biology.Neuroscience.ThetaModulatedThetaNeuron
