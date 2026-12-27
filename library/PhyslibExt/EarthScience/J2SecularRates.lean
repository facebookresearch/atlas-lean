/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secular motion of an elliptic orbit around an oblate planet

## i. Overview

The disturbing function is the quadrupole part of the positive geopotential.
We integrate over eccentric anomaly with the Jacobian for mean anomaly.
The first-order secular rates come from Lagrange's planetary equations.
A separate result treats one long-period harmonic in Brouwer's second-order
elimination procedure. The singularity concerns that procedure alone.

## ii. Key results

* `j2Averaged_eq` evaluates the integral without a change of anomaly.
* `brouwer_kozai_j2_critical_inclination` gives the angular rates and the two critical angles.
* `brouwer_elimination_iff` identifies the obstruction to eliminating the harmonic.

## iii. Table of contents

* A. Disturbing function and first-order rates
* B. Integration over eccentric anomaly
* C. Secular rates and critical inclination
* D. Long-period elimination

## iv. References

* [Y. Kozai, *The motion of a close earth satellite* (pp. 367–369, (1)–(7), and p. 372,
  first four displays)][kozai1959satellite].
* [D. Brouwer, *Solution of the problem of artificial satellite theory without drag*
  (p. 380, (12)–(13), p. 385, (29), (33)–(34), p. 396, coefficient table)][brouwer1959satellite].
  The conventions agree with $k_2=J_2R^2/2$ and $A_2=3J_2R^2/2$.
-/

open Real Set Filter
open scoped Topology

noncomputable section

namespace PhyslibExt.EarthScience.J2

/-! ## A. Disturbing function and first-order rates -/

/-- Quadrupole disturbing function per unit mass at distance $r$ with latitude sine $s_\phi$.
The intended distance is positive. The real expression gives zero at the origin.
Here $GM$ has units of length cubed per time squared, $R$ is the equatorial radius and
$J_2$ is dimensionless.

Source: [Y. Kozai, *The motion of a close earth satellite* (pp. 367–368,
(1)–(3))][kozai1959satellite]. -/
@[expose] public def j2Disturbing (GM J₂ R r sφ : ℝ) : ℝ :=
  -(GM * J₂ * R ^ 2 / r ^ 3) * ((3 * sφ ^ 2 - 1) / 2)

/-- Mean-anomaly average of the quadrupole disturbing function on an ellipse.
The integration variable is eccentric anomaly $E$, with $dM=(1-e\cos E)\,dE$.
Here $a$ is the semi-major axis, $e$ the eccentricity, $i$ the inclination and $\omega$
the argument of pericenter. Angles are in radians. The orbital interpretation uses
$a>0$ and $0<e<1$.

Source: [D. Brouwer, *Solution of the problem of artificial satellite theory without drag*
(p. 395, last displays for true anomaly and radius)][brouwer1959satellite]. -/
@[expose] public def j2Averaged (GM J₂ R a e i ω : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ E in (0 : ℝ)..(2 * Real.pi),
    j2Disturbing GM J₂ R (a * (1 - e * Real.cos E))
      (Real.sin i * (Real.sin ω * ((Real.cos E - e) / (1 - e * Real.cos E)) +
        Real.cos ω * (Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)))) *
      (1 - e * Real.cos E)

/-- First-order secular rate of the ascending node in radians per unit time.
The Lagrange formula assumes $GM,a>0$, $0<e<1$ and $0<i<\pi$.

Source: [Y. Kozai, *The motion of a close earth satellite* (p. 369, (7))][kozai1959satellite]. -/
@[expose] public def j2NodeRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  deriv (fun x => j2Averaged GM J₂ R a e x ω) i /
    (√(GM / a ^ 3) * a ^ 2 * √(1 - e ^ 2) * sin i)

/-- First-order secular rate of the argument of pericenter in radians per unit time.
The Lagrange formula assumes $GM,a>0$, $0<e<1$ and $0<i<\pi$.

Source: [Y. Kozai, *The motion of a close earth satellite* (p. 369, (7))][kozai1959satellite]. -/
@[expose] public def j2PericenterRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  √(1 - e ^ 2) / (√(GM / a ^ 3) * a ^ 2 * e) *
      deriv (fun x => j2Averaged GM J₂ R a x i ω) e -
    cos i / (√(GM / a ^ 3) * a ^ 2 * √(1 - e ^ 2) * sin i) *
      deriv (fun x => j2Averaged GM J₂ R a e x ω) i

/-- Secular mean-anomaly rate through first order, including the unperturbed Kepler term.
The Lagrange formula assumes $GM,a>0$ and $0<e<1$.

Source: [Y. Kozai, *The motion of a close earth satellite* (p. 369, (7))][kozai1959satellite]. -/
@[expose] public def j2MeanAnomalyRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  √(GM / a ^ 3) - 2 / (√(GM / a ^ 3) * a) * deriv (fun x => j2Averaged GM J₂ R x e i ω) a -
    (1 - e ^ 2) / (√(GM / a ^ 3) * a ^ 2 * e) * deriv (fun x => j2Averaged GM J₂ R a x i ω) e

/-! ## B. Integration over eccentric anomaly -/

private lemma gap_pos {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1) : 0 < 1 - e ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr he₁) (add_pos zero_lt_one he₀)]

-- A continuous lift of true anomaly. The arctangent denominator stays strictly positive.
private lemma anomaly_deriv {e η E : ℝ} (hη : 0 < η) (hsq : η ^ 2 = 1 - e ^ 2)
    (hd : 0 < 1 - e * cos E) :
    HasDerivAt (fun u => u + 2 * arctan (e * sin u / (η + (1 - e * cos u))))
      (η / (1 - e * cos E)) E := by
  have hD : HasDerivAt (fun u => 1 - e * cos u) (e * sin E) E := by
    refine (((hasDerivAt_cos E).const_mul e).const_sub 1).congr_deriv ?_
    ring
  have hh := add_pos hη hd
  have hden : 1 + (e * sin E / (η + (1 - e * cos E))) ^ 2 =
      2 * (1 + η) * (1 - e * cos E) / (η + (1 - e * cos E)) ^ 2 := by
    calc
      _ = ((η + (1 - e * cos E)) ^ 2 + (e * sin E) ^ 2) /
          (η + (1 - e * cos E)) ^ 2 := by
        rw [add_div, div_self (pow_ne_zero 2 hh.ne'), div_pow]
      _ = _ := by
        congr 1
        linear_combination hsq + e ^ 2 * sin_sq_add_cos_sq E
  have hnum : e * cos E * (η + (1 - e * cos E)) - e * sin E * (e * sin E) =
      (1 + η) * (η - (1 - e * cos E)) := by
    linear_combination -hsq - e ^ 2 * sin_sq_add_cos_sq E
  have h := (((hasDerivAt_sin E).const_mul e).fun_div (hD.const_add η) hh.ne').arctan
  refine ((hasDerivAt_id' E).fun_add (h.const_mul 2)).congr_deriv ?_
  rw [hden, hnum]
  field_simp <;> ring

-- Integrate the rotated latitude polynomial using X² + Z² = 1.
private lemma harmonic_deriv {F y X Z : ℝ → ℝ} {E e s A B x v : ℝ}
    (hF : HasDerivAt F v E) (hy : HasDerivAt y (x * v) E)
    (hX : HasDerivAt X (Z E * v) E) (hZ : HasDerivAt Z (-(X E) * v) E)
    (hu : X E ^ 2 + Z E ^ 2 = 1) (hx : A * X E + B * Z E = x) :
    HasDerivAt (fun t => (1 - 3 * s ^ 2 / 2) * F t + 3 * s ^ 2 / 2 * (X t * Z t) +
      e * (y t + s ^ 2 * (A * (3 * Z t - Z t ^ 3) - B * X t ^ 3)))
      (v * (1 + e * x) * (1 - 3 * s ^ 2 * X E ^ 2)) E := by
  have h₁ := (hF.const_mul (1 - 3 * s ^ 2 / 2)).fun_add
    ((hX.mul hZ).const_mul (3 * s ^ 2 / 2))
  have h₂ := (((hZ.const_mul 3).fun_sub (hZ.pow 3)).const_mul A).fun_sub
    ((hX.pow 3).const_mul B)
  refine (h₁.fun_add ((hy.fun_add (h₂.const_mul (s ^ 2))).const_mul e)).congr_deriv ?_
  norm_num
  linear_combination
    (3 * s ^ 2 / 2 + 3 * e * s ^ 2 * A * X E) * v * hu - 3 * e * s ^ 2 * v * X E ^ 2 * hx

/-- For every $a>0$ and $0<e<1$ the mean-anomaly average is independent of the argument
of pericenter. No sign assumption on the quadrupole coefficient is needed.

Source: [Y. Kozai, *The motion of a close earth satellite* (pp. 368–369, (5)–(6),
the term $R_1$)][kozai1959satellite]. The integral in eccentric anomaly is evaluated here. -/
public theorem j2Averaged_eq (GM J₂ R a e i ω : ℝ) (ha : 0 < a) (he₀ : 0 < e) (he₁ : e < 1) :
    j2Averaged GM J₂ R a e i ω =
      GM * J₂ * R ^ 2 * (3 * cos i ^ 2 - 1) / (4 * a ^ 3 * √(1 - e ^ 2) ^ 3) := by
  let η := √(1 - e ^ 2)
  let D (E : ℝ) := 1 - e * cos E
  let x (E : ℝ) := (cos E - e) / D E
  let y (E : ℝ) := η * sin E / D E
  let X (E : ℝ) := sin ω * x E + cos ω * y E
  let Z (E : ℝ) := cos ω * x E - sin ω * y E
  let F (E : ℝ) := E + 2 * arctan (e * sin E / (η + D E))
  let k := GM * J₂ * R ^ 2 / (2 * a ^ 3 * η ^ 3)
  let g (E : ℝ) := j2Disturbing GM J₂ R (a * D E) (sin i * X E) * D E
  let P (E : ℝ) := k * ((1 - 3 * sin i ^ 2 / 2) * F E +
    3 * sin i ^ 2 / 2 * (X E * Z E) + e * (y E + sin i ^ 2 *
      (sin ω * (3 * Z E - Z E ^ 3) - cos ω * X E ^ 3)))
  have hη : 0 < η := sqrt_pos_of_pos (gap_pos he₀ he₁)
  have hsq : η ^ 2 = 1 - e ^ 2 := sq_sqrt (gap_pos he₀ he₁).le
  have hD (E : ℝ) : 0 < D E :=
    sub_pos.mpr ((mul_le_of_le_one_right he₀.le (cos_le_one E)).trans_lt he₁)
  have hc : Continuous g := by
    unfold g j2Disturbing X x y D
    have hne (E : ℝ) : 1 - e * cos E ≠ 0 := (hD E).ne'
    have hpow (E : ℝ) : (a * (1 - e * cos E)) ^ 3 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero ha.ne' (hne E))
    fun_prop (disch := first | exact hne _ | exact hpow _)
  have hp (E : ℝ) : HasDerivAt P (g E) E := by
    have hd : HasDerivAt D (e * sin E) E := by
      refine (((hasDerivAt_cos E).const_mul e).const_sub 1).congr_deriv ?_
      ring
    have hx : HasDerivAt x (-(y E) * (η / D E)) E := by
      refine (((hasDerivAt_cos E).sub_const e).fun_div hd (hD E).ne').congr_deriv ?_
      have hu : -sin E * D E - (cos E - e) * (e * sin E) = -(η * sin E) * η := by
        unfold D
        linear_combination sin E * hsq
      unfold y
      rw [hu, ← neg_div, div_mul_div_comm, pow_two]
    have hy : HasDerivAt y (x E * (η / D E)) E := by
      refine (((hasDerivAt_sin E).const_mul η).fun_div hd (hD E).ne').congr_deriv ?_
      have hu : η * cos E * D E - η * sin E * (e * sin E) = (cos E - e) * η := by
        unfold D
        linear_combination -η * e * sin_sq_add_cos_sq E
      unfold x
      rw [hu, div_mul_div_comm, pow_two]
    have hX : HasDerivAt X (Z E * (η / D E)) E := by
      refine ((hx.const_mul (sin ω)).fun_add (hy.const_mul (cos ω))).congr_deriv ?_
      unfold Z
      ring
    have hZ : HasDerivAt Z (-(X E) * (η / D E)) E := by
      refine ((hx.const_mul (cos ω)).fun_sub (hy.const_mul (sin ω))).congr_deriv ?_
      unfold X
      ring
    have hu : x E ^ 2 + y E ^ 2 = 1 := by
      unfold x y
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 (hD E).ne')]
      unfold D
      linear_combination sin E ^ 2 * hsq + (1 - e ^ 2) * sin_sq_add_cos_sq E
    have hu' : X E ^ 2 + Z E ^ 2 = 1 := by
      unfold X Z
      linear_combination (x E ^ 2 + y E ^ 2) * sin_sq_add_cos_sq ω + hu
    have hrot : sin ω * X E + cos ω * Z E = x E := by
      unfold X Z
      linear_combination x E * sin_sq_add_cos_sq ω
    have hF : HasDerivAt F (η / D E) E := anomaly_deriv hη hsq (hD E)
    have h := harmonic_deriv (e := e) (s := sin i) hF hy hX hZ hu' hrot
    refine (h.const_mul k).congr_deriv ?_
    have he : 1 + e * x E = η ^ 2 / D E := by
      have hu : η ^ 2 = D E + e * (cos E - e) := by
        unfold D
        rw [hsq]
        ring
      unfold x
      rw [hu, add_div, div_self (hD E).ne', mul_div_assoc]
    rw [he]
    unfold g k j2Disturbing
    have hn := (hD E).ne'
    field_simp
    ring
  change 1 / (2 * π) * (∫ E in (0 : ℝ)..(2 * π), g E) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun E _ => hp E) (hc.intervalIntegrable _ _)]
  have hp' : P (2 * π) - P 0 = k * ((1 - 3 * sin i ^ 2 / 2) * (2 * π)) := by
    simp [P, F, X, Z, x, y, D]
    ring
  rw [hp']
  change _ = GM * J₂ * R ^ 2 * (3 * cos i ^ 2 - 1) / (4 * a ^ 3 * η ^ 3)
  rw [show 1 - 3 * sin i ^ 2 / 2 = (3 * cos i ^ 2 - 1) / 2 by
    linear_combination -3 / 2 * sin_sq_add_cos_sq i]
  unfold k
  field_simp <;> ring

/-! ## C. Secular rates and critical inclination -/

private lemma apsidal_partial (GM J₂ R a e i ω : ℝ) (ha : 0 < a) (he₀ : 0 < e) (he₁ : e < 1) :
    deriv (fun x => j2Averaged GM J₂ R a e i x) ω = 0 := by
  simp only [j2Averaged_eq GM J₂ R a e i _ ha he₀ he₁, deriv_const]

/-- For $a>0$ and $0<e<1$ the first-order Lagrange expressions for the rates of
semi-major axis, eccentricity and inclination all vanish. The mean-anomaly derivative
acts on the already averaged disturbing function. In the orbital interpretation
$GM>0$ and $0<i<\pi$.

Source: [Y. Kozai, *The motion of a close earth satellite* (p. 369,
(6)–(7))][kozai1959satellite]. -/
public theorem j2_secular_shape_rates (GM J₂ R a e i ω M : ℝ)
    (ha : 0 < a) (he₀ : 0 < e) (he₁ : e < 1) :
    let n := √(GM / a ^ 3)
    let η := √(1 - e ^ 2)
    let m := deriv (fun _ : ℝ => j2Averaged GM J₂ R a e i ω) M
    let w := deriv (fun x => j2Averaged GM J₂ R a e i x) ω
    2 / (n * a) * m = 0 ∧
      (1 - e ^ 2) / (n * a ^ 2 * e) * m - η / (n * a ^ 2 * e) * w = 0 ∧
      cos i / (n * a ^ 2 * η * sin i) * w = 0 := by
  simp [apsidal_partial GM J₂ R a e i ω ha he₀ he₁]

private lemma partials (GM J₂ R a e i ω : ℝ) (ha : 0 < a) (he₀ : 0 < e) (he₁ : e < 1) :
    deriv (fun x => j2Averaged GM J₂ R x e i ω) a =
      -(3 * GM * J₂ * R ^ 2 * (3 * cos i ^ 2 - 1)) / (4 * a ^ 4 * √(1 - e ^ 2) ^ 3) ∧
    deriv (fun x => j2Averaged GM J₂ R a x i ω) e =
      3 * GM * J₂ * R ^ 2 * (3 * cos i ^ 2 - 1) * e / (4 * a ^ 3 * √(1 - e ^ 2) ^ 5) ∧
    deriv (fun x => j2Averaged GM J₂ R a e x ω) i =
      -(3 * GM * J₂ * R ^ 2 * cos i * sin i) / (2 * a ^ 3 * √(1 - e ^ 2) ^ 3) := by
  have hg := gap_pos he₀ he₁
  have hη := sqrt_pos_of_pos hg
  have hden : 4 * a ^ 3 * √(1 - e ^ 2) ^ 3 ≠ 0 := by positivity
  let C := GM * J₂ * R ^ 2 * (3 * cos i ^ 2 - 1)
  refine ⟨?_, ?_, ?_⟩
  · have d := ((((hasDerivAt_id' a).fun_pow 3).const_mul 4).mul_const (√(1 - e ^ 2) ^ 3))
    have h := (hasDerivAt_const a C).fun_div d hden
    refine ((h.congr_of_eventuallyEq (f₁ := fun x => j2Averaged GM J₂ R x e i ω) ?_).deriv).trans ?_
    · filter_upwards [Ioi_mem_nhds ha] with x hx
      exact j2Averaged_eq GM J₂ R x e i ω hx he₀ he₁
    unfold C
    norm_num
    field_simp
    ring
  · have d := (((hasDerivAt_id' e).fun_pow 2).const_sub 1).sqrt hg.ne'
    have h := (hasDerivAt_const e C).fun_div ((d.fun_pow 3).const_mul (4 * a ^ 3)) hden
    refine ((h.congr_of_eventuallyEq (f₁ := fun x => j2Averaged GM J₂ R a x i ω) ?_).deriv).trans ?_
    · filter_upwards [Ioo_mem_nhds he₀ he₁] with x hx
      exact j2Averaged_eq GM J₂ R a x i ω ha hx.1 hx.2
    unfold C
    norm_num
    field_simp
    ring
  · have d := (((hasDerivAt_cos i).fun_pow 2).const_mul 3).sub_const 1
    have h := (d.const_mul (GM * J₂ * R ^ 2)).div_const (4 * a ^ 3 * √(1 - e ^ 2) ^ 3)
    have heq : (fun x => j2Averaged GM J₂ R a e x ω) =ᶠ[𝓝 i]
        (fun x => GM * J₂ * R ^ 2 * (3 * cos x ^ 2 - 1) / (4 * a ^ 3 * √(1 - e ^ 2) ^ 3)) :=
      Eventually.of_forall fun x => j2Averaged_eq GM J₂ R a e x ω ha he₀ he₁
    refine (h.congr_of_eventuallyEq heq).deriv.trans ?_
    norm_num
    field_simp
    ring

private lemma critical_angles {i : ℝ} (hi : 0 < i) (hip : i < π) :
    cos i ^ 2 = 1 / 5 ↔ i = arccos (1 / √5) ∨ i = π - arccos (1 / √5) := by
  have hs : (1 / √5 : ℝ) ^ 2 = 1 / 5 := by rw [div_pow, one_pow, sq_sqrt (by norm_num)]
  have hu : (1 / √5 : ℝ) ≤ 1 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < √5)).mpr (by rw [one_mul, one_le_sqrt]; norm_num)
  have hl : (-1 : ℝ) ≤ 1 / √5 := le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / √5)
  rw [← hs, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (hc | hc)
    · exact Or.inl ((arccos_cos hi.le hip.le).symm.trans (congrArg arccos hc))
    · right
      rw [← arccos_neg, ← hc, arccos_cos hi.le hip.le]
  · rintro (rfl | rfl)
    · exact Or.inl (cos_arccos hl hu)
    · right
      rw [cos_pi_sub, cos_arccos hl hu]

end PhyslibExt.EarthScience.J2

open PhyslibExt.EarthScience.J2

namespace WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

/-- **Brouwer–Kozai $J_2$ nodal regression and critical-inclination theorem.**
For $GM, R > 0$, $a > 0$, $0 < e < 1$, $0 < i < \pi$, $n = \sqrt{GM/a^3}$ and $p = a(1 - e^2)$, let
$\langle\mathcal{R}\rangle$ be the average over the mean anomaly of the $J_2$ disturbing function
$\mathcal{R} = -GMJ_2R^2P_2(\sin\varphi)/r^3$, with $P_2(x) = (3x^2 - 1)/2$ and latitude
$\sin\varphi = \sin i\sin(\omega + f)$. The orbit-averaged rates that Lagrange's planetary equations
give from $\langle\mathcal{R}\rangle$ are: $\partial\langle\mathcal{R}\rangle/\partial\omega = 0$,
$\dot\Omega = -\frac{3}{2}nJ_2(R/p)^2\cos i$, $\dot\omega = \frac{3}{4}nJ_2(R/p)^2(5\cos^2 i - 1)$,
and $\dot{\mathcal{M}} = n + \frac{3}{4}nJ_2(R/p)^2\sqrt{1 - e^2}(3\cos^2 i - 1)$. Hence for
$J_2 > 0$ the node regresses for prograde and advances for retrograde orbits, and for $J_2 \ne 0$
the pericenter is stationary iff $\cos^2 i = 1/5$, i.e. $i = \arccos(1/\sqrt{5})$ or
$i = \pi - \arccos(1/\sqrt{5})$.

Sources:
- D. Brouwer, Solution of the problem of artificial satellite theory without drag, *The Astronomical
  Journal* 64 (1959), pp. 378-397, [DOI:10.1086/107958](https://doi.org/10.1086/107958), credited
  for the secular rates and the critical inclination, as presented in C. D. Murray and S. F.
  Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 6 (The Disturbing
  Function), Section 6.11 (The effect of planetary oblateness), pp. 225-273,
  [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
- Y. Kozai, The motion of a close earth satellite, *The Astronomical Journal* 64 (1959), pp.
  367-377, [DOI:10.1086/107957](https://doi.org/10.1086/107957), credited for the first-order
  secular rates, as presented in C. D. Murray and S. F. Dermott, *Solar System Dynamics*,
  Cambridge University Press (1999), Chapter 6 (The Disturbing Function), Section 6.11 (The
  effect of planetary oblateness), pp. 225-273,
  [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read;
  unverified). -/
public theorem brouwer_kozai_j2_critical_inclination (GM J₂ R a e i ω : ℝ)
    (hGM : 0 < GM) (hR : 0 < R) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (hi0 : 0 < i) (hipi : i < Real.pi) :
    deriv (fun x => j2Averaged GM J₂ R a e i x) ω = 0 ∧
    j2NodeRate GM J₂ R a e i ω =
      -(3 / 2) * Real.sqrt (GM / a ^ 3) * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 * Real.cos i ∧
    j2PericenterRate GM J₂ R a e i ω =
      3 / 4 * Real.sqrt (GM / a ^ 3) * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 *
        (5 * Real.cos i ^ 2 - 1) ∧
    j2MeanAnomalyRate GM J₂ R a e i ω =
      Real.sqrt (GM / a ^ 3) + 3 / 4 * Real.sqrt (GM / a ^ 3) * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 *
        Real.sqrt (1 - e ^ 2) * (3 * Real.cos i ^ 2 - 1) ∧
    (0 < J₂ → (0 < Real.cos i → j2NodeRate GM J₂ R a e i ω < 0) ∧
      (Real.cos i < 0 → 0 < j2NodeRate GM J₂ R a e i ω)) ∧
    (J₂ ≠ 0 →
      (j2PericenterRate GM J₂ R a e i ω = 0 ↔ Real.cos i ^ 2 = 1 / 5) ∧
      (Real.cos i ^ 2 = 1 / 5 ↔
        i = Real.arccos (1 / Real.sqrt 5) ∨ i = Real.pi - Real.arccos (1 / Real.sqrt 5))) := by
  have hg := gap_pos he0 he1
  have hη := sqrt_pos_of_pos hg
  have hη₂ := sq_sqrt hg.le
  have hn : 0 < √(GM / a ^ 3) := by positivity
  have hn₂ : √(GM / a ^ 3) ^ 2 * a ^ 3 = GM := by
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
  have hs := sin_pos_of_pos_of_lt_pi hi0 hipi
  have hp : 0 < (R / (a * (1 - e ^ 2))) ^ 2 := by positivity
  have rates :
      j2NodeRate GM J₂ R a e i ω =
        -(3 / 2) * √(GM / a ^ 3) * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 * cos i ∧
      j2PericenterRate GM J₂ R a e i ω =
        3 / 4 * √(GM / a ^ 3) * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 * (5 * cos i ^ 2 - 1) ∧
      j2MeanAnomalyRate GM J₂ R a e i ω =
        √(GM / a ^ 3) + 3 / 4 * √(GM / a ^ 3) * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 *
          √(1 - e ^ 2) * (3 * cos i ^ 2 - 1) := by
    obtain ⟨da, de, di⟩ := partials GM J₂ R a e i ω ha he0 he1
    unfold j2NodeRate j2PericenterRate j2MeanAnomalyRate
    rw [da, de, di]
    generalize √(GM / a ^ 3) = n at hn hn₂ ⊢
    generalize √(1 - e ^ 2) = η at hη hη₂ ⊢
    rw [← hn₂, ← hη₂]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  obtain ⟨hΩ, hω, hM⟩ := rates
  refine ⟨apsidal_partial GM J₂ R a e i ω ha he0 he1, hΩ, hω, hM, ?_, ?_⟩
  · intro hj
    rw [hΩ]
    have hneg : -(3 / 2) * √(GM / a ^ 3) * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 < 0 := by
      rw [neg_mul, neg_mul, neg_mul, neg_lt_zero]
      positivity
    exact ⟨fun h => mul_neg_of_neg_of_pos hneg h, fun h => mul_pos_of_neg_of_neg hneg h⟩
  · intro hj
    have hne : 3 / 4 * √(GM / a ^ 3) * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn.ne') hj) hp.ne'
    refine ⟨?_, critical_angles hi0 hipi⟩
    rw [hω, mul_eq_zero, or_iff_right hne]
    constructor <;> intro h <;> linarith

end WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

namespace PhyslibExt.EarthScience.J2

/-! ## D. Long-period elimination -/

/-- In the pure quadrupole model with $GM,R>0$, $J_2\ne 0$ and Delaunay actions
$0<G<L$, the equation eliminating the whole $\cos(2g)$ harmonic has a differentiable
solution for all apsidal arguments $g$ exactly when $\cos^2 i\ne 1/5$.
Here $L=\sqrt{GM\,a}$ and $G=L\sqrt{1-e^2}$ in the intended application.
This obstruction at the critical angles concerns the second-order transformation.

Source: [D. Brouwer, *Solution of the problem of artificial satellite theory without drag*
(p. 385, (29), (33) and the derivative below (34))][brouwer1959satellite].
The solvability equivalence is derived here. -/
public theorem brouwer_elimination_iff (GM J₂ R L G i : ℝ) (hGM : 0 < GM) (hj : J₂ ≠ 0)
    (hR : 0 < R) (hG : 0 < G) (hGL : G < L) :
    let k := J₂ * R ^ 2 / 2
    let A := 3 * GM ^ 4 * k / (2 * L ^ 3 * G ^ 4) * (1 - 5 * cos i ^ 2)
    let B := -(3 * GM ^ 6 * k ^ 2 / (16 * L ^ 10)) * ((L / G) ^ 5 - (L / G) ^ 7) *
      (1 - 16 * cos i ^ 2 + 15 * cos i ^ 4)
    (∃ S : ℝ → ℝ, ∀ g : ℝ, ∃ v : ℝ, HasDerivAt S v g ∧ A * v + B * cos (2 * g) = 0) ↔
      cos i ^ 2 ≠ 1 / 5 := by
  intro k A B
  have hL := hG.trans hGL
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero hj (pow_ne_zero _ hR.ne')) (by norm_num)
  constructor
  · rintro ⟨S, hS⟩ h
    obtain ⟨v, _, he⟩ := hS 0
    have hA : A = 0 := by
      unfold A
      rw [h]
      norm_num
    have hpoly : 1 - 16 * cos i ^ 2 + 15 * cos i ^ 4 = -(8 / 5 : ℝ) := by
      rw [show cos i ^ 4 = (cos i ^ 2) ^ 2 by ring, h]
      norm_num
    have hpow : (L / G) ^ 5 - (L / G) ^ 7 < 0 :=
      sub_neg.mpr (pow_lt_pow_right₀ ((one_lt_div hG).mpr hGL) (by decide))
    have hB : B ≠ 0 := by
      unfold B
      rw [hpoly]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hpow.ne) (by norm_num)
    rw [hA, zero_mul, zero_add, mul_zero, cos_zero, mul_one] at he
    exact hB he
  · intro h
    have hA : A ≠ 0 := by
      exact mul_ne_zero (div_ne_zero (mul_ne_zero (by positivity) hk) (by positivity))
        (fun he => h (by linarith))
    refine ⟨fun g => -(B / (2 * A)) * sin (2 * g), fun g => ?_⟩
    have hd := ((hasDerivAt_id' g).const_mul 2).sin.const_mul (-(B / (2 * A)))
    refine ⟨_, hd, ?_⟩
    field_simp
    ring

end PhyslibExt.EarthScience.J2

end
