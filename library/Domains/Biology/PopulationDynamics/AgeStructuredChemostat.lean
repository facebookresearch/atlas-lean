/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equilibria and dilution error in the finite-age chemostat

The positive exponential profiles solve the transport and renewal equations at constant
reference dilution. Their weighted outputs are positive. The backstepping error satisfies a
scalar differential equation conditional on the output balance and actuator equation.

The model and feedback expressions follow the Model and Controller paragraphs and the
output-feedback paragraph of the ATLAS page *Backstepping stabilization of the age-structured
chemostat with actuator dynamics*. Its attribution is to Haacker, Karafyllis, Krstić and Diagne,
arXiv:2306.14078, §§2–3, 5 (not read; unverified).
-/

public section

noncomputable section

open MeasureTheory Set

/-- Data for a finite age interval $[0,A]$, with $A>0$. Mortality $μ$ and fecundity $k$
are continuous and nonnegative. The nonnegative $C^1$ observation weight $p$ has positive
integral. The reference dilution $D^*>0$ satisfies the Lotka–Sharpe normalization
$\int_0^A k(a)\exp(-D^*a-\int_0^a μ(s)\,ds)\,da=1$. -/
structure AgeStructuredChemostat where
  /-- Positive maximum age. -/
  A : ℝ
  /-- Continuous nonnegative mortality on the age interval. -/
  μ : ℝ → ℝ
  /-- Continuous nonnegative fecundity on the age interval. -/
  k : ℝ → ℝ
  /-- Nonnegative observation weight of class $C^1$ with positive integral. -/
  p : ℝ → ℝ
  /-- Positive reference dilution satisfying the renewal normalization. -/
  Dstar : ℝ
  age_pos : 0 < A
  continuous_μ : ContinuousOn μ (Icc 0 A)
  nonneg_μ : ∀ a ∈ Icc 0 A, 0 ≤ μ a
  continuous_k : ContinuousOn k (Icc 0 A)
  nonneg_k : ∀ a ∈ Icc 0 A, 0 ≤ k a
  smooth_p : ContDiffOn ℝ 1 p (Icc 0 A)
  nonneg_p : ∀ a ∈ Icc 0 A, 0 ≤ p a
  mass_pos : 0 < ∫ a in (0 : ℝ)..A, p a
  dilution_pos : 0 < Dstar
  viability : (∫ a in (0 : ℝ)..A, k a * Real.exp (-Dstar * a - ∫ s in (0 : ℝ)..a, μ s)) = 1

namespace AgeStructuredChemostat

variable (S : AgeStructuredChemostat)

/-- Pointwise classical equations at time $t$ for a density $f(t,a)$, dilution $D$ and
input $u$. The age slice is positive and continuous on $[0,A]$, with newborn value equal
to its integral against $k$. Its age derivative within that interval and its time derivative
sum to $-(μ(a)+D(t))f(t,a)$ at every age. The actuator satisfies $D'(t)=u(t)$. -/
def IsSolutionAt (f : ℝ → ℝ → ℝ) (D u : ℝ → ℝ) (t : ℝ) : Prop :=
  ContinuousOn (f t) (Icc 0 S.A) ∧ (∀ a ∈ Icc 0 S.A, 0 < f t a) ∧
    f t 0 = (∫ a in (0 : ℝ)..S.A, S.k a * f t a) ∧
    (∀ a ∈ Icc 0 S.A, ∃ v w : ℝ, HasDerivAt (fun s => f s a) v t ∧
      HasDerivWithinAt (f t) w (Icc 0 S.A) a ∧ v + w = -(S.μ a + D t) * f t a) ∧
    HasDerivAt D (u t) t

/-- The reference profile of scale $M$ at age $a$, namely
$M\exp(-D^*a-\int_0^a μ(s)\,ds)$. The intended ages lie in $[0,A]$. -/
def equilibrium (M a : ℝ) : ℝ :=
  M * Real.exp (-S.Dstar * a - ∫ s in (0 : ℝ)..a, S.μ s)

/-- For $M>0$ the reference profile is strictly positive at every real argument. -/
theorem equilibrium_pos {M : ℝ} (hM : 0 < M) (a : ℝ) : 0 < S.equilibrium M a :=
  mul_pos hM (Real.exp_pos _)

/-- Different real scales give different reference profiles, as functions of age. -/
theorem equilibrium_injective : Function.Injective S.equilibrium := by
  intro M N h
  simpa [equilibrium] using congrFun h 0

/-- For any real scale $M$, the reference profile at age zero equals its fecundity-weighted
integral over $[0,A]$. -/
theorem equilibrium_renewal (M : ℝ) :
    S.equilibrium M 0 = ∫ a in (0 : ℝ)..S.A, S.k a * S.equilibrium M a := by
  simp only [equilibrium, mul_zero, intervalIntegral.integral_same, sub_zero, Real.exp_zero,
    mul_one, mul_left_comm (S.k _) M, intervalIntegral.integral_const_mul, S.viability]

private lemma equilibrium_deriv (M : ℝ) {a : ℝ} (ha : a ∈ Icc 0 S.A) :
    HasDerivWithinAt (S.equilibrium M) (-(S.μ a + S.Dstar) * S.equilibrium M a)
      (Icc 0 S.A) a := by
  have : Fact (a ∈ Icc 0 S.A) := ⟨ha⟩
  have hi : IntervalIntegrable S.μ volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.1]
    exact S.continuous_μ.mono (Icc_subset_Icc_right ha.2)
  have hprim : HasDerivWithinAt (fun x => ∫ s in (0 : ℝ)..x, S.μ s) (S.μ a) (Icc 0 S.A) a :=
    intervalIntegral.integral_hasDerivWithinAt_right hi
      (S.continuous_μ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc a)
      (S.continuous_μ a ha)
  have hlin := ((hasDerivAt_id' a).const_mul (-S.Dstar)).hasDerivWithinAt (s := Icc 0 S.A)
  convert ((hlin.sub hprim).exp.const_mul M) using 1
  · rfl
  simp only [equilibrium, Pi.sub_apply]
  ring

/-- At every time, the constant trajectory with positive scale $M$, reference dilution and
zero input satisfies the classical equations, including the endpoints of the age interval. -/
theorem equilibrium_isSolutionAt {M : ℝ} (hM : 0 < M) (t : ℝ) :
    S.IsSolutionAt (fun _ => S.equilibrium M) (fun _ => S.Dstar) (fun _ => 0) t := by
  refine ⟨fun a ha => (S.equilibrium_deriv M ha).continuousWithinAt,
    fun a _ => S.equilibrium_pos hM a, S.equilibrium_renewal M, ?_, hasDerivAt_const _ _⟩
  intro a ha
  exact ⟨0, _, hasDerivAt_const _ _, S.equilibrium_deriv M ha, zero_add _⟩

/-- The output of an age slice $g$ is $\int_0^A p(a)g(a)\,da$, with value zero for a
nonintegrable product. -/
def output (g : ℝ → ℝ) : ℝ := ∫ a in (0 : ℝ)..S.A, S.p a * g a

/-- Any continuous, strictly positive age slice on $[0,A]$ has positive output. -/
theorem output_pos {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 S.A))
    (hpos : ∀ a ∈ Icc 0 S.A, 0 < g a) : 0 < S.output g := by
  have hp : ∃ a ∈ Icc 0 S.A, 0 < S.p a := by
    by_contra! h
    have he : EqOn S.p (fun _ => 0) (uIcc 0 S.A) := by
      rw [uIcc_of_le S.age_pos.le]
      exact fun a ha => le_antisymm (h a ha) (S.nonneg_p a ha)
    have hm := S.mass_pos
    rw [intervalIntegral.integral_congr he] at hm
    simp at hm
  obtain ⟨a, ha, ha'⟩ := hp
  exact intervalIntegral.integral_pos S.age_pos (S.smooth_p.continuousOn.mul hg)
    (fun x hx => mul_nonneg (S.nonneg_p x (Ioc_subset_Icc_self hx))
      (hpos x (Ioc_subset_Icc_self hx)).le) ⟨a, ha, mul_pos ha' (hpos a ha)⟩

/-- The output setpoint for every positive reference scale $M$ is strictly positive. -/
theorem equilibrium_output_pos {M : ℝ} (hM : 0 < M) : 0 < S.output (S.equilibrium M) :=
  S.output_pos (fun _ ha => (S.equilibrium_deriv M ha).continuousWithinAt)
    (fun a _ => S.equilibrium_pos hM a)

/-- The boundary correction for an age slice $g$ is the endpoint difference of $pg$
minus the integral of $(p'-pμ)g$ over $[0,A]$. The derivative is taken within the interval;
a nonintegrable integrand contributes zero. -/
def boundaryCorrection (g : ℝ → ℝ) : ℝ :=
  S.p S.A * g S.A - S.p 0 * g 0 -
    ∫ a in (0 : ℝ)..S.A, (derivWithin S.p (Icc 0 S.A) a - S.p a * S.μ a) * g a

/-- The dilution error at dilution $D$ and output $y$ relative to the nominal value
$D^*+k_1\log(y/y^*)$. Division by zero and the logarithm at zero return zero, and the
real logarithm uses absolute value on negative inputs. -/
def dilutionError (k₁ yStar D y : ℝ) : ℝ := D - (S.Dstar + k₁ * Real.log (y / yStar))

/-- For a slice $g$ of output $y$ and boundary correction $B$, the backstepping expression
at dilution $D$ is $-k_1 D-k_1 B/y-k_2 δ$, where $δ$ is the dilution error for setpoint
$y^*$. Division and logarithm follow the conventions of the dilution error. -/
def backstepping (k₁ k₂ yStar D : ℝ) (g : ℝ → ℝ) : ℝ :=
  -k₁ * D - k₁ / S.output g * S.boundaryCorrection g -
    k₂ * S.dilutionError k₁ yStar D (S.output g)

/-- The output-only expression for dilution $D$ and output $y$ is
$-(k_1+k_2)(D-D^*)+k_1k_2\log(y/y^*)$. Division and logarithm follow the conventions
of the dilution error. -/
def outputFeedback (k₁ k₂ yStar D y : ℝ) : ℝ :=
  -(k₁ + k₂) * (D - S.Dstar) + k₁ * k₂ * Real.log (y / yStar)

/-- At reference dilution and output equal to its positive setpoint, the output-only
expression vanishes for any real gains. -/
theorem outputFeedback_at_reference (k₁ k₂ : ℝ) {yStar : ℝ} (hyStar : 0 < yStar) :
    S.outputFeedback k₁ k₂ yStar S.Dstar yStar = 0 := by
  simp [outputFeedback, div_self hyStar.ne']

/-- Let $y(s)$ be the output of the slice $f(s)$ and $B$ its boundary correction at $t$.
If $y(t)$ and the setpoint are positive, $y'(t)=-D(t)y(t)-B$ and $D'(t)$ equals the
backstepping expression, then the dilution error satisfies $δ'(t)=-k_2δ(t)$.
This pointwise identity holds for arbitrary real gains. -/
theorem hasDerivAt_dilutionError (k₁ k₂ : ℝ) {yStar t : ℝ} {D : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hyStar : 0 < yStar) (hy : 0 < S.output (f t))
    (houtput : HasDerivAt (fun s => S.output (f s))
      (-D t * S.output (f t) - S.boundaryCorrection (f t)) t)
    (hD : HasDerivAt D (S.backstepping k₁ k₂ yStar (D t) (f t)) t) :
    HasDerivAt (fun s => S.dilutionError k₁ yStar (D s) (S.output (f s)))
      (-k₂ * S.dilutionError k₁ yStar (D t) (S.output (f t))) t := by
  have hlog := (houtput.div_const yStar).log (div_ne_zero hy.ne' hyStar.ne')
  convert hD.sub ((hlog.const_mul k₁).const_add S.Dstar) using 1
  · rfl
  unfold backstepping
  field_simp
  ring

end AgeStructuredChemostat
