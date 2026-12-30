/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.Ring.Periodic
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Dynamics.PoincareBendixson
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bogdanov–Takens bifurcation in wild-type Lck

The reduced planar model of wild-type Lck, with the constants of an explicit example, is studied
close to the parameter `(δ, k₃) = (1/6, 324/7)` and the steady state `(1, 1/4)`.

## Main definitions

All names below are in the namespace `WantedExt.Biology.LckBogdanovTakensWanted`.

* `vectorField`: the reduced planar system.
* `GenericSubcriticalBT`: the nilpotent linearization, the nondegeneracy of the quadratic terms and
  the nonsingular unfolding at the explicit point.
* `PeriodicSolution`, `UnstableOrbit`, `HomoclinicOrbit`: the orbits created by the bifurcation.
* `BistableWithSaddle`: two asymptotically stable steady states and one saddle, which are all the
  physical steady states.

## Main results

* `WantedExt.Biology.LckBogdanovTakensWanted.exists_generic_bogdanovTakens`: the explicit point is
  a generic subcritical Bogdanov–Takens point; unstable periodic solutions and homoclinic orbits
  exist at admissible parameters different from, and arbitrarily close to, the bifurcation
  parameter; and every admissible parameter different from it and close to it that has an unstable
  periodic solution close to the bifurcation state has two asymptotically stable steady states and
  one saddle, and no other physical steady state.

## Proof outline

The second equation of the system is affine. In an affine chart around a steady state the system
is therefore `w' = z`, `z' = D w + T z + O(2)`, where `T` is the trace of the Jacobian and `-D` is
its determinant.

* Periodic solutions. At a steady state with positive determinant, an energy with a cubic term in
  `z` has orbital derivative `exp (-2 * χ * w) * z ^ 2 * qq`. If `T < 0` is small, the energy
  bounds an annulus invariant backward in time, and the Poincaré–Bendixson theorem gives a
  periodic orbit approached arbitrarily closely backward in time, hence unstable. If `0 ≤ T`, then
  `qq > 0` whenever `z ≠ 0` nearby, so there is no periodic orbit close to the steady state.
* Homoclinic orbits. At a saddle, the scaled system is close to `x' = y`, `y' = x + x ^ 2`.
  Shooting from `y = 0` forward and backward in time yields, for each parameter in a
  one-parameter family, starting points on `y = 0` whose forward and backward orbits converge to
  the saddle; their order reverses across the family, so by connectedness they coincide.
* Coexistence. A periodic solution close to the bifurcation forces the steady state that it
  surrounds to have negative trace. The equation for the steady states is a cubic, which gives the
  other two.

Source: proof derived here for the Bogdanov–Takens bifurcation theorem stated in
`WantedExt.Biology.LckBogdanovTakensWanted` (L. M. Kreusser and A. D. Rendall,
"Autophosphorylation and the dynamics of the activation of Lck",
arXiv:2101.09295, Section 5, Theorem 5 (not read; unverified); published in Bulletin of
Mathematical Biology 83 (2021), article 64 (not read; unverified)).
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Matrix

namespace WantedExt.Biology.LckBogdanovTakensWanted

/-- Concentrations `(x₁, x₂)`, with the sup norm. -/
abbrev State := Fin 2 → ℝ

/-- The unfolding parameters `(δ, k₃)`. -/
abbrev Parameter := Fin 2 → ℝ

/-- The positive unfolding parameters; all other constants are fixed below. -/
def Admissible (p : Parameter) : Prop := 0 < p 0 ∧ 0 < p 1

/-- The conserved total `X = x₁ + x₂ + y`, fixed to `X = 3/2` as in Kreusser and Rendall's
explicit example (Section 5). -/
def total : ℝ := 3 / 2

/-- Remaining concentration, so `x₁ + x₂ + y = X`. -/
def remaining (x : State) : ℝ := total - x 0 - x 1

/-- Positive concentrations of all reduced species. -/
def physical : Set State := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < remaining x}

/-- Rates `(k₁, …, k₇) = (8, 1, k₃, 16384/819, 1, 1, 8)` of Kreusser and Rendall's explicit
example (Section 5), where `k₃` is the second unfolding parameter. The choice `k₅ = k₆ = 1`
realizes the example's fixed ratio `ξ = 1`. -/
def rates (p : Parameter) : Fin 7 → ℝ := ![8, 1, p 1, 16384 / 819, 1, 1, 8]

/-- `β = 11/936`, the Michaelis constant of the `S_a1` dephosphorylation term in Kreusser and
Rendall's explicit example (Section 5). -/
def beta : ℝ := 11 / 936

/-- The ratio `ξ = k₆ / k₅` of the two fast phospho-transition rates. -/
def xi (p : Parameter) : ℝ := rates p 5 / rates p 4

/-- The quantity `y / (1 + ξ)`, where `y = X - x₁ - x₂` is the remaining concentration. -/
def fastComplex (p : Parameter) (x : State) : ℝ := remaining x / (1 + xi p)

/-- The reduced planar system (48)–(49) of Kreusser and Rendall, with the constants of their
explicit example (Section 5) and `y = 3/2 - x₁ - x₂`:
`x₁' = -x₁ + 8 x₂ + (16384/819) y / (11/468 + y) - k₃ x₁ (y + δ x₁)` and
`x₂' = x₁ - 8 x₂ + 4 y`.
Real division is totalized; the statement uses positive parameters and `physical`,
where both denominators are positive. -/
def vectorField (p : Parameter) (x : State) : State :=
  let k := rates p
  let y := remaining x
  ![-k 1 * x 0 + k 0 * x 1 + k 3 * (xi p * y) / (beta * (xi p + 1) + xi p * y)
      - k 2 * x 0 * (y + p 0 * x 0),
    k 1 * x 0 - k 0 * x 1 + k 6 / (xi p + 1) * y]

/-- The unfolding parameter `(δ, k₃) = (1/6, 324/7)` at the bifurcation in Kreusser and
Rendall's explicit example (Section 5). -/
def bifurcationParameter : Parameter := ![1 / 6, 324 / 7]

/-- The positive steady state `(x₁, x₂) = (1, 1/4)` at the bifurcation. -/
def bifurcationState : State := ![1, 1 / 4]

/-- A steady state in the physical concentration domain. -/
def SteadyState (p : Parameter) (x : State) : Prop :=
  x ∈ physical ∧ vectorField p x = 0

/-- State Jacobian, expressed in the standard coordinate basis. -/
def jacobian (p : Parameter) (x : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (fderiv ℝ (vectorField p) x (Pi.single j 1)) i

/-- A physical hyperbolic saddle: the planar Jacobian has negative determinant. -/
def Saddle (p : Parameter) (x : State) : Prop :=
  SteadyState p x ∧ (jacobian p x).det < 0

/-- Inverse of the source's affine Jordan coordinates
`y₁ = -x₂/3 + 1/12`, `y₂ = x₁ + 4x₂ - 2`. -/
def fromJordan (y : State) : State := ![1 + 12 * y 0 + y 1, 1 / 4 - 3 * y 0]

/-- Vector field in the affine Jordan coordinates. -/
def jordanField (p : Parameter) (y : State) : State :=
  let f := vectorField p (fromJordan y)
  ![-f 1 / 3, f 0 + 4 * f 1]

/-- Coefficient of `y₁²` in component `i` of the quadratic Taylor expansion. -/
def quadratic20 (p : Parameter) (i : Fin 2) : ℝ :=
  deriv (deriv (fun u : ℝ => jordanField p ![u, 0] i)) 0 / 2

/-- Coefficient of `y₁ y₂` in the second component of the quadratic Taylor expansion. -/
def quadratic11 (p : Parameter) : ℝ :=
  deriv (fun u : ℝ => deriv (fun v : ℝ => jordanField p ![u, v] 1) 0) 0

/-- The augmented map `(x₁, x₂, δ, k₃) ↦ (f₁, f₂, tr J, det J)` of BT.3. -/
def unfoldingMap (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p : Parameter := ![w 2, w 3]
  let x : State := ![w 0, w 1]
  ![vectorField p x 0, vectorField p x 1, (jacobian p x).trace, (jacobian p x).det]

/-- BT.0–BT.3 at the explicit point: a nonzero nilpotent linearization, nondegenerate
quadratic terms, and a nonsingular unfolding derivative. Here `a₂₀ = 0`, so BT.1
and BT.2 reduce to `b₁₁ ≠ 0` and `b₂₀ ≠ 0`. Their positive signs specify the
subcritical case that produces unstable periodic orbits. -/
def GenericSubcriticalBT : Prop :=
  let p := bifurcationParameter
  let w : Fin 4 → ℝ := ![1, 1 / 4, p 0, p 1]
  SteadyState p bifurcationState ∧
    ContDiffAt ℝ 3 (fun z : Fin 4 → ℝ =>
      vectorField ![z 2, z 3] ![z 0, z 1]) w ∧
    (∀ v : State, fderiv ℝ (jordanField p) 0 v = ![v 1, 0]) ∧
    quadratic20 p 0 = 0 ∧ 0 < quadratic20 p 1 ∧ 0 < quadratic11 p ∧
    DifferentiableAt ℝ unfoldingMap w ∧ Function.Bijective (fderiv ℝ unfoldingMap w)

/-- A forward solution that stays in the physical concentration domain. -/
def ForwardSolution (p : Parameter) (γ : ℝ → State) : Prop :=
  IsIntegralCurveOn γ (fun _ => vectorField p) (Ici 0) ∧
    ∀ t, 0 ≤ t → γ t ∈ physical

/-- Local asymptotic stability relative to physical concentrations: forward solutions
exist near the equilibrium, every sufficiently close solution stays close, and all
sufficiently close solutions converge to it. -/
def AsymptoticallyStable (p : Parameter) (x : State) : Prop :=
  SteadyState p x ∧
    (∃ r > 0, ∀ z ∈ physical, dist z x < r →
      ∃ γ : ℝ → State, ForwardSolution p γ ∧ γ 0 = z) ∧
    (∀ ε > 0, ∃ r > 0, ∀ γ : ℝ → State, ForwardSolution p γ →
      dist (γ 0) x < r → ∀ t, 0 ≤ t → dist (γ t) x < ε) ∧
    (∃ r > 0, ∀ γ : ℝ → State, ForwardSolution p γ →
      dist (γ 0) x < r → Tendsto γ atTop (𝓝 x))

/-- A nonconstant, positive-period, global integral curve in the physical domain. -/
def PeriodicSolution (p : Parameter) (γ : ℝ → State) : Prop :=
  IsIntegralCurve γ (fun _ => vectorField p) ∧ (∀ t, γ t ∈ physical) ∧
    (∃ T > 0, Function.Periodic γ T) ∧ ∃ s t, γ s ≠ γ t

/-- Failure of Lyapunov stability of the orbit as a set: arbitrarily close initial
conditions have forward trajectories that leave a fixed neighborhood of the orbit.
Distance is to the whole orbit, so changing phase alone does not witness instability. -/
def UnstableOrbit (p : Parameter) (γ : ℝ → State) : Prop :=
  ∃ ε > 0, ∀ r > 0, ∃ η : ℝ → State, ∃ t ≥ 0,
    ForwardSolution p η ∧ Metric.infDist (η 0) (range γ) < r ∧
      ε ≤ Metric.infDist (η t) (range γ)

/-- A nonconstant physical orbit returning to the same hyperbolic saddle in both
time directions. -/
def HomoclinicOrbit (p : Parameter) (s : State) (γ : ℝ → State) : Prop :=
  Saddle p s ∧ IsIntegralCurve γ (fun _ => vectorField p) ∧
    (∀ t, γ t ∈ physical) ∧ (∃ t, γ t ≠ s) ∧
    Tendsto γ atTop (𝓝 s) ∧ Tendsto γ atBot (𝓝 s)

/-- Two distinct locally asymptotically stable steady states and a third, saddle
steady state, exhausting the physical equilibria. -/
def BistableWithSaddle (p : Parameter) : Prop :=
  ∃ a b s : State, a ≠ b ∧ a ≠ s ∧ b ≠ s ∧
    AsymptoticallyStable p a ∧ AsymptoticallyStable p b ∧ Saddle p s ∧
    ∀ x ∈ physical, vectorField p x = 0 ↔ x = a ∨ x = b ∨ x = s

end WantedExt.Biology.LckBogdanovTakensWanted

end

noncomputable section

open Filter Set Function
open scoped Topology Matrix

namespace WantedExt.Biology.LckBogdanovTakensWanted

open MathlibExt.Analysis.ODE.MaximalSolutionWanted (ode_global_exists_of_global_lipschitz)

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem sol_eq {F : E → E} {K : NNReal} (hF : LipschitzWith K F) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (F (x t)) t) (hy : ∀ t, HasDerivAt y (F (y t)) t) {s : ℝ}
    (h : x s = y s) : x = y := by
  obtain ⟨z, -, hu⟩ := ode_global_exists_of_global_lipschitz (fun _ => F) s (x s) K
    (hF.continuous.comp continuous_snd) (fun _ => hF)
  exact (hu x ⟨rfl, hx⟩).trans (hu y ⟨h.symm, hy⟩).symm

omit [CompleteSpace E] in
private theorem dist_sol_le {F : E → E} {K : NNReal} (hF : LipschitzWith K F) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (F (x t)) t) (hy : ∀ t, HasDerivAt y (F (y t)) t) {t : ℝ}
    (ht : 0 ≤ t) : dist (x t) (y t) ≤ dist (x 0) (y 0) * Real.exp (K * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => F) (K := K) (a := 0) (b := t)
    (fun _ => hF) (fun s _ => (hx s).continuousAt.continuousWithinAt)
    (fun s _ => (hx s).hasDerivWithinAt) (fun s _ => (hy s).continuousAt.continuousWithinAt)
    (fun s _ => (hy s).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
  simpa using h

omit [CompleteSpace E] in
private theorem sol_neg {F : E → E} {x : ℝ → E} (hx : ∀ t, HasDerivAt x (F (x t)) t) (t : ℝ) :
    HasDerivAt (fun s => x (-s)) (-F (x (-t))) t := by
  simpa [Function.comp_def] using (hx (-t)).scomp t (hasDerivAt_neg t)

private theorem exists_flow {F : E → E} {K : NNReal} (hF : LipschitzWith K F) :
    ∃ φ : ℝ → E → E, (∀ x, φ 0 x = x) ∧
      (∀ x t, HasDerivAt (fun s => φ s x) (F (φ t x)) t) ∧ Continuous (uncurry φ) := by
  choose y hy _ using fun x : E => ode_global_exists_of_global_lipschitz (fun _ => F) 0 x K
    (hF.continuous.comp continuous_snd) (fun _ => hF)
  have hbound : ∀ a b t, dist (y a t) (y b t) ≤ dist a b * Real.exp (K * |t|) := by
    intro a b t
    rcases le_total 0 t with ht | ht
    · simpa [(hy a).1, (hy b).1, abs_of_nonneg ht] using
        dist_sol_le hF (hy a).2 (hy b).2 ht
    · have h := dist_sol_le (F := fun x => -F x) hF.neg (fun s => sol_neg (hy a).2 s)
        (fun s => sol_neg (hy b).2 s) (neg_nonneg.2 ht)
      simpa [(hy a).1, (hy b).1, abs_of_nonpos ht] using h
  refine ⟨fun t x => y x t, fun x => (hy x).1, fun x t => (hy x).2 t, ?_⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (y x₀) :=
    continuous_iff_continuousAt.2 fun t => ((hy x₀).2 t).continuousAt
  have h1 : Tendsto (fun p : ℝ × E => dist p.2 x₀ * Real.exp (K * |p.1|)
      + dist (y x₀ p.1) (y x₀ t₀)) (𝓝 (t₀, x₀)) (𝓝 0) := by
    have : Continuous (fun p : ℝ × E => dist p.2 x₀ * Real.exp (K * |p.1|)
      + dist (y x₀ p.1) (y x₀ t₀)) := by fun_prop
    simpa using this.tendsto (t₀, x₀)
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h1
  exact (dist_triangle _ (y x₀ p.1) _).trans (add_le_add_left (hbound _ _ _) _)

end Flow

/-- If a function and its derivative both converge at infinity, the derivative tends to `0`. -/
private theorem deriv_limit_zero {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f' atTop (𝓝 b)) : b = 0 := by
  have hc : ∀ n : ℕ, ∃ c ∈ Ioo (n : ℝ) (n + 1), f' c = f (n + 1) - f n := by
    intro n
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one (n : ℝ))
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
    exact ⟨c, hc, by rw [h]; ring⟩
  choose c hc hf' using hc
  have hct : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n => (hc n).1.le) tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 (a - a)) :=
    (ha.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub
      (ha.comp tendsto_natCast_atTop_atTop)
  rw [sub_self] at h1
  exact tendsto_nhds_unique (hb.comp hct) (h1.congr fun n => (hf' n).symm)

/-- The last time up to which a closed condition has held since time `0`. -/
private theorem first_exit {P : ℝ → Prop} (hP : IsClosed {t | P t}) (h0 : P 0) {t₁ : ℝ}
    (h1 : 0 ≤ t₁) (hn : ¬ P t₁) : ∃ T, 0 ≤ T ∧ T < t₁ ∧ (∀ τ ∈ Icc 0 T, P τ) ∧
      ∀ ε > 0, ∃ t, T < t ∧ t < T + ε ∧ ¬ P t := by
  set S : Set ℝ := {t | 0 ≤ t ∧ ¬ P t}
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hne : S.Nonempty := ⟨t₁, h1, hn⟩
  have hT0 : 0 ≤ sInf S := le_csInf hne fun t ht => ht.1
  have hlt : ∀ τ, 0 ≤ τ → τ < sInf S → P τ := fun τ h0 h => by
    by_contra hc
    exact absurd (csInf_le hbdd ⟨h0, hc⟩) (not_le.2 h)
  have hPT : P (sInf S) := by
    rcases hT0.eq_or_lt with h | h
    · rwa [← h]
    · have : sInf S ∈ closure (Ico 0 (sInf S)) := by
        rw [closure_Ico h.ne]; exact ⟨hT0, le_rfl⟩
      exact hP.closure_subset_iff.2 (fun τ (hτ : τ ∈ Ico 0 (sInf S)) => hlt τ hτ.1 hτ.2) this
  refine ⟨sInf S, hT0, ?_, fun τ hτ => ?_, fun ε hε => ?_⟩
  · exact lt_of_le_of_ne (csInf_le hbdd ⟨h1, hn⟩) fun h => hn (h ▸ hPT)
  · rcases hτ.2.eq_or_lt with h | h
    · rwa [h]
    · exact hlt τ hτ.1 h
  · obtain ⟨t, ht, htε⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hε)
    exact ⟨t, lt_of_le_of_ne (csInf_le hbdd ht) fun h => ht.2 (h ▸ hPT), htε, ht.2⟩

/-- A function with positive derivative at `T` is larger than `f T` just after `T`. -/
private theorem pos_after {f : ℝ → ℝ} {f' T : ℝ} (hf : HasDerivAt f f' T) (hp : 0 < f') :
    ∃ δ > 0, ∀ t, T < t → t < T + δ → f T < f t := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hp)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun t h1 h2 => ?_⟩
  have h3 := h (y := t) (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h1)]; linarith) h1.ne'
  rw [slope_def_field] at h3
  have := (div_pos_iff_of_pos_right (sub_pos.2 h1)).1 h3
  linarith

/-- The conditions satisfied along a compact time interval form an open set of parameters. -/
private theorem isOpen_forall_Icc {X : Type*} [TopologicalSpace X] {O : Set (ℝ × X)}
    (hO : IsOpen O) (a b : ℝ) : IsOpen {q : X | ∀ τ ∈ Icc a b, (τ, q) ∈ O} := by
  rw [isOpen_iff_eventually]
  intro q hq
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
  have h : ∀ᶠ p : ℝ × X in 𝓝 (τ, q), p ∈ O := hO.mem_nhds (hq τ hτ)
  exact (continuous_swap.tendsto (q, τ)).eventually h

/-- A solution of the planar system `w' = z`, `z' = g w + h w z`. -/
private def Sol (g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (w z : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt w (z t) t) ∧ ∀ t, HasDerivAt z (g (w t) + h (w t) (z t)) t

/-- The system is close to `w' = z`, `z' = w + w ^ 2` on `[-2, 0]`, and its perturbation from
the linear saddle satisfies a `1 / 4`-Lipschitz estimate on a neighbourhood of the origin. -/
private structure Near (g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) : Prop where
  lip : ∃ K : NNReal, LipschitzWith K (fun p : ℝ × ℝ => (p.2, g p.1 + h p.1 p.2))
  g_near : ∀ w ∈ Icc (-2 : ℝ) 0, |g w - (w + w ^ 2)| ≤ 1 / 1000 * |w|
  h_le : ∀ w z, |h w z| ≤ 1 / 1000
  h_zero : ∀ w, h w 0 = 0
  saddle : ∃ ρ > 0, ∀ w w' z z', |w| ≤ ρ → |w'| ≤ ρ → |z| ≤ ρ → |z'| ≤ ρ →
    |(g w + h w z) - (g w' + h w' z') - (w - w')| ≤ 1 / 4 * (|w - w'| + |z - z'|)

private theorem Near.reverse {g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (H : Near g h) :
    Near g (fun w z => h w (-z)) where
  lip := by
    obtain ⟨K, hK⟩ := H.lip
    refine ⟨K, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    have := hK.dist_le_mul (p.1, -p.2) (q.1, -q.2)
    simpa [Prod.dist_eq] using this
  g_near := H.g_near
  h_le := fun w z => H.h_le w (-z)
  h_zero := fun w => by simpa using H.h_zero w
  saddle := by
    obtain ⟨ρ, hρ, hs⟩ := H.saddle
    refine ⟨ρ, hρ, fun w w' z z' h1 h2 h3 h4 => ?_⟩
    have := hs w w' (-z) (-z') h1 h2 (by simpa using h3) (by simpa using h4)
    have e : |(-z) - (-z')| = |z - z'| := by rw [← abs_neg]; congr 1; ring
    rwa [e] at this

private theorem Sol.reverse {g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {w z : ℝ → ℝ} (S : Sol g h w z) :
    Sol g (fun w z => h w (-z)) (fun t => w (-t)) (fun t => -z (-t)) := by
  constructor
  · intro t
    simpa [Function.comp_def] using (S.1 (-t)).scomp t (hasDerivAt_neg t)
  · intro t
    refine ((S.2 (-t)).scomp t (hasDerivAt_neg t)).neg.congr_deriv ?_
    simp

section Orbit

variable {g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {w z : ℝ → ℝ} {s : ℝ}

private theorem Sol.unique (H : Near g h) {w' z' : ℝ → ℝ} (S : Sol g h w z) (S' : Sol g h w' z')
    {a b : ℝ} (h1 : w a = w' b) (h2 : z a = z' b) (t : ℝ) :
    w (t + a) = w' (t + b) ∧ z (t + a) = z' (t + b) := by
  obtain ⟨K, hK⟩ := H.lip
  have e : (fun t => (w (t + a), z (t + a))) = fun t => (w' (t + b), z' (t + b)) := by
    refine sol_eq hK (s := 0) (fun t => ?_) (fun t => ?_) (by simp [h1, h2])
    · exact ((S.1 (t + a)).comp_add_const t a).prodMk ((S.2 (t + a)).comp_add_const t a)
    · exact ((S'.1 (t + b)).comp_add_const t b).prodMk ((S'.2 (t + b)).comp_add_const t b)
  have := congrFun e t
  exact Prod.ext_iff.1 this

private theorem Sol.not_equilibrium (H : Near g h) (S : Sol g h w z) {a : ℝ} (hz : z a = 0)
    (hg : g (w a) = 0) (t : ℝ) : w t = w a := by
  have S' : Sol g h (fun _ => w a) (fun _ => 0) := by
    refine ⟨fun t => hasDerivAt_const t _, fun t => ?_⟩
    simpa [hg, H.h_zero] using hasDerivAt_const t (0 : ℝ)
  simpa using (S.unique H S' (a := a) (b := a) rfl hz (t - a)).1

private theorem Sol.continuous (S : Sol g h w z) : Continuous w ∧ Continuous z :=
  ⟨continuous_iff_continuousAt.2 fun t => (S.1 t).continuousAt,
    continuous_iff_continuousAt.2 fun t => (S.2 t).continuousAt⟩

private theorem Near.g_continuous (H : Near g h) : Continuous g := by
  obtain ⟨K, hK⟩ := H.lip
  have h1 : Continuous fun x : ℝ => g x + h x 0 :=
    (continuous_snd.comp hK.continuous).comp (continuous_id.prodMk continuous_const)
  simpa [H.h_zero] using h1

private theorem Near.g_pos (H : Near g h) {w : ℝ} (h1 : -2 ≤ w) (h2 : w < -(23 / 20)) :
    0 < g w := by
  have := abs_le.1 (H.g_near w ⟨h1, by linarith⟩)
  rw [abs_of_neg (by linarith : w < 0)] at this
  nlinarith [this.1]

/-- The potential energy of the system. -/
private noncomputable def pot (g : ℝ → ℝ) (w : ℝ) : ℝ := -∫ x in (0 : ℝ)..w, g x

private theorem Near.pot_deriv (H : Near g h) (w : ℝ) : HasDerivAt (pot g) (-g w) w :=
  (H.g_continuous.integral_hasStrictDerivAt 0 w).hasDerivAt.neg

private theorem pot_zero : pot g 0 = 0 := by simp [pot]

private theorem Near.pot_near (H : Near g h) {w : ℝ} (hw : w ∈ Icc (-2 : ℝ) 0) :
    |pot g w - (-(w ^ 2 / 2 + w ^ 3 / 3))| ≤ 1 / 1000 * (w ^ 2 / 2) := by
  have hd : ∀ c x : ℝ, HasDerivAt
      (fun x => pot g x - (-(x ^ 2 / 2 + x ^ 3 / 3)) + c * (x ^ 2 / 2))
      (-(g x - (x + x ^ 2)) + c * x) x := by
    intro c x
    have h1 := (((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_pow 3 x).div_const 3)).neg
    have h2 := ((H.pot_deriv x).sub h1).add (((hasDerivAt_pow 2 x).div_const 2).const_mul c)
    refine h2.congr_deriv ?_
    norm_num
    ring
  have hcont : ∀ c, ContinuousOn
      (fun x => pot g x - (-(x ^ 2 / 2 + x ^ 3 / 3)) + c * (x ^ 2 / 2)) (Icc (-2) 0) :=
    fun c x _ => (hd c x).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Icc (-2 : ℝ) 0 := by norm_num
  have hb : ∀ x ∈ interior (Icc (-2 : ℝ) 0), |g x - (x + x ^ 2)| ≤ 1 / 1000 * (-x) := by
    intro x hx
    have hx' := interior_subset hx
    have := H.g_near x hx'
    rwa [abs_of_nonpos hx'.2] at this
  have a1 := antitoneOn_of_deriv_nonpos (convex_Icc (-2 : ℝ) 0) (hcont (1 / 1000))
    (fun x _ => (hd _ x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hd _ x).deriv]; linarith [(abs_le.1 (hb x hx)).1]) hw h0 hw.2
  have a2 := monotoneOn_of_deriv_nonneg (convex_Icc (-2 : ℝ) 0) (hcont (-(1 / 1000)))
    (fun x _ => (hd _ x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hd _ x).deriv]; linarith [(abs_le.1 (hb x hx)).2]) hw h0 hw.2
  simp only [pot_zero] at a1 a2
  norm_num at a1 a2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The orbit has stayed in the quadrant `w ≤ 0 ≤ z` up to time `t`. -/
private def Good (w z : ℝ → ℝ) (t : ℝ) : Prop := ∀ τ ∈ Icc 0 t, 0 ≤ z τ ∧ w τ ≤ 0

private theorem Good.mono {t t' : ℝ} (G : Good w z t) (ht : t' ≤ t) : Good w z t' :=
  fun τ hτ => G τ ⟨hτ.1, hτ.2.trans ht⟩

private theorem Good.w_mono (S : Sol g h w z) {t : ℝ} (G : Good w z t) :
    MonotoneOn w (Icc 0 t) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 t) S.continuous.1.continuousOn
    (fun x _ => (S.1 x).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [(S.1 x).deriv]; exact (G x (interior_subset hx)).1

/-- The energy along an orbit. -/
private noncomputable def en (g : ℝ → ℝ) (w z : ℝ → ℝ) (t : ℝ) : ℝ := z t ^ 2 / 2 + pot g (w t)

private theorem en_deriv (H : Near g h) (S : Sol g h w z) (t : ℝ) :
    HasDerivAt (en g w z) (z t * h (w t) (z t)) t := by
  have := (((S.2 t).pow 2).div_const 2).add ((H.pot_deriv (w t)).comp t (S.1 t))
  refine this.congr_deriv ?_
  norm_num
  ring

private theorem Good.en_near (H : Near g h) (S : Sol g h w z) {t : ℝ} (ht : 0 ≤ t)
    (G : Good w z t) : |en g w z t - en g w z 0| ≤ 1 / 1000 * (w t - w 0) := by
  have hd : ∀ c x : ℝ, HasDerivAt (fun x => en g w z x + c * w x)
      (z x * h (w x) (z x) + c * z x) x := fun c x =>
    (en_deriv H S x).add ((S.1 x).const_mul c)
  have hb : ∀ x ∈ interior (Icc 0 t), |z x * h (w x) (z x)| ≤ 1 / 1000 * z x := by
    intro x hx
    have hx' := (G x (interior_subset hx)).1
    rw [abs_mul, abs_of_nonneg hx', mul_comm]
    exact mul_le_mul_of_nonneg_right (H.h_le _ _) hx'
  have a1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hd (1 / 1000) x).continuousAt.continuousWithinAt)
    (fun x _ => (hd _ x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hd _ x).deriv]; linarith [(abs_le.1 (hb x hx)).1]) (left_mem_Icc.2 ht)
      (right_mem_Icc.2 ht) ht
  have a2 := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun x _ => (hd (-(1 / 1000)) x).continuousAt.continuousWithinAt)
    (fun x _ => (hd _ x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hd _ x).deriv]; linarith [(abs_le.1 (hb x hx)).2]) (left_mem_Icc.2 ht)
      (right_mem_Icc.2 ht) ht
  simp only at a1 a2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Orbit

/-- A continuous function that is below `c` at `T` stays below `c` near `T`. -/
private theorem lt_near {f : ℝ → ℝ} (hf : Continuous f) {T c : ℝ} (hc : f T < c) :
    ∃ ε > 0, ∀ t, |t - T| < ε → f t < c := by
  have := (hf.tendsto T).eventually (gt_mem_nhds hc)
  rw [Metric.eventually_nhds_iff] at this
  exact this

/-- An orbit of the system starting at `(s, 0)` with `-2 ≤ s ≤ -6/5`. -/
private structure Shot (g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (w z : ℝ → ℝ) (s : ℝ) : Prop where
  near : Near g h
  sol : Sol g h w z
  w_zero : w 0 = s
  z_zero : z 0 = 0
  mem : s ∈ Icc (-2 : ℝ) (-(6 / 5))

/-- The orbit turns back before reaching the saddle. -/
private def Turns (w z : ℝ → ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ z t < 0 ∧ ∀ τ ∈ Icc 0 t, w τ < 0

/-- The orbit passes above the saddle. -/
private def Passes (w z : ℝ → ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ 0 < w t ∧ ∀ τ ∈ Icc 0 t, 0 < z τ ∨ w τ < -(23 / 20)

/-- The orbit stays in the quadrant `w ≤ 0 ≤ z` for all positive times. -/
private def Stays (w z : ℝ → ℝ) : Prop := ∀ t, 0 ≤ t → 0 ≤ z t ∧ w t ≤ 0

section Shooting

variable {g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {w z : ℝ → ℝ} {s : ℝ}

private theorem Near.g_origin (H : Near g h) : g 0 = 0 := by
  simpa using H.g_near 0 (by norm_num)

private theorem Shot.g_start (Q : Shot g h w z s) : 0 < g s :=
  Q.near.g_pos Q.mem.1 (by linarith [Q.mem.2])

private theorem Shot.no_equilibrium (Q : Shot g h w z s) {t : ℝ} (hz : z t = 0) :
    g (w t) ≠ 0 := fun hg => by
  have := Q.sol.not_equilibrium Q.near hz hg 0
  rw [← this, Q.w_zero] at hg
  exact Q.g_start.ne' hg

private theorem Shot.z_deriv (Q : Shot g h w z s) {t : ℝ} (hz : z t = 0) :
    HasDerivAt z (g (w t)) t := by
  simpa [hz, Q.near.h_zero] using Q.sol.2 t

private theorem Shot.start_pos (Q : Shot g h w z s) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → 0 < z t ∧ w t < -(23 / 20) := by
  have hd := Q.z_deriv Q.z_zero
  rw [Q.w_zero] at hd
  obtain ⟨δ, hδ, h1⟩ := pos_after hd Q.g_start
  obtain ⟨ε, hε, h2⟩ := lt_near (T := 0) (c := -(23 / 20)) Q.sol.continuous.1
    (by rw [Q.w_zero]; linarith [Q.mem.2])
  refine ⟨min δ ε, lt_min hδ hε, fun t h0 ht => ⟨?_, h2 t ?_⟩⟩
  · simpa [Q.z_zero] using h1 t h0 (by simpa using ht.trans_le (min_le_left _ _))
  · simpa [abs_of_pos h0] using ht.trans_le (min_le_right _ _)

private theorem Shot.pos (Q : Shot g h w z s) {t : ℝ} (G : Good w z t) :
    ∀ τ ∈ Ioo 0 t, 0 < z τ := by
  intro τ hτ
  refine lt_of_le_of_ne (G τ (Ioo_subset_Icc_self hτ)).1 fun h0 => ?_
  have hmin : IsLocalMin z τ := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with x hx
    rw [← h0]
    exact (G x (Ioo_subset_Icc_self hx)).1
  exact Q.no_equilibrium h0.symm (hmin.hasDerivAt_eq_zero (Q.z_deriv h0.symm))

private theorem Shot.w_ge (Q : Shot g h w z s) {t : ℝ} (ht : 0 ≤ t) (G : Good w z t) :
    s ≤ w t := by
  rw [← Q.w_zero]
  exact G.w_mono Q.sol ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

private theorem Shot.w_ne (Q : Shot g h w z s) {t : ℝ} (hz : z t = 0) : w t ≠ 0 := fun h0 =>
  Q.no_equilibrium hz (by rw [h0, Q.near.g_origin])

private theorem Shot.first_zero (Q : Shot g h w z s) {t : ℝ} (ht : 0 ≤ t) (hz : z t < 0)
    (hw : ∀ τ ∈ Icc 0 t, w τ ≤ 0) : ∃ T, 0 < T ∧ T < t ∧ Good w z T ∧ z T = 0 ∧ w T < 0 ∧
      -(23 / 20) ≤ w T := by
  obtain ⟨T, hT0, hTt, hG, hfail⟩ := first_exit (P := fun t => 0 ≤ z t)
    (isClosed_le continuous_const Q.sol.continuous.2) (by simp [Q.z_zero]) ht (not_le.2 hz)
  have hgood : Good w z T := fun τ hτ => ⟨hG τ hτ, hw τ ⟨hτ.1, hτ.2.trans hTt.le⟩⟩
  have hTpos : 0 < T := by
    refine lt_of_le_of_ne hT0 fun h0 => ?_
    obtain ⟨δ, hδ, h1⟩ := Q.start_pos
    obtain ⟨t', h2, h3, h4⟩ := hfail δ hδ
    rw [← h0] at h2 h3
    exact h4 (h1 t' h2 (by simpa using h3)).1.le
  have hzT : z T = 0 := by
    refine le_antisymm (not_lt.1 fun h0 => ?_) (hG T ⟨hT0, le_rfl⟩)
    obtain ⟨ε, hε, h1⟩ := lt_near (f := fun t => -z t) (T := T) (c := 0)
      Q.sol.continuous.2.neg (by linarith)
    obtain ⟨t', h2, h3, h4⟩ := hfail ε hε
    have := h1 t' (by rw [abs_of_pos (by linarith)]; linarith)
    exact h4 (by linarith)
  refine ⟨T, hTpos, hTt, hgood, hzT, lt_of_le_of_ne (hw T ⟨hT0, hTt.le⟩) (Q.w_ne hzT), ?_⟩
  by_contra hlt
  have hp := Q.near.g_pos (Q.mem.1.trans (Q.w_ge hT0 hgood)) (not_le.1 hlt)
  obtain ⟨δ, hδ, h1⟩ := pos_after (Q.z_deriv hzT) hp
  obtain ⟨t', h2, h3, h4⟩ := hfail δ hδ
  have := h1 t' h2 h3
  rw [hzT] at this
  exact h4 this.le

private theorem Shot.trichotomy (Q : Shot g h w z s) : Turns w z ∨ Passes w z ∨ Stays w z := by
  by_contra! hc
  obtain ⟨hT, hP, hS⟩ := hc
  unfold Stays at hS
  push Not at hS
  obtain ⟨t₁, ht₁, hn⟩ := hS
  obtain ⟨T, hT0, -, hG, hfail⟩ := first_exit (P := fun t => 0 ≤ z t ∧ w t ≤ 0)
    ((isClosed_le continuous_const Q.sol.continuous.2).inter
      (isClosed_le Q.sol.continuous.1 continuous_const))
    (by simp only [Q.z_zero, Q.w_zero]; exact ⟨le_rfl, by linarith [Q.mem.2]⟩) ht₁
    (fun h => absurd (hn h.1) (not_lt.2 h.2))
  have hgood : Good w z T := hG
  obtain ⟨δ, hδ, hstart⟩ := Q.start_pos
  have hTpos : 0 < T := by
    refine lt_of_le_of_ne hT0 fun h0 => ?_
    obtain ⟨t', h2, h3, h4⟩ := hfail δ hδ
    rw [← h0] at h2 h3
    have := hstart t' h2 (by simpa using h3)
    exact h4 ⟨this.1.le, by linarith⟩
  have hend := hG T ⟨hT0, le_rfl⟩
  rcases hend.1.eq_or_lt with hz | hz
  · have hw : w T < 0 := lt_of_le_of_ne hend.2 (Q.w_ne hz.symm)
    obtain ⟨ε, hε, h1⟩ := lt_near Q.sol.continuous.1 hw
    obtain ⟨t', h2, h3, h4⟩ := hfail ε hε
    have hw' := h1 t' (by rw [abs_of_pos (by linarith)]; linarith)
    refine hT ⟨t', by linarith, not_le.1 fun h => h4 ⟨h, hw'.le⟩, fun τ hτ => ?_⟩
    rcases le_total τ T with h | h
    · exact (hgood.w_mono Q.sol ⟨hτ.1, h⟩ ⟨hT0, le_rfl⟩ h).trans_lt hw
    · exact h1 τ (by rw [abs_of_nonneg (by linarith)]; linarith [hτ.2])
  · obtain ⟨ε, hε, h1⟩ := lt_near (f := fun t => -z t) (T := T) (c := 0)
      Q.sol.continuous.2.neg (by linarith)
    have hw : w T = 0 := by
      refine le_antisymm hend.2 (not_lt.1 fun hw => ?_)
      obtain ⟨ε', hε', h1'⟩ := lt_near Q.sol.continuous.1 hw
      obtain ⟨t', h2, h3, h4⟩ := hfail (min ε ε') (lt_min hε hε')
      have e1 := h1 t' (by
        rw [abs_of_pos (by linarith)]; linarith [min_le_left ε ε'])
      have e2 := h1' t' (by
        rw [abs_of_pos (by linarith)]; linarith [min_le_right ε ε'])
      exact h4 ⟨by linarith, e2.le⟩
    obtain ⟨δ', hδ', h2⟩ := pos_after (Q.sol.1 T) hz
    set t := T + min ε δ' / 2 with ht
    have hm : 0 < min ε δ' := lt_min hε hδ'
    have hm1 := min_le_left ε δ'
    have hm2 := min_le_right ε δ'
    refine hP ⟨t, by linarith, by simpa [hw] using h2 t (by linarith) (by linarith),
      fun τ hτ => ?_⟩
    rcases hτ.1.eq_or_lt with h0 | h0
    · right; rw [← h0, Q.w_zero]; linarith [Q.mem.2]
    · left
      rcases lt_or_ge τ T with h | h
      · exact Q.pos hgood τ ⟨h0, h⟩
      · have := h1 τ (by rw [abs_of_nonneg (by linarith)]; linarith [hτ.2])
        linarith

private theorem Shot.first_top (Q : Shot g h w z s) (hP : Passes w z) :
    ∃ T, 0 < T ∧ Good w z T ∧ w T = 0 := by
  obtain ⟨t, ht, hwt, hO⟩ := hP
  obtain ⟨T, hT0, hTt, hG, hfail⟩ := first_exit (P := fun t => w t ≤ 0)
    (isClosed_le Q.sol.continuous.1 continuous_const)
    (by simp only [Q.w_zero]; linarith [Q.mem.2]) ht (not_le.2 hwt)
  have hwT : w T = 0 := by
    refine le_antisymm (hG T ⟨hT0, le_rfl⟩) (not_lt.1 fun h0 => ?_)
    obtain ⟨ε, hε, h1⟩ := lt_near Q.sol.continuous.1 h0
    obtain ⟨t', h2, h3, h4⟩ := hfail ε hε
    exact h4 (h1 t' (by rw [abs_of_pos (by linarith)]; linarith)).le
  refine ⟨T, lt_of_le_of_ne hT0 fun h0 => ?_, fun τ hτ => ⟨?_, hG τ hτ⟩, hwT⟩
  · rw [← h0, Q.w_zero] at hwT; linarith [Q.mem.2]
  · by_contra hz
    obtain ⟨T', h1, h2, -, h4, -, h6⟩ := Q.first_zero hτ.1 (not_le.1 hz)
      (fun x hx => hG x ⟨hx.1, hx.2.trans hτ.2⟩)
    rcases hO T' ⟨h1.le, by linarith [hτ.2]⟩ with h | h
    · exact h.ne' h4
    · linarith

private theorem Shot.not_turns_and_passes (Q : Shot g h w z s) (hT : Turns w z) :
    ¬ Passes w z := by
  rintro ⟨t₂, ht₂, hw₂, hO⟩
  obtain ⟨t₁, ht₁, hz₁, hI⟩ := hT
  have hlt : t₁ < t₂ := by
    by_contra hle
    exact absurd (hI t₂ ⟨ht₂, not_lt.1 hle⟩) (not_lt.2 hw₂.le)
  obtain ⟨T, h1, h2, -, h4, -, h6⟩ := Q.first_zero ht₁ hz₁ fun τ hτ => (hI τ hτ).le
  rcases hO T ⟨h1.le, by linarith⟩ with h | h
  · exact h.ne' h4
  · linarith

private theorem Turns.not_stays (hT : Turns w z) : ¬ Stays w z := fun hS => by
  obtain ⟨t, ht, hz, -⟩ := hT
  exact absurd (hS t ht).1 (not_le.2 hz)

private theorem Passes.not_stays (hP : Passes w z) : ¬ Stays w z := fun hS => by
  obtain ⟨t, ht, hw, -⟩ := hP
  exact absurd (hS t ht).2 (not_le.2 hw)

end Shooting

section Limits

variable {g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {w z : ℝ → ℝ} {s : ℝ}

private theorem Near.pot_nonpos (H : Near g h) {x : ℝ} (h1 : -(23 / 20) ≤ x) (h2 : x ≤ 0) :
    pot g x ≤ 0 := by
  have := (abs_le.1 (H.pot_near (w := x) ⟨by linarith, h2⟩)).2
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x + 23 / 20), sq_nonneg x]

private theorem Near.pot_ge (H : Near g h) {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 0) :
    -(1 / 6) - 1 / 500 ≤ pot g x := by
  have := (abs_le.1 (H.pot_near hx)).1
  nlinarith [mul_nonneg (sq_nonneg (x + 1)) (by linarith [hx.2] : (0 : ℝ) ≤ 1 / 2 - x),
    mul_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x + 2) (by linarith [hx.2] : (0 : ℝ) ≤ 2 - x)]

private theorem Shot.pot_start (Q : Shot g h w z s) :
    -(73 / 500) ≤ pot g s ∧ pot g s ≤ 2 / 3 + 1 / 500 := by
  obtain ⟨m1, m2⟩ := Q.mem
  have := abs_le.1 (Q.near.pot_near (w := s) ⟨m1, by linarith⟩)
  have e : 0 ≤ (-(6 / 5) - s) * (s ^ 2 + 3 / 10 * s - 9 / 25) :=
    mul_nonneg (by linarith) (by nlinarith)
  have e2 : 0 ≤ (s + 2) * (s ^ 2 - s / 2 + 1) := mul_nonneg (by linarith) (by nlinarith)
  constructor <;> nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + 2)
    (by linarith : (0 : ℝ) ≤ 2 - s)]

private theorem Shot.en_zero (Q : Shot g h w z s) : en g w z 0 = pot g s := by
  simp [en, Q.w_zero, Q.z_zero]

private theorem Shot.en_near (Q : Shot g h w z s) {t : ℝ} (ht : 0 ≤ t) (G : Good w z t) :
    |en g w z t - pot g s| ≤ 1 / 500 := by
  have h1 := G.en_near Q.near Q.sol ht
  rw [Q.en_zero, Q.w_zero] at h1
  linarith [(G t ⟨ht, le_rfl⟩).2, Q.mem.1]

private theorem Shot.w_mem (Q : Shot g h w z s) {t : ℝ} (ht : 0 ≤ t) (G : Good w z t) :
    w t ∈ Icc (-2 : ℝ) 0 :=
  ⟨Q.mem.1.trans (Q.w_ge ht G), (G t ⟨ht, le_rfl⟩).2⟩

private theorem Shot.z_le (Q : Shot g h w z s) {t : ℝ} (ht : 0 ≤ t) (G : Good w z t) :
    z t ≤ 2 := by
  have h1 := (abs_le.1 (Q.en_near ht G)).2
  have h2 := Q.near.pot_ge (Q.w_mem ht G)
  have h3 := Q.pot_start.2
  unfold en at h1
  nlinarith [(G t ⟨ht, le_rfl⟩).1]

/-- A function that is monotone and bounded above on `[0, ∞)` converges. -/
private theorem mono_tendsto {f : ℝ → ℝ} {B : ℝ} (hm : MonotoneOn f (Ici 0))
    (hb : ∀ t, 0 ≤ t → f t ≤ B) : ∃ L, Tendsto f atTop (𝓝 L) := by
  have h1 : Monotone fun t => f (max t 0) := fun a b hab =>
    hm (mem_Ici.2 (le_max_right a 0)) (mem_Ici.2 (le_max_right b 0)) (max_le_max_right 0 hab)
  have h2 := tendsto_atTop_ciSup h1 ⟨B, by rintro _ ⟨t, rfl⟩; exact hb _ (le_max_right _ _)⟩
  refine ⟨_, h2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [max_eq_left ht]

private theorem Near.f_continuous (H : Near g h) :
    Continuous fun p : ℝ × ℝ => g p.1 + h p.1 p.2 := by
  obtain ⟨K, hK⟩ := H.lip
  exact continuous_snd.comp hK.continuous

private theorem Shot.tendsto (Q : Shot g h w z s) (hS : Stays w z) :
    Tendsto w atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0) := by
  have G : ∀ t, Good w z t := fun t τ hτ => hS τ hτ.1
  have hwm : MonotoneOn w (Ici 0) := fun a ha b hb hab =>
    (G b).w_mono Q.sol ⟨ha, hab⟩ ⟨hb, le_rfl⟩ hab
  obtain ⟨L, hL⟩ := mono_tendsto hwm fun t ht => (hS t ht).2
  have hEd : ∀ x : ℝ, HasDerivAt (fun x => en g w z x + 1 / 1000 * w x)
      (z x * h (w x) (z x) + 1 / 1000 * z x) x := fun x =>
    (en_deriv Q.near Q.sol x).add ((Q.sol.1 x).const_mul _)
  have hEm : MonotoneOn (fun x => en g w z x + 1 / 1000 * w x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hEd x).continuousAt.continuousWithinAt)
      (fun x _ => (hEd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hEd x).deriv]
    have h1 := (hS x (interior_subset hx)).1
    have h2 := (abs_le.1 (Q.near.h_le (w x) (z x))).1
    nlinarith
  obtain ⟨e, he⟩ := mono_tendsto (B := 1) hEm fun t ht => by
    have h1 := (abs_le.1 (Q.en_near ht (G t))).2
    linarith [Q.pot_start.2, (hS t ht).2]
  have hpot : Tendsto (fun t => pot g (w t)) atTop (𝓝 (pot g L)) :=
    ((Q.near.pot_deriv L).continuousAt.tendsto).comp hL
  have hz2 : Tendsto (fun t => z t ^ 2) atTop (𝓝 (2 * (e - 1 / 1000 * L - pot g L))) := by
    refine (((he.sub (hL.const_mul _)).sub hpot).const_mul 2).congr fun t => ?_
    simp only [en]
    ring
  have hz1 : Tendsto z atTop (𝓝 √(2 * (e - 1 / 1000 * L - pot g L))) := by
    refine hz2.sqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact Real.sqrt_sq (hS t ht).1
  have hr := deriv_limit_zero Q.sol.1 hL hz1
  rw [hr] at hz1
  have hgL : g L = 0 := by
    have h1 : Tendsto (fun t => g (w t) + h (w t) (z t)) atTop (𝓝 (g L + h L 0)) :=
      (Q.near.f_continuous.tendsto (L, 0)).comp (hL.prodMk_nhds hz1)
    rw [Q.near.h_zero, add_zero] at h1
    exact deriv_limit_zero Q.sol.2 hz1 h1
  have hLm : L ∈ Icc (-2 : ℝ) 0 := by
    refine isClosed_Icc.mem_of_tendsto hL ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using Q.w_mem ht (G t)
  suffices L = 0 by rw [this] at hL; exact ⟨hL, hz1⟩
  by_contra hL0
  have hLneg : L < 0 := lt_of_le_of_ne hLm.2 hL0
  have hn := abs_le.1 (Q.near.g_near L hLm)
  rw [hgL, abs_of_neg hLneg] at hn
  have h1 : -(1001 / 1000) ≤ L := by nlinarith [hn.1, hn.2]
  have h2 : L ≤ -(999 / 1000) := by nlinarith [hn.1, hn.2]
  have hEl : Tendsto (en g w z) atTop (𝓝 (0 ^ 2 / 2 + pot g L)) :=
    ((hz1.pow 2).div_const 2).add hpot
  have hEge : pot g s - 1 / 500 ≤ 0 ^ 2 / 2 + pot g L := by
    refine ge_of_tendsto hEl ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    linarith [(abs_le.1 (Q.en_near ht (G t))).1]
  have h3 := (abs_le.1 (Q.near.pot_near hLm)).2
  have h4 := Q.pot_start.1
  nlinarith [mul_nonneg (by linarith : 0 ≤ L + 1001 / 1000) (by linarith : 0 ≤ -(999 / 1000) - L)]

private theorem Shot.tendsto_en (Q : Shot g h w z s) (hS : Stays w z) :
    Tendsto (en g w z) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := Q.tendsto hS
  have h3 : Tendsto (fun t => pot g (w t)) atTop (𝓝 (pot g 0)) :=
    ((Q.near.pot_deriv 0).continuousAt.tendsto).comp h1
  have h4 := ((h2.pow 2).div_const 2).add h3
  rw [pot_zero] at h4
  norm_num at h4
  exact h4

private theorem Shot.turns_of_right (Q : Shot g h w z s) (hs : s = -(6 / 5)) : Turns w z := by
  have hp := (abs_le.1 (Q.near.pot_near (w := s) ⟨Q.mem.1, by linarith [Q.mem.2]⟩)).2
  have hp : pot g s < -(1 / 500) := by rw [hs] at hp ⊢; norm_num at hp ⊢; linarith
  rcases Q.trichotomy with h | h | h
  · exact h
  · obtain ⟨T, hT, hG, hw⟩ := Q.first_top h
    have := (abs_le.1 (Q.en_near hT.le hG)).2
    simp only [en, hw, pot_zero] at this
    nlinarith [sq_nonneg (z T)]
  · have : 0 ≤ pot g s + 1 / 500 := by
      refine le_of_tendsto (Q.tendsto_en h) ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      linarith [(abs_le.1 (Q.en_near ht fun τ hτ => h τ hτ.1)).2]
    linarith

private theorem Shot.passes_of_left (Q : Shot g h w z s) (hs : s = -2) : Passes w z := by
  have hp := (abs_le.1 (Q.near.pot_near (w := s) ⟨Q.mem.1, by linarith [Q.mem.2]⟩)).1
  have hp : 1 / 500 < pot g s := by rw [hs] at hp ⊢; norm_num at hp ⊢; linarith
  rcases Q.trichotomy with h | h | h
  · obtain ⟨t, ht, hz, hw⟩ := h
    obtain ⟨T, hT, -, hG, hzT, hwT, hwT'⟩ := Q.first_zero ht hz fun τ hτ => (hw τ hτ).le
    have h1 := (abs_le.1 (Q.en_near hT.le hG)).1
    have h2 := Q.near.pot_nonpos hwT' hwT.le
    simp only [en, hzT] at h1
    linarith
  · exact h
  · have : pot g s - 1 / 500 ≤ 0 := by
      refine ge_of_tendsto (Q.tendsto_en h) ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      linarith [(abs_le.1 (Q.en_near ht fun τ hτ => h τ hτ.1)).1]
    linarith

end Limits

section Sign

variable {g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {w z : ℝ → ℝ} {s : ℝ}

private theorem Shot.en_mono (Q : Shot g h w z s)
    (hh : ∀ x y, -2 ≤ x → x ≤ 0 → 0 < y → y ≤ 2 → 0 < h x y) {t : ℝ} (G : Good w z t) :
    MonotoneOn (en g w z) (Icc 0 t) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (en_deriv Q.near Q.sol x).continuousAt.continuousWithinAt)
    (fun x _ => (en_deriv Q.near Q.sol x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(en_deriv Q.near Q.sol x).deriv]
  rw [interior_Icc] at hx
  have hw := Q.w_mem hx.1.le (G.mono hx.2.le)
  exact (mul_pos (Q.pos G x hx) (hh _ _ hw.1 hw.2 (Q.pos G x hx)
    (Q.z_le hx.1.le (G.mono hx.2.le)))).le

private theorem Shot.en_anti (Q : Shot g h w z s)
    (hh : ∀ x y, -2 ≤ x → x ≤ 0 → 0 < y → y ≤ 2 → h x y < 0) {t : ℝ} (G : Good w z t) :
    AntitoneOn (en g w z) (Icc 0 t) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun x _ => (en_deriv Q.near Q.sol x).continuousAt.continuousWithinAt)
    (fun x _ => (en_deriv Q.near Q.sol x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(en_deriv Q.near Q.sol x).deriv]
  rw [interior_Icc] at hx
  have hw := Q.w_mem hx.1.le (G.mono hx.2.le)
  exact (mul_neg_of_pos_of_neg (Q.pos G x hx) (hh _ _ hw.1 hw.2 (Q.pos G x hx)
    (Q.z_le hx.1.le (G.mono hx.2.le)))).le

private theorem Shot.pot_neg_of_stays (Q : Shot g h w z s)
    (hh : ∀ x y, -2 ≤ x → x ≤ 0 → 0 < y → y ≤ 2 → 0 < h x y) (hS : Stays w z) :
    pot g s < 0 := by
  have G : ∀ t, Good w z t := fun t τ hτ => hS τ hτ.1
  have h1 : en g w z 0 < en g w z 1 := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun x _ => (en_deriv Q.near Q.sol x).continuousAt.continuousWithinAt) (fun x hx => ?_)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    rw [(en_deriv Q.near Q.sol x).deriv]
    rw [interior_Icc] at hx
    have hw := Q.w_mem hx.1.le (G x)
    exact mul_pos (Q.pos (G 1) x hx) (hh _ _ hw.1 hw.2 (Q.pos (G 1) x hx) (Q.z_le hx.1.le (G x)))
  have h2 : en g w z 1 ≤ 0 := by
    refine ge_of_tendsto (Q.tendsto_en hS) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact Q.en_mono hh (G t) ⟨zero_le_one, ht⟩ ⟨zero_le_one.trans ht, le_rfl⟩ ht
  rw [← Q.en_zero]
  linarith

private theorem Shot.pot_pos_of_stays (Q : Shot g h w z s)
    (hh : ∀ x y, -2 ≤ x → x ≤ 0 → 0 < y → y ≤ 2 → h x y < 0) (hS : Stays w z) :
    0 < pot g s := by
  have G : ∀ t, Good w z t := fun t τ hτ => hS τ hτ.1
  have h1 : en g w z 1 < en g w z 0 := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun x _ => (en_deriv Q.near Q.sol x).continuousAt.continuousWithinAt) (fun x hx => ?_)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    rw [(en_deriv Q.near Q.sol x).deriv]
    rw [interior_Icc] at hx
    have hw := Q.w_mem hx.1.le (G x)
    exact mul_neg_of_pos_of_neg (Q.pos (G 1) x hx)
      (hh _ _ hw.1 hw.2 (Q.pos (G 1) x hx) (Q.z_le hx.1.le (G x)))
  have h2 : 0 ≤ en g w z 1 := by
    refine le_of_tendsto (Q.tendsto_en hS) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact Q.en_anti hh (G t) ⟨zero_le_one, ht⟩ ⟨zero_le_one.trans ht, le_rfl⟩ ht
  rw [← Q.en_zero]
  linarith

end Sign

section Unique

variable {g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {w z w' z' : ℝ → ℝ} {s s' : ℝ}

private theorem Shot.stays_pos (Q : Shot g h w z s) (hS : Stays w z) {t : ℝ} (ht : 0 < t) :
    0 < z t :=
  Q.pos (t := t + 1) (fun τ hτ => hS τ hτ.1) t ⟨ht, by linarith⟩

private theorem Shot.stays_neg (Q : Shot g h w z s) (hS : Stays w z) {t : ℝ} (ht : 0 ≤ t) :
    w t < 0 := by
  refine lt_of_le_of_ne (hS t ht).2 fun h0 => ?_
  have hz : 0 < z t := lt_of_le_of_ne (hS t ht).1 fun h1 => Q.w_ne h1.symm h0
  obtain ⟨δ, hδ, h1⟩ := pos_after (Q.sol.1 t) hz
  have h2 := h1 (t + δ / 2) (by linarith) (by linarith)
  linarith [(hS (t + δ / 2) (by linarith)).2]

/-- Two orbits converging to the saddle that remain in the local box `|w|, |z| ≤ ρ` from their
respective crossings onward and meet the same vertical line meet it at the same point. -/
private theorem saddle_graph {ρ : ℝ}
    (hs : ∀ w w' z z', |w| ≤ ρ → |w'| ≤ ρ → |z| ≤ ρ → |z'| ≤ ρ →
      |(g w + h w z) - (g w' + h w' z') - (w - w')| ≤ 1 / 4 * (|w - w'| + |z - z'|))
    (S : Sol g h w z) (S' : Sol g h w' z') {a b : ℝ}
    (h1 : ∀ t, 0 ≤ t → |w (t + a)| ≤ ρ ∧ |z (t + a)| ≤ ρ ∧ |w' (t + b)| ≤ ρ ∧ |z' (t + b)| ≤ ρ)
    (hw : Tendsto w atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0)) (hw' : Tendsto w' atTop (𝓝 0))
    (hz' : Tendsto z' atTop (𝓝 0)) (hab : w a = w' b) : z a = z' b := by
  set q : ℝ → ℝ := fun t => (w (t + a) - w' (t + b)) * (z (t + a) - z' (t + b)) with hq
  have hd : ∀ t, HasDerivAt q ((z (t + a) - z' (t + b)) * (z (t + a) - z' (t + b)) +
      (w (t + a) - w' (t + b)) * ((g (w (t + a)) + h (w (t + a)) (z (t + a))) -
        (g (w' (t + b)) + h (w' (t + b)) (z' (t + b))))) t := fun t =>
    (((S.1 (t + a)).comp_add_const t a).sub ((S'.1 (t + b)).comp_add_const t b)).mul
      (((S.2 (t + a)).comp_add_const t a).sub ((S'.2 (t + b)).comp_add_const t b))
  have hge : ∀ t, 0 ≤ t → 1 / 2 * (z (t + a) - z' (t + b)) ^ 2 ≤
      (z (t + a) - z' (t + b)) * (z (t + a) - z' (t + b)) +
      (w (t + a) - w' (t + b)) * ((g (w (t + a)) + h (w (t + a)) (z (t + a))) -
        (g (w' (t + b)) + h (w' (t + b)) (z' (t + b)))) := by
    intro t ht
    obtain ⟨b1, b2, b3, b4⟩ := h1 t ht
    have h2 := hs _ _ _ _ b1 b3 b2 b4
    set x := w (t + a) - w' (t + b)
    set y := z (t + a) - z' (t + b)
    set F := g (w (t + a)) + h (w (t + a)) (z (t + a)) -
      (g (w' (t + b)) + h (w' (t + b)) (z' (t + b)))
    have h3 : |x * (F - x)| ≤ |x| * (1 / 4 * (|x| + |y|)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 := (abs_le.1 h3).1
    nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|), sq_nonneg x, sq_nonneg y]
  have hm : MonotoneOn q (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x).deriv]
    exact le_trans (by positivity) (hge x (interior_subset hx))
  have hlim : Tendsto q atTop (𝓝 0) := by
    have e1 := tendsto_atTop_add_const_right atTop a tendsto_id
    have e2 := tendsto_atTop_add_const_right atTop b tendsto_id
    simpa using ((hw.comp e1).sub (hw'.comp e2)).mul ((hz.comp e1).sub (hz'.comp e2))
  by_contra hne
  have hpos := lt_of_lt_of_le (by
    have : z (0 + a) - z' (0 + b) ≠ 0 := by simpa using sub_ne_zero.2 hne
    positivity) (hge 0 le_rfl)
  obtain ⟨δ, hδ, h2⟩ := pos_after (hd 0) hpos
  have h3 := h2 (δ / 2) (by linarith) (by linarith)
  have h4 : q 0 = 0 := by simp [hq, hab]
  rw [h4] at h3
  have h5 : q (δ / 2) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (δ / 2)] with t ht
    exact hm (by simp; linarith) (by simp; linarith) ht
  linarith

private theorem Shot.start_eq_of_meet (Q : Shot g h w z s) (Q' : Shot g h w' z' s')
    (hS : Stays w z) (hS' : Stays w' z') {a b : ℝ} (h1 : w a = w' b)
    (h2 : z a = z' b) : s = s' := by
  have key := Q.sol.unique Q.near Q'.sol h1 h2
  rcases lt_trichotomy a b with hab | hab | hab
  · have := (key (-a)).2
    rw [neg_add_cancel, Q.z_zero] at this
    exact absurd this (Q'.stays_pos hS' (by linarith)).ne
  · have := (key (-a)).1
    rw [hab, neg_add_cancel, Q.w_zero, Q'.w_zero] at this
    exact this
  · have := (key (-b)).2
    rw [neg_add_cancel, Q'.z_zero] at this
    exact absurd this (Q.stays_pos hS (by linarith)).ne'

private theorem Shot.start_unique (Q : Shot g h w z s) (Q' : Shot g h w' z' s')
    (hS : Stays w z) (hS' : Stays w' z') : s = s' := by
  obtain ⟨ρ, hρ, hs⟩ := Q.near.saddle
  obtain ⟨l1, l2⟩ := Q.tendsto hS
  obtain ⟨l3, l4⟩ := Q'.tendsto hS'
  have hev : ∀ᶠ t in atTop, (|w t| ≤ ρ ∧ |z t| ≤ ρ) ∧ |w' t| ≤ ρ ∧ |z' t| ≤ ρ := by
    have key : ∀ {f : ℝ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ᶠ t in atTop, |f t| ≤ ρ := fun hf => by
      have := hf.eventually (Metric.closedBall_mem_nhds 0 hρ)
      simpa [Real.dist_eq] using this
    exact ((key l1).and (key l2)).and ((key l3).and (key l4))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  set T := max T₀ 0
  have hT : ∀ t, T ≤ t → (|w t| ≤ ρ ∧ |z t| ≤ ρ) ∧ |w' t| ≤ ρ ∧ |z' t| ≤ ρ := fun t ht =>
    hT₀ t ((le_max_left _ _).trans ht)
  have hT0 : 0 ≤ T := le_max_right _ _
  -- an orbit converging to `0` takes every value between its value at `T` and `0`
  have ivt : ∀ {f : ℝ → ℝ} {c : ℝ}, Continuous f → Tendsto f atTop (𝓝 0) → f T ≤ c → c < 0 →
      ∃ b, T ≤ b ∧ f b = c := by
    intro f c hf hl h1 h2
    obtain ⟨b, hb1, hb2⟩ := ((hl.eventually (lt_mem_nhds h2)).and (eventually_ge_atTop T)).exists
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hb2 hf.continuousOn ⟨h1, hb1.le⟩
    exact ⟨x, hx.1, hx'⟩
  rcases le_total (w' T) (w T) with hle | hle
  · obtain ⟨b, hb, hbw⟩ := ivt Q'.sol.continuous.1 l3 hle (Q.stays_neg hS hT0)
    refine Q.start_eq_of_meet Q' hS hS' hbw.symm (saddle_graph hs Q.sol Q'.sol
      (fun t ht => ?_) l1 l2 l3 l4 hbw.symm)
    have e1 := hT (t + T) (by linarith)
    have e2 := hT (t + b) (by linarith)
    exact ⟨e1.1.1, e1.1.2, e2.2.1, e2.2.2⟩
  · obtain ⟨a, ha, haw⟩ := ivt Q.sol.continuous.1 l1 hle (Q'.stays_neg hS' hT0)
    refine Q.start_eq_of_meet Q' hS hS' haw (saddle_graph hs Q.sol Q'.sol
      (fun t ht => ?_) l1 l2 l3 l4 haw)
    have e1 := hT (t + a) (by linarith)
    have e2 := hT (t + T) (by linarith)
    exact ⟨e1.1.1, e1.1.2, e2.2.1, e2.2.2⟩

end Unique

section Connect

variable {g : ℝ → ℝ} {h : ℝ → ℝ → ℝ}

/-- The right-hand side of the system as a joint function of a parameter and the state. -/
private def fieldOf (Φ : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, p.2.2, Φ p.1 p.2.1 p.2.2)

/-- A family of planar systems with a jointly Lipschitz field, each close to the model system. -/
private structure Family (Φ : ℝ → ℝ → ℝ → ℝ) : Prop where
  lip : ∃ K : NNReal, LipschitzWith K (fieldOf Φ)
  near : ∀ ν ∈ Icc (0 : ℝ) 1, Near (fun x => Φ ν x 0) fun x y => Φ ν x y - Φ ν x 0
  pos : ∀ x y, -2 ≤ x → x ≤ 0 → 0 < y → y ≤ 2 → 0 < Φ 1 x y - Φ 1 x 0 ∧ Φ 1 x (-y) - Φ 1 x 0 < 0
  neg : ∀ x y, -2 ≤ x → x ≤ 0 → 0 < y → y ≤ 2 → Φ 0 x y - Φ 0 x 0 < 0 ∧ 0 < Φ 0 x (-y) - Φ 0 x 0

private theorem isOpen_passes {X : Type*} [TopologicalSpace X] {w z : ℝ → X → ℝ}
    (hw : Continuous fun p : ℝ × X => w p.1 p.2) (hz : Continuous fun p : ℝ × X => z p.1 p.2) :
    IsOpen {q | Passes (fun t => w t q) fun t => z t q} := by
  have e : {q | Passes (fun t => w t q) fun t => z t q} = ⋃ t ∈ Ici (0 : ℝ),
      {q | 0 < w t q} ∩ {q | ∀ τ ∈ Icc 0 t, (τ, q) ∈
        {p : ℝ × X | 0 < z p.1 p.2 ∨ w p.1 p.2 < -(23 / 20)}} := by
    ext q
    simp only [Passes, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Ici, exists_prop]
  rw [e]
  refine isOpen_biUnion fun t _ => (isOpen_lt continuous_const
    (hw.comp (continuous_const.prodMk continuous_id))).inter (isOpen_forall_Icc ?_ _ _)
  rw [ofPred_or]
  exact (isOpen_lt continuous_const hz).union (isOpen_lt hw continuous_const)

private theorem isOpen_turns {X : Type*} [TopologicalSpace X] {w z : ℝ → X → ℝ}
    (hw : Continuous fun p : ℝ × X => w p.1 p.2) (hz : Continuous fun p : ℝ × X => z p.1 p.2) :
    IsOpen {q | Turns (fun t => w t q) fun t => z t q} := by
  have e : {q | Turns (fun t => w t q) fun t => z t q} = ⋃ t ∈ Ici (0 : ℝ),
      {q | z t q < 0} ∩ {q | ∀ τ ∈ Icc 0 t, (τ, q) ∈ {p : ℝ × X | w p.1 p.2 < 0}} := by
    ext q
    simp only [Turns, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Ici, exists_prop]
  rw [e]
  exact isOpen_biUnion fun t _ => (isOpen_lt
    (hz.comp (continuous_const.prodMk continuous_id)) continuous_const).inter
    (isOpen_forall_Icc (isOpen_lt hw continuous_const) _ _)

/-- For a fixed system, the starting points split at a unique critical one. -/
private theorem exists_critical {w z : ℝ → ℝ → ℝ}
    (hw : Continuous fun p : ℝ × ℝ => w p.1 p.2) (hz : Continuous fun p : ℝ × ℝ => z p.1 p.2)
    (Q : ∀ s ∈ Icc (-2 : ℝ) (-(6 / 5)), Shot g h (fun t => w t s) (fun t => z t s) s) :
    ∃ σ ∈ Icc (-2 : ℝ) (-(6 / 5)), Stays (fun t => w t σ) (fun t => z t σ) ∧
      (∀ s ∈ Icc (-2 : ℝ) (-(6 / 5)), s < σ → Passes (fun t => w t s) fun t => z t s) ∧
      ∀ s ∈ Icc (-2 : ℝ) (-(6 / 5)), σ < s → Turns (fun t => w t s) fun t => z t s := by
  have hP := isOpen_passes hw hz
  have hT := isOpen_turns hw hz
  have split : ∀ a b, -2 ≤ a → a ≤ b → b ≤ -(6 / 5) →
      Passes (fun t => w t a) (fun t => z t a) → Turns (fun t => w t b) (fun t => z t b) →
      ∃ σ ∈ Icc a b, Stays (fun t => w t σ) (fun t => z t σ) := by
    intro a b ha hab hb h1 h2
    by_contra! hc
    obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_Icc (a := a) (b := b) _ _ hP hT
      (fun s hs => by
        rcases (Q s ⟨ha.trans hs.1, hs.2.trans hb⟩).trichotomy with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h (hc s hs))
      ⟨a, left_mem_Icc.2 hab, h1⟩ ⟨b, right_mem_Icc.2 hab, h2⟩
    exact (Q x ⟨ha.trans hx.1, hx.2.trans hb⟩).not_turns_and_passes hx2 hx1
  have hl : (-2 : ℝ) ∈ Icc (-2 : ℝ) (-(6 / 5)) := by norm_num
  have hr : (-(6 / 5) : ℝ) ∈ Icc (-2 : ℝ) (-(6 / 5)) := by norm_num
  have h1 := (Q _ hl).passes_of_left rfl
  have h2 := (Q _ hr).turns_of_right rfl
  obtain ⟨σ, hσ, hS⟩ := split _ _ le_rfl hl.2 le_rfl h1 h2
  refine ⟨σ, hσ, hS, fun s hs hlt => ?_, fun s hs hlt => ?_⟩
  · rcases (Q s hs).trichotomy with h | h | h
    · obtain ⟨σ', hσ', hS'⟩ := split _ _ le_rfl hs.1 hs.2 h1 h
      have := (Q σ' ⟨hσ'.1, hσ'.2.trans hs.2⟩).start_unique (Q σ hσ) hS' hS
      linarith [hσ'.2]
    · exact h
    · linarith [(Q s hs).start_unique (Q σ hσ) h hS]
  · rcases (Q s hs).trichotomy with h | h | h
    · exact h
    · obtain ⟨σ', hσ', hS'⟩ := split _ _ hs.1 hs.2 le_rfl h h2
      have := (Q σ' ⟨hs.1.trans hσ'.1, hσ'.2⟩).start_unique (Q σ hσ) hS' hS
      linarith [hσ'.1]
    · linarith [(Q s hs).start_unique (Q σ hσ) h hS]

private theorem Near.pot_lt (H : Near g h) {a b : ℝ} (ha : -2 ≤ a) (hab : a < b)
    (hb : b ≤ -(6 / 5)) : pot g b < pot g a := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x _ => (H.pot_deriv x).continuousAt.continuousWithinAt) (fun x hx => ?_)
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  rw [interior_Icc] at hx
  rw [(H.pot_deriv x).deriv, neg_lt_zero]
  exact H.g_pos (by linarith [hx.1]) (by linarith [hx.2])

/-- A family whose damping changes sign contains a system with a homoclinic orbit. -/
private theorem Family.exists_homoclinic {Φ : ℝ → ℝ → ℝ → ℝ} (H : Family Φ) :
    ∃ ν ∈ Icc (0 : ℝ) 1, ∃ w z : ℝ → ℝ, (∀ t, HasDerivAt w (z t) t) ∧
      (∀ t, HasDerivAt z (Φ ν (w t) (z t)) t) ∧ (∀ t, w t ∈ Icc (-2 : ℝ) 0 ∧ |z t| ≤ 2) ∧
      w 0 ≠ 0 ∧ Tendsto w atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0) ∧
      Tendsto w atBot (𝓝 0) ∧ Tendsto z atBot (𝓝 0) := by
  obtain ⟨K, hK⟩ := H.lip
  obtain ⟨φ, h0, hφ, hc⟩ := exists_flow hK
  have hν : ∀ ν s t, (φ t (ν, s, 0)).1 = ν := by
    intro ν s t
    have hd : ∀ t, HasDerivAt (fun t => (φ t (ν, s, 0)).1) 0 t := fun t => (hφ (ν, s, 0) t).fst
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    simpa [h0] using this
  set W : ℝ → ℝ × ℝ → ℝ := fun t q => (φ t (q.1, q.2, 0)).2.1 with hW
  set Z : ℝ → ℝ × ℝ → ℝ := fun t q => (φ t (q.1, q.2, 0)).2.2 with hZ
  have hj : Continuous fun p : ℝ × ℝ × ℝ => φ p.1 (p.2.1, p.2.2, 0) :=
    hc.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1, p.2.2, (0 : ℝ))))
  have hWc : Continuous fun p : ℝ × ℝ × ℝ => W p.1 p.2 := (hj.snd).fst
  have hZc : Continuous fun p : ℝ × ℝ × ℝ => Z p.1 p.2 := (hj.snd).snd
  have hneg : Continuous fun p : ℝ × ℝ × ℝ => ((-p.1, p.2) : ℝ × ℝ × ℝ) := by fun_prop
  have hWc' : Continuous fun p : ℝ × ℝ × ℝ => W (-p.1) p.2 := hWc.comp hneg
  have hZc' : Continuous fun p : ℝ × ℝ × ℝ => -Z (-p.1) p.2 := (hZc.comp hneg).neg
  have hsol : ∀ ν s, Sol (fun x => Φ ν x 0) (fun x y => Φ ν x y - Φ ν x 0)
      (fun t => W t (ν, s)) fun t => Z t (ν, s) := by
    intro ν s
    refine ⟨fun t => (hφ (ν, s, 0) t).snd.fst, fun t => ?_⟩
    have h3 : HasDerivAt (fun t => Z t (ν, s))
        (Φ (φ t (ν, s, 0)).1 (W t (ν, s)) (Z t (ν, s))) t := (hφ (ν, s, 0) t).snd.snd
    refine h3.congr_deriv ?_
    rw [hν]
    ring
  have QF : ∀ ν ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-2 : ℝ) (-(6 / 5)),
      Shot (fun x => Φ ν x 0) (fun x y => Φ ν x y - Φ ν x 0)
        (fun t => W t (ν, s)) (fun t => Z t (ν, s)) s := fun ν hν s hs =>
    ⟨H.near ν hν, hsol ν s, by simp [hW, h0], by simp [hZ, h0], hs⟩
  have QB : ∀ ν ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-2 : ℝ) (-(6 / 5)),
      Shot (fun x => Φ ν x 0) (fun x y => Φ ν x (-y) - Φ ν x 0)
        (fun t => W (-t) (ν, s)) (fun t => -Z (-t) (ν, s)) s := fun ν hν s hs =>
    ⟨(H.near ν hν).reverse, (hsol ν s).reverse, by simp [hW, h0], by simp [hZ, h0], hs⟩
  have CF := fun ν (hν : ν ∈ Icc (0 : ℝ) 1) => exists_critical (w := fun t s => W t (ν, s))
    (z := fun t s => Z t (ν, s)) (hWc.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ => ((p.1, ν, p.2) : ℝ × ℝ × ℝ))) (hZc.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ => ((p.1, ν, p.2) : ℝ × ℝ × ℝ))) (QF ν hν)
  have CB := fun ν (hν : ν ∈ Icc (0 : ℝ) 1) => exists_critical (w := fun t s => W (-t) (ν, s))
    (z := fun t s => -Z (-t) (ν, s)) (hWc'.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ => ((p.1, ν, p.2) : ℝ × ℝ × ℝ))) (hZc'.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ => ((p.1, ν, p.2) : ℝ × ℝ × ℝ))) (QB ν hν)
  -- a common critical starting point gives the homoclinic orbit
  suffices ∃ ν ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-2 : ℝ) (-(6 / 5)),
      Stays (fun t => W t (ν, s)) (fun t => Z t (ν, s)) ∧
      Stays (fun t => W (-t) (ν, s)) (fun t => -Z (-t) (ν, s)) by
    obtain ⟨ν, hν, s, hs, h1, h2⟩ := this
    have F := QF ν hν s hs
    have B := QB ν hν s hs
    obtain ⟨l1, l2⟩ := F.tendsto h1
    obtain ⟨l3, l4⟩ := B.tendsto h2
    refine ⟨ν, hν, fun t => W t (ν, s), fun t => Z t (ν, s), (hsol ν s).1, fun t => ?_,
      fun t => ?_, ?_, l1, l2, ?_, ?_⟩
    · simpa using (hsol ν s).2 t
    · rcases le_total 0 t with ht | ht
      · have G : Good (fun t => W t (ν, s)) (fun t => Z t (ν, s)) t := fun τ hτ => h1 τ hτ.1
        refine ⟨F.w_mem ht G, abs_le.2 ⟨?_, F.z_le ht G⟩⟩
        linarith [(h1 t ht).1]
      · have ht' : 0 ≤ -t := by linarith
        have G : Good (fun t => W (-t) (ν, s)) (fun t => -Z (-t) (ν, s)) (-t) :=
          fun τ hτ => h2 τ hτ.1
        have e1 := B.w_mem ht' G
        have e2 := B.z_le ht' G
        have e3 := (h2 (-t) ht').1
        simp only [neg_neg] at e1 e2 e3
        exact ⟨e1, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · have e := F.w_zero
      simp only at e ⊢
      rw [e]
      linarith [hs.2]
    · simpa [Function.comp_def] using l3.comp tendsto_neg_atBot_atTop
    · simpa [Function.comp_def] using (l4.comp tendsto_neg_atBot_atTop).neg
  by_contra! hcon
  have key : ∀ ν ∈ Icc (0 : ℝ) 1,
      (∃ s ∈ Icc (-2 : ℝ) (-(6 / 5)), Passes (fun t => W t (ν, s)) (fun t => Z t (ν, s)) ∧
        Turns (fun t => W (-t) (ν, s)) (fun t => -Z (-t) (ν, s))) ∨
      ∃ s ∈ Icc (-2 : ℝ) (-(6 / 5)), Turns (fun t => W t (ν, s)) (fun t => Z t (ν, s)) ∧
        Passes (fun t => W (-t) (ν, s)) (fun t => -Z (-t) (ν, s)) := by
    intro ν hν
    obtain ⟨σ, hσ, hS, hP, hT⟩ := CF ν hν
    obtain ⟨σ', hσ', hS', hP', hT'⟩ := CB ν hν
    rcases lt_trichotomy σ σ' with h | h | h
    · right
      have hm : (σ + σ') / 2 ∈ Icc (-2 : ℝ) (-(6 / 5)) :=
        ⟨by linarith [hσ.1, hσ'.1], by linarith [hσ.2, hσ'.2]⟩
      exact ⟨_, hm, hT _ hm (by linarith), hP' _ hm (by linarith)⟩
    · subst h
      exact absurd hS' (hcon ν hν σ hσ hS)
    · left
      have hm : (σ + σ') / 2 ∈ Icc (-2 : ℝ) (-(6 / 5)) :=
        ⟨by linarith [hσ.1, hσ'.1], by linarith [hσ.2, hσ'.2]⟩
      exact ⟨_, hm, hP _ hm (by linarith), hT' _ hm (by linarith)⟩
  have hopen : ∀ {S : Set (ℝ × ℝ)}, IsOpen S →
      IsOpen {ν : ℝ | ∃ s ∈ Icc (-2 : ℝ) (-(6 / 5)), (ν, s) ∈ S} := by
    intro S hS
    have e : {ν : ℝ | ∃ s ∈ Icc (-2 : ℝ) (-(6 / 5)), (ν, s) ∈ S} =
        ⋃ s ∈ Icc (-2 : ℝ) (-(6 / 5)), {ν | (ν, s) ∈ S} := by ext; simp
    rw [e]
    exact isOpen_biUnion fun s _ => hS.preimage (by fun_prop)
  have hA := hopen ((isOpen_passes hWc hZc).inter (isOpen_turns
    (w := fun t q => W (-t) q) (z := fun t q => -Z (-t) q) hWc' hZc'))
  have hB := hopen ((isOpen_turns hWc hZc).inter (isOpen_passes
    (w := fun t q => W (-t) q) (z := fun t q => -Z (-t) q) hWc' hZc'))
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨ν, hν, ⟨s₁, hs₁, a1, a2⟩, s₂, hs₂, b1, b2⟩ :=
    isPreconnected_Icc (a := (0 : ℝ)) (b := 1) _ _ hA hB (fun ν hν => key ν hν)
    ⟨1, h1mem, by
      obtain ⟨σ, hσ, hS, hP, hT⟩ := CF 1 h1mem
      obtain ⟨σ', hσ', hS', hP', hT'⟩ := CB 1 h1mem
      have e1 := (QF 1 h1mem σ hσ).pot_neg_of_stays
        (fun x y h1 h2 h3 h4 => (H.pos x y h1 h2 h3 h4).1) hS
      have e2 := (QB 1 h1mem σ' hσ').pot_pos_of_stays
        (fun x y h1 h2 h3 h4 => (H.pos x y h1 h2 h3 h4).2) hS'
      have hlt : σ' < σ := by
        by_contra hle
        rcases (not_lt.1 hle).eq_or_lt with h | h
        · rw [h] at e1; linarith
        · linarith [(H.near 1 h1mem).pot_lt hσ.1 h hσ'.2]
      have hm : (σ + σ') / 2 ∈ Icc (-2 : ℝ) (-(6 / 5)) :=
        ⟨by linarith [hσ.1, hσ'.1], by linarith [hσ.2, hσ'.2]⟩
      exact ⟨_, hm, hP _ hm (by linarith), hT' _ hm (by linarith)⟩⟩
    ⟨0, h0mem, by
      obtain ⟨σ, hσ, hS, hP, hT⟩ := CF 0 h0mem
      obtain ⟨σ', hσ', hS', hP', hT'⟩ := CB 0 h0mem
      have e1 := (QF 0 h0mem σ hσ).pot_pos_of_stays
        (fun x y h1 h2 h3 h4 => (H.neg x y h1 h2 h3 h4).1) hS
      have e2 := (QB 0 h0mem σ' hσ').pot_neg_of_stays
        (fun x y h1 h2 h3 h4 => (H.neg x y h1 h2 h3 h4).2) hS'
      have hlt : σ < σ' := by
        by_contra hle
        rcases (not_lt.1 hle).eq_or_lt with h | h
        · rw [h] at e2; linarith
        · linarith [(H.near 0 h0mem).pot_lt hσ'.1 h hσ.2]
      have hm : (σ + σ') / 2 ∈ Icc (-2 : ℝ) (-(6 / 5)) :=
        ⟨by linarith [hσ.1, hσ'.1], by linarith [hσ.2, hσ'.2]⟩
      exact ⟨_, hm, hT _ hm (by linarith), hP' _ hm (by linarith)⟩⟩
  obtain ⟨σ, hσ, hS, hP, hT⟩ := CF ν hν
  obtain ⟨σ', hσ', hS', hP', hT'⟩ := CB ν hν
  have c1 : s₁ ≤ σ := not_lt.1 fun h =>
    (QF ν hν s₁ hs₁).not_turns_and_passes (hT s₁ hs₁ h) a1
  have c2 : σ ≤ s₂ := not_lt.1 fun h =>
    (QF ν hν s₂ hs₂).not_turns_and_passes b1 (hP s₂ hs₂ h)
  have c3 : σ' ≤ s₁ := not_lt.1 fun h =>
    (QB ν hν s₁ hs₁).not_turns_and_passes a2 (hP' s₁ hs₁ h)
  have c4 : s₂ ≤ σ' := not_lt.1 fun h =>
    (QB ν hν s₂ hs₂).not_turns_and_passes (hT' s₂ hs₂ h) b2
  have c5 : s₁ = σ := by linarith
  subst c5
  exact a1.not_stays hS

end Connect

/-- The local normal form of the second component at a steady state, with determinant `-D` and
trace `T`. -/
private noncomputable def nf (D T α β χ c A w z : ℝ) : ℝ :=
  D * w + T * z + α * w ^ 2 + β * w * z + χ * z ^ 2
    - 3 * c * (3 * w + z / 3) ^ 3 / (A - (3 * w + z / 3))

/-- The ranges of the coefficients of the normal form close to the bifurcation. -/
private structure Rng (α β χ c A : ℝ) : Prop where
  α₁ : 600 ≤ α
  α₂ : α ≤ 750
  β₁ : 100 ≤ β
  β₂ : β ≤ 150
  χ₁ : 3 ≤ χ
  χ₂ : χ ≤ 8
  c₁ : 20 ≤ c
  c₂ : c ≤ 26
  A₁ : 1 / 4 ≤ A
  A₂ : A ≤ 3 / 10

/-- Extension across `z = 0` of `(R(w, 0) - R(w, z)) / z` (`R` cubic remainder in `nf_split`). -/
private noncomputable def Nn (c A w z : ℝ) : ℝ :=
  c * (A * ((3 * w + z / 3) ^ 2 + (3 * w + z / 3) * (3 * w) + (3 * w) ^ 2)
    - (3 * w + z / 3) * (3 * w) * (3 * w + z / 3 + 3 * w)) /
      ((A - (3 * w + z / 3)) * (A - 3 * w))

/-- The factor `qq` in the orbital energy derivative `exp (-2 * χ * w) * z ^ 2 * qq`. -/
private noncomputable def qq (d T α β χ c A w z : ℝ) : ℝ :=
  (T - Nn c A w z) * (1 + β * z / (d - α * w / 2)) + α * β * w ^ 2 / (2 * (d - α * w / 2))
    + α * β * z ^ 2 / (6 * (d - α * w / 2) ^ 2) + β * χ * z ^ 2 / (3 * (d - α * w / 2))
    + β ^ 2 * w * z / (d - α * w / 2)
    - 81 * c * β * w ^ 3 / ((A - 3 * w) * (d - α * w / 2))

private theorem nf_split {D T α β χ c A w z : ℝ} (h1 : A - (3 * w + z / 3) ≠ 0)
    (h2 : A - 3 * w ≠ 0) : nf D T α β χ c A w z =
      D * w + α * w ^ 2 - 81 * c * w ^ 3 / (A - 3 * w)
        + z * (T + β * w + χ * z - Nn c A w z) := by
  unfold nf Nn
  have e1 : z = 3 * (A - 3 * w - (A - (3 * w + z / 3))) := by ring
  generalize A - (3 * w + z / 3) = P at *
  generalize hQ : A - 3 * w = Q at *
  obtain rfl : A = Q + 3 * w := by linarith
  subst e1
  field_simp
  ring

/-- The kinetic part of the energy. -/
private noncomputable def kin (d α β χ w z : ℝ) : ℝ :=
  Real.exp (-2 * χ * w) * (z ^ 2 / 2 + β * z ^ 3 / (3 * (d - α * w / 2)))

/-- Integrand of `I` in `V = kin - I` (so `-pin` is the integrand of the additive potential). -/
private noncomputable def pin (d α χ c A w : ℝ) : ℝ :=
  Real.exp (-2 * χ * w) * (-d * w + α * w ^ 2 - 81 * c * w ^ 3 / (A - 3 * w))

private theorem energy_alg {d T α β χ c A x y N E : ℝ} (h2 : A - 3 * x ≠ 0)
    (h3 : d - α * x / 2 ≠ 0) :
    E * (-2 * χ * y) * (y ^ 2 / 2 + β * y ^ 3 / (3 * (d - α * x / 2))) +
      E * (2 * y * (-d * x + α * x ^ 2 - 81 * c * x ^ 3 / (A - 3 * x)
          + y * (T + β * x + χ * y - N)) / 2 +
        (β * (3 * y ^ 2 * (-d * x + α * x ^ 2 - 81 * c * x ^ 3 / (A - 3 * x)
          + y * (T + β * x + χ * y - N))) * (3 * (d - α * x / 2)) -
          β * y ^ 3 * (3 * -(α * y / 2))) / (3 * (d - α * x / 2)) ^ 2) -
      E * (-d * x + α * x ^ 2 - 81 * c * x ^ 3 / (A - 3 * x)) * y =
    E * y ^ 2 * ((T - N) * (1 + β * y / (d - α * x / 2)) + α * β * x ^ 2 / (2 * (d - α * x / 2))
      + α * β * y ^ 2 / (6 * (d - α * x / 2) ^ 2) + β * χ * y ^ 2 / (3 * (d - α * x / 2))
      + β ^ 2 * x * y / (d - α * x / 2)
      - 81 * c * β * x ^ 3 / ((A - 3 * x) * (d - α * x / 2))) := by
  generalize hQ : A - 3 * x = Q at *
  generalize hs : d - α * x / 2 = s at *
  obtain rfl : d = s + α * x / 2 := by linarith
  field_simp
  ring

private theorem energy_deriv {d T α β χ c A : ℝ} {I w z : ℝ → ℝ} {t : ℝ}
    (h1 : A - (3 * w t + z t / 3) ≠ 0) (h2 : A - 3 * w t ≠ 0) (h3 : d - α * w t / 2 ≠ 0)
    (hI : HasDerivAt I (pin d α χ c A (w t)) (w t)) (hw : HasDerivAt w (z t) t)
    (hz : HasDerivAt z (nf (-d) T α β χ c A (w t) (z t)) t) :
    HasDerivAt (fun t => kin d α β χ (w t) (z t) - I (w t))
      (Real.exp (-2 * χ * w t) * z t ^ 2 * qq d T α β χ c A (w t) (z t)) t := by
  have a1 := (hw.const_mul (-2 * χ)).exp
  have a2 := ((hw.const_mul α).div_const 2).const_sub d
  have a3 := ((hz.pow 2).div_const 2).add
    (((hz.pow 3).const_mul β).div (a2.const_mul 3) (mul_ne_zero three_ne_zero h3))
  have a4 := (a1.mul a3).sub (hI.comp t hw)
  refine (a4.congr_deriv ?_)
  rw [nf_split h1 h2]
  simp only [pin, qq, Pi.pow_apply, Pi.add_apply, Pi.div_apply, Nat.cast_ofNat,
    show (2 - 1 : ℕ) = 1 from rfl, show (3 - 1 : ℕ) = 2 from rfl]
  linear_combination energy_alg (d := d) (T := T) (α := α) (β := β) (χ := χ) (c := c) (A := A)
    (N := Nn c A (w t) (z t)) (E := Real.exp (-2 * χ * w t)) (y := z t) h2 h3

private theorem Nn_abs {α β χ c A w z : ℝ} (R : Rng α β χ c A) (hw : |w| ≤ 1 / 10000)
    (hz : |z| ≤ 1 / 10000) : |Nn c A w z| ≤ 9200 * (w ^ 2 + z ^ 2) := by
  obtain ⟨-, -, -, -, -, -, hc1, hc2, hA1, hA2⟩ := R
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have p1 : 1 / 5 ≤ A - (3 * w + z / 3) := by linarith
  have p2 : 1 / 5 ≤ A - 3 * w := by linarith
  have p3 : 1 / 25 ≤ (A - (3 * w + z / 3)) * (A - 3 * w) := by nlinarith
  unfold Nn
  set m := 3 * w + z / 3 with hm
  set n := 3 * w with hn
  have hm' : |m| ≤ 1 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  have hn' : |n| ≤ 1 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  have q1 : |A * (m ^ 2 + m * n + n ^ 2) - m * n * (m + n)| ≤ (m ^ 2 + n ^ 2) / 2 := by
    have e1 : |m * n| ≤ (m ^ 2 + n ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (m + n), sq_nonneg (m - n)]
    have e2 : |A * (m ^ 2 + m * n + n ^ 2)| ≤ 3 / 10 * (3 / 2 * (m ^ 2 + n ^ 2)) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < A)]
      refine mul_le_mul hA2 ?_ (abs_nonneg _) (by norm_num)
      rw [abs_le] at e1 ⊢
      constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]
    have e3 : |m * n * (m + n)| ≤ (m ^ 2 + n ^ 2) / 2 * (1 / 50) := by
      rw [abs_mul]
      refine mul_le_mul e1 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    nlinarith [sq_nonneg m, sq_nonneg n]
  rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < c),
    abs_of_pos (by linarith : 0 < (A - m) * (A - n)), div_le_iff₀ (by linarith)]
  have q2 : m ^ 2 + n ^ 2 ≤ 28 * w ^ 2 + z ^ 2 := by
    rw [hm, hn]; nlinarith [sq_nonneg (3 * w - z / 3), sq_nonneg (w - z), sq_nonneg z]
  have q3 : c * |A * (m ^ 2 + m * n + n ^ 2) - m * n * (m + n)| ≤
      26 * ((28 * w ^ 2 + z ^ 2) / 2) :=
    mul_le_mul hc2 (q1.trans (by linarith)) (abs_nonneg _) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ 9200 * (w ^ 2 + z ^ 2)),
    sq_nonneg w, sq_nonneg z]

private theorem qq_ge {d T α β χ c A w z : ℝ} (R : Rng α β χ c A) (hw : |w| ≤ 1 / 10000)
    (hz : |z| ≤ 1 / 10000) (h0 : 0 < d - α * w / 2) (h1 : d - α * w / 2 ≤ 1 / 10) :
    T * (d - α * w / 2) * (d - α * w / 2 + β * z) + 5000 * ((d - α * w / 2) * w ^ 2 + z ^ 2) ≤
      (d - α * w / 2) ^ 2 * qq d T α β χ c A w z := by
  have hN := Nn_abs R hw hz
  obtain ⟨hα1, -, hβ1, hβ2, hχ1, -, hc1, hc2, hA1, -⟩ := R
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have p2 : 1 / 5 ≤ A - 3 * w := by linarith
  have hk : |81 * c * β * w ^ 3 / (A - 3 * w)| ≤ 200 * w ^ 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < A - 3 * w), div_le_iff₀ (by linarith)]
    have e1 : 81 * c * β ≤ 81 * 26 * 150 := by nlinarith
    have e2 : |81 * c * β * w ^ 3| = 81 * c * β * (w ^ 2 * |w|) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 81 * c * β), pow_succ, abs_mul,
        abs_of_nonneg (sq_nonneg w)]
    have e3 : w ^ 2 * |w| ≤ w ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hw (sq_nonneg w)
    rw [e2]
    calc 81 * c * β * (w ^ 2 * |w|) ≤ 81 * 26 * 150 * (w ^ 2 * (1 / 10000)) :=
          mul_le_mul e1 e3 (by positivity) (by norm_num)
      _ ≤ 200 * w ^ 2 * (A - 3 * w) := by nlinarith [sq_nonneg w]
  have e : (d - α * w / 2) ^ 2 * qq d T α β χ c A w z =
      T * (d - α * w / 2) * (d - α * w / 2 + β * z)
      - Nn c A w z * ((d - α * w / 2) * (d - α * w / 2 + β * z))
      + α * β / 2 * ((d - α * w / 2) * w ^ 2) + α * β / 6 * z ^ 2
      + β * χ / 3 * ((d - α * w / 2) * z ^ 2) + β ^ 2 * ((d - α * w / 2) * (w * z))
      - (d - α * w / 2) * (81 * c * β * w ^ 3 / (A - 3 * w)) := by
    unfold qq
    have hQ : A - 3 * w ≠ 0 := by linarith
    have hs := h0.ne'
    generalize A - 3 * w = Q at *
    generalize d - α * w / 2 = s at *
    field_simp
  rw [e]
  generalize d - α * w / 2 = s at *
  generalize 81 * c * β * w ^ 3 / (A - 3 * w) = k at *
  generalize Nn c A w z = N at *
  have hsw : 0 ≤ s * w ^ 2 := by positivity
  have hsz : 0 ≤ s * z ^ 2 := by positivity
  have hsz' : s * z ^ 2 ≤ 1 / 10 * z ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
  have b1 : N * (s * (s + β * z)) ≤ 1100 * (s * w ^ 2 + s * z ^ 2) := by
    have h2 : |s + β * z| ≤ 7 / 60 := by
      have : |β * z| ≤ 150 * (1 / 10000) := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < β)]
        exact mul_le_mul hβ2 hz (abs_nonneg _) (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos h0]; linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos h0]
    calc |N| * (s * |s + β * z|) ≤ 9200 * (w ^ 2 + z ^ 2) * (s * (7 / 60)) :=
          mul_le_mul hN (mul_le_mul_of_nonneg_left h2 h0.le) (by positivity) (by positivity)
      _ ≤ 1100 * (s * w ^ 2 + s * z ^ 2) := by linarith
  have hαβ : 60000 ≤ α * β := by nlinarith
  have b2 : 60000 / 2 * (s * w ^ 2) ≤ α * β / 2 * (s * w ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hsw
  have b3 : 60000 / 6 * z ^ 2 ≤ α * β / 6 * z ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg z)
  have b4 : 0 ≤ β * χ / 3 * (s * z ^ 2) := by positivity
  have b5 : -(22500 * (s * w ^ 2 + s * z ^ 2) / 2) ≤ β ^ 2 * (s * (w * z)) := by
    have h3 : |s * (w * z)| ≤ (s * w ^ 2 + s * z ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0.le (sq_nonneg (w + z)),
        mul_nonneg h0.le (sq_nonneg (w - z))]
    have h4 : |β ^ 2 * (s * (w * z))| ≤ 22500 * ((s * w ^ 2 + s * z ^ 2) / 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
      exact mul_le_mul (by nlinarith) h3 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 h4).1]
  have b6 : s * k ≤ 200 * (s * w ^ 2) := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hk).2 h0.le
    linarith
  linarith

private theorem s_bounds {d α β χ c A w : ℝ} (R : Rng α β χ c A) (hw : |w| ≤ 1 / 10000)
    (hd : 0 < d) (hd' : d ≤ 1 / 100)
    (h : w ≤ 0 ∨ 0 ≤ d - α * w + 81 * c * w ^ 2 / (A - 3 * w)) :
    0 < d - α * w / 2 ∧ d - α * w / 2 ≤ 1 / 10 := by
  obtain ⟨hα1, hα2, -, -, -, -, hc1, hc2, hA1, -⟩ := R
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  refine ⟨?_, by nlinarith⟩
  rcases h with h | h
  · nlinarith
  rcases le_or_gt w 0 with h0 | h0
  · nlinarith
  have p2 : 1 / 5 ≤ A - 3 * w := by linarith
  have : 81 * c * w ^ 2 / (A - 3 * w) ≤ 2 * w := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : c * w ^ 2 ≤ 26 * (w * (1 / 10000)) := by
      rw [pow_two]; exact mul_le_mul hc2 (mul_le_mul_of_nonneg_left w2 h0.le)
        (by positivity) (by norm_num)
    nlinarith
  nlinarith

private theorem exists_prim {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hφ : ContinuousOn φ (Icc (-r) r)) :
    ∃ I : ℝ → ℝ, I 0 = 0 ∧ ∀ x ∈ Ioo (-r) r, HasDerivAt I (φ x) x := by
  have hle : -r ≤ r := by linarith
  have hc : Continuous (IccExtend hle ((Icc (-r) r).domRestrict φ)) :=
    (continuousOn_iff_continuous_domRestrict.1 hφ).Icc_extend'
  refine ⟨fun x => ∫ y in (0 : ℝ)..x, IccExtend hle ((Icc (-r) r).domRestrict φ) y, by simp,
    fun x hx => ?_⟩
  have h1 := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  rwa [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hx)] at h1

private theorem exists_potential {α β χ c A : ℝ} (R : Rng α β χ c A) (d : ℝ) :
    ∃ I : ℝ → ℝ, I 0 = 0 ∧ ∀ x, |x| ≤ 1 / 10000 → HasDerivAt I (pin d α χ c A x) x := by
  have hc : ContinuousOn (pin d α χ c A) (Icc (-(1 / 100)) (1 / 100)) := by
    have h1 : Continuous fun x : ℝ => Real.exp (-2 * χ * x) := by fun_prop
    have h2 : Continuous fun x : ℝ => -d * x + α * x ^ 2 := by fun_prop
    have h3 : Continuous fun x : ℝ => 81 * c * x ^ 3 := by fun_prop
    have h4 : Continuous fun x : ℝ => A - 3 * x := by fun_prop
    refine h1.continuousOn.mul (h2.continuousOn.sub (h3.continuousOn.div h4.continuousOn
      fun x hx => ?_))
    have := R.A₁
    have := hx.2
    linarith
  obtain ⟨I, h0, h1⟩ := exists_prim (by norm_num) hc
  refine ⟨I, h0, fun x hx => h1 x ?_⟩
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  constructor <;> linarith

/-- Close to the steady state there is no periodic orbit if the trace is nonnegative. -/
private theorem no_cycle {d T α β χ c A P : ℝ} {w z : ℝ → ℝ} (R : Rng α β χ c A)
    (hd : 0 < d) (hd' : d ≤ 1 / 100) (hT : 0 ≤ T) (hT' : T ≤ 1 / 10)
    (hw : ∀ t, HasDerivAt w (z t) t)
    (hz : ∀ t, HasDerivAt z (nf (-d) T α β χ c A (w t) (z t)) t)
    (hb : ∀ t, |w t| ≤ 1 / 10000 ∧ |z t| ≤ 1 / 10000)
    (hr : ∀ t, w t ≤ 0 ∨ 0 ≤ d - α * w t + 81 * c * w t ^ 2 / (A - 3 * w t))
    (hP : 0 < P) (hwP : Periodic w P) (hzP : Periodic z P) (t : ℝ) : z t = 0 := by
  obtain ⟨I, -, hI⟩ := exists_potential R d
  have hd1 : ∀ t, HasDerivAt (fun t => kin d α β χ (w t) (z t) - I (w t))
      (Real.exp (-2 * χ * w t) * z t ^ 2 * qq d T α β χ c A (w t) (z t)) t := fun t => by
    obtain ⟨b1, b2⟩ := hb t
    obtain ⟨w1, w2⟩ := abs_le.1 b1
    obtain ⟨z1, z2⟩ := abs_le.1 b2
    have := R.A₁
    exact energy_deriv (by linarith) (by linarith) (s_bounds R b1 hd hd' (hr t)).1.ne'
      (hI _ b1) (hw t) (hz t)
  have hpos : ∀ t, z t ≠ 0 → 0 < qq d T α β χ c A (w t) (z t) := fun t h0 => by
    obtain ⟨b1, b2⟩ := hb t
    obtain ⟨s1, s2⟩ := s_bounds R b1 hd hd' (hr t)
    have h1 := qq_ge (T := T) R b1 b2 s1 s2
    have hz2 : 0 < z t ^ 2 := by positivity
    have hβ1 := R.β₁
    have hβ2 := R.β₂
    generalize d - α * w t / 2 = s at *
    have h2 : -(5625 / 10 * z t ^ 2) ≤ T * s * (s + β * z t) := by
      have e1 : 0 ≤ T * (s + β * z t / 2) ^ 2 := by positivity
      have e2 : T * (β ^ 2 * z t ^ 2) ≤ 1 / 10 * (22500 * z t ^ 2) :=
        mul_le_mul hT' (mul_le_mul_of_nonneg_right (by nlinarith) hz2.le) (by positivity)
          (by norm_num)
      nlinarith
    have h3 : 0 < s ^ 2 * qq d T α β χ c A (w t) (z t) := by
      have : 0 ≤ s * w t ^ 2 := by positivity
      linarith
    exact (pos_iff_pos_of_mul_pos h3).1 (by positivity)
  have hm : Monotone fun t => kin d α β χ (w t) (z t) - I (w t) := by
    refine monotone_of_deriv_nonneg (fun t => (hd1 t).differentiableAt) fun t => ?_
    rw [(hd1 t).deriv]
    rcases eq_or_ne (z t) 0 with h | h
    · simp [h]
    · have := hpos t h
      positivity
  by_contra hne
  have := hpos t hne
  obtain ⟨δ, hδ, h1⟩ := pos_after (hd1 t) (by positivity)
  have hm0 : 0 < min δ P := lt_min hδ hP
  have h2 := h1 (t + min δ P / 2) (by linarith) (by linarith [min_le_left δ P])
  have h3 := hm (by linarith [min_le_right δ P] : t + min δ P / 2 ≤ t + P)
  simp only [hwP t, hzP t] at h3
  exact absurd (h2.trans_le h3) (lt_irrefl _)

/-- A sublevel set `{U ≤ c}` with `U' ≤ 0` across the exterior band `c ≤ U ≤ c'` traps an orbit. -/
private theorem trap {w z U U' : ℝ → ℝ} {R c c' : ℝ} (hw : Continuous w) (hz : Continuous z)
    (hcc : c < c')
    (hU : ∀ t, |w t| ≤ R → |z t| ≤ R → HasDerivAt U (U' t) t ∧ (c ≤ U t → U t ≤ c' → U' t ≤ 0) ∧
      (U t ≤ c → |w t| < R ∧ |z t| < R))
    (h0 : |w 0| ≤ R ∧ |z 0| ≤ R ∧ U 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    |w t| ≤ R ∧ |z t| ≤ R ∧ U t ≤ c := by
  have hcl : IsClosed {t | |w t| ≤ R ∧ |z t| ≤ R ∧ U t ≤ c} := by
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 ht
    have a1 : |w t| ≤ R :=
      le_of_tendsto ((hw.abs.tendsto t).comp hxt) (.of_forall fun n => (hx n).1)
    have a2 : |z t| ≤ R :=
      le_of_tendsto ((hz.abs.tendsto t).comp hxt) (.of_forall fun n => (hx n).2.1)
    exact ⟨a1, a2, le_of_tendsto ((hU t a1 a2).1.continuousAt.tendsto.comp hxt)
      (.of_forall fun n => (hx n).2.2)⟩
  by_contra hn
  obtain ⟨T, hT0, -, hin, hfail⟩ := first_exit hcl h0 ht hn
  obtain ⟨a1, a2, a3⟩ := hin T ⟨hT0, le_rfl⟩
  obtain ⟨b1, b2⟩ := (hU T a1 a2).2.2 a3
  obtain ⟨ε₁, hε₁, h1⟩ := lt_near hw.abs b1
  obtain ⟨ε₂, hε₂, h2⟩ := lt_near hz.abs b2
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.eventually_nhds_iff.1
    ((hU T a1 a2).1.continuousAt.eventually (gt_mem_nhds (a3.trans_lt hcc)))
  obtain ⟨s, hs1, hs2, hs3⟩ := hfail (min (min ε₁ ε₂) ε₃) (lt_min (lt_min hε₁ hε₂) hε₃)
  have hnear : ∀ τ ∈ Icc T s, |τ - T| < min (min ε₁ ε₂) ε₃ := fun τ hτ => by
    rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
  have hbox : ∀ τ ∈ Icc T s, |w τ| ≤ R ∧ |z τ| ≤ R := fun τ hτ => by
    have e := (hnear τ hτ).trans_le (min_le_left _ _)
    exact ⟨(h1 τ (e.trans_le (min_le_left _ _))).le, (h2 τ (e.trans_le (min_le_right _ _))).le⟩
  have hUc : ContinuousOn U (Icc T s) := fun τ hτ =>
    (hU τ (hbox τ hτ).1 (hbox τ hτ).2).1.continuousAt.continuousWithinAt
  have hK : IsCompact (Icc T s ∩ U ⁻¹' Iic c) :=
    isCompact_Icc.of_isClosed_subset (hUc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨t₀, ⟨ht₀, ht₀c⟩, hmax⟩ := hK.exists_isGreatest ⟨T, ⟨le_rfl, hs1.le⟩, a3⟩
  have hanti : AntitoneOn U (Icc t₀ s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hUc.mono (Icc_subset_Icc_left ht₀.1))
      (fun τ hτ => ?_) fun τ hτ => ?_
    all_goals
      rw [interior_Icc] at hτ
      have hτ' : τ ∈ Icc T s := ⟨ht₀.1.trans hτ.1.le, hτ.2.le⟩
      have hd := hU τ (hbox τ hτ').1 (hbox τ hτ').2
    · exact hd.1.differentiableAt.differentiableWithinAt
    · rw [hd.1.deriv]
      refine hd.2.1 (not_lt.1 fun hlt => ?_) (h3 (y := τ)
        ((Real.dist_eq _ _).trans_lt ((hnear τ hτ').trans_le (min_le_right _ _)))).le
      exact absurd (hmax ⟨hτ', hlt.le⟩) (not_le.2 hτ.1)
  have hle := hanti ⟨le_rfl, ht₀.2⟩ ⟨ht₀.2, le_rfl⟩ ht₀.2
  exact hs3 ⟨(hbox s ⟨hs1.le, le_rfl⟩).1, (hbox s ⟨hs1.le, le_rfl⟩).2, hle.trans ht₀c⟩

private theorem nonneg_of_deriv_sign {f f' : ℝ → ℝ} {R : ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, |x| ≤ R → HasDerivAt f (f' x) x) (hs : ∀ x, |x| ≤ R → 0 ≤ x * f' x) {x : ℝ}
    (hx : |x| ≤ R) : 0 ≤ f x := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  rcases le_total 0 x with h | h
  · have hin : ∀ y ∈ Icc 0 x, |y| ≤ R := fun y hy => abs_le.2 ⟨by linarith [hy.1], hy.2.trans x2⟩
    have := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy => (hd y (hin y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (hin y (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hd y (hin y (interior_subset hy))).deriv]
        rw [interior_Icc] at hy
        exact nonneg_of_mul_nonneg_right (hs y (hin y (Ioo_subset_Icc_self hy))) hy.1)
      (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    rwa [h0] at this
  · have hin : ∀ y ∈ Icc x 0, |y| ≤ R := fun y hy =>
      abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have := antitoneOn_of_deriv_nonpos (convex_Icc x 0)
      (fun y hy => (hd y (hin y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (hin y (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hd y (hin y (interior_subset hy))).deriv]
        rw [interior_Icc] at hy
        have := hs y (hin y (Ioo_subset_Icc_self hy))
        by_contra hc
        nlinarith [mul_neg_of_neg_of_pos hy.2 (not_le.1 hc)])
      (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    rwa [h0] at this

private theorem energy_bounds {d α β χ c A r w z : ℝ} {I : ℝ → ℝ} (R : Rng α β χ c A)
    (hd : 0 < d) (hd' : d ≤ 1 / 100) (hr : r ≤ d / 2000) (h0 : I 0 = 0)
    (hI : ∀ x, |x| ≤ 1 / 10000 → HasDerivAt I (pin d α χ c A x) x) (hw : |w| ≤ r) (hz : |z| ≤ r) :
    d / 2 ≤ d - α * w / 2 ∧ d - α * w / 2 ≤ 2 * d ∧
    d / 8 * (w ^ 2 + z ^ 2) ≤ kin d α β χ w z - I w ∧
      kin d α β χ w z - I w ≤ 2 * (w ^ 2 + z ^ 2) := by
  obtain ⟨hα1, hα2, hβ1, hβ2, hχ1, hχ2, hc1, hc2, hA1, -⟩ := R
  have hE : ∀ x, |x| ≤ r → 9 / 10 ≤ Real.exp (-2 * χ * x) ∧ Real.exp (-2 * χ * x) ≤ 11 / 10 := by
    intro x hx
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    have e1 : |2 * χ * x| ≤ 1 / 100 := by rw [abs_le]; constructor <;> nlinarith
    obtain ⟨e2, e3⟩ := abs_le.1 e1
    have e4 := Real.add_one_le_exp (-2 * χ * x)
    have e5 := Real.add_one_le_exp (2 * χ * x)
    have e6 : Real.exp (-2 * χ * x) * Real.exp (2 * χ * x) = 1 := by
      rw [← Real.exp_add]; simp
    refine ⟨by linarith, ?_⟩
    by_contra hc
    nlinarith [Real.exp_pos (2 * χ * x)]
  have hbr : ∀ x, |x| ≤ r → d / 2 ≤ d - α * x + 81 * c * x ^ 2 / (A - 3 * x) ∧
      d - α * x + 81 * c * x ^ 2 / (A - 3 * x) ≤ 3 / 2 * d := by
    intro x hx
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    have p : 1 / 5 ≤ A - 3 * x := by linarith
    have e1 : 0 ≤ 81 * c * x ^ 2 / (A - 3 * x) := div_nonneg (by positivity) (by linarith)
    have e2 : 81 * c * x ^ 2 / (A - 3 * x) ≤ d / 100 := by
      rw [div_le_iff₀ (by linarith)]
      have : x ^ 2 ≤ d / 2000 * (1 / 200000) := by nlinarith [abs_nonneg x, sq_abs x]
      have h3 : c * x ^ 2 ≤ 26 * (d / 2000 * (1 / 200000)) :=
        mul_le_mul hc2 this (sq_nonneg x) (by norm_num)
      nlinarith
    have e3 : |α * x| ≤ 750 * (d / 2000) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < α)]
      exact mul_le_mul hα2 (hx.trans hr) (abs_nonneg _) (by norm_num)
    obtain ⟨e4, e5⟩ := abs_le.1 e3
    constructor <;> linarith
  have hpin : ∀ x, x * pin d α χ c A x =
      -(Real.exp (-2 * χ * x) * (d - α * x + 81 * c * x ^ 2 / (A - 3 * x))) * x ^ 2 := by
    intro x; unfold pin; ring
  have hpb : ∀ x, |x| ≤ r → 9 / 20 * d ≤
      Real.exp (-2 * χ * x) * (d - α * x + 81 * c * x ^ 2 / (A - 3 * x)) ∧
      Real.exp (-2 * χ * x) * (d - α * x + 81 * c * x ^ 2 / (A - 3 * x)) ≤ 33 / 20 * d := by
    intro x hx
    obtain ⟨e1, e2⟩ := hE x hx
    obtain ⟨b1, b2⟩ := hbr x hx
    constructor <;> nlinarith
  have hr' : ∀ x, |x| ≤ r → |x| ≤ 1 / 10000 := fun x hx => by linarith
  have hsq : ∀ k x : ℝ, HasDerivAt (fun x => k * x ^ 2) (k * (2 * x)) x := fun k x => by
    simpa using (hasDerivAt_pow 2 x).const_mul k
  have I1 : 0 ≤ -I w - d / 5 * w ^ 2 :=
    nonneg_of_deriv_sign (f := fun x => -I x - d / 5 * x ^ 2) (R := r) (by simp [h0])
      (fun x hx => (hI x (hr' x hx)).neg.sub (hsq _ x)) (fun x hx => by
        have := hpin x
        have h2 := mul_le_mul_of_nonneg_right (hpb x hx).1 (sq_nonneg x)
        nlinarith [mul_nonneg hd.le (sq_nonneg x)]) hw
  have I2 : 0 ≤ 9 / 10 * d * w ^ 2 - -I w :=
    nonneg_of_deriv_sign (f := fun x => 9 / 10 * d * x ^ 2 - -I x) (R := r) (by simp [h0])
      (fun x hx => (hsq _ x).sub (hI x (hr' x hx)).neg) (fun x hx => by
        have := hpin x
        have h2 := mul_le_mul_of_nonneg_right (hpb x hx).2 (sq_nonneg x)
        nlinarith [mul_nonneg hd.le (sq_nonneg x)]) hw
  have s1 : |α * w / 2| ≤ d / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < α), abs_two]
    have := mul_le_mul hα2 (hw.trans hr) (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨s2, s3⟩ := abs_le.1 s1
  have hsd : d / 2 ≤ d - α * w / 2 := by linarith
  refine ⟨hsd, by linarith, ?_, ?_⟩
  all_goals
    have k1 : |β * z ^ 3 / (3 * (d - α * w / 2))| ≤ z ^ 2 / 20 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 3 * (d - α * w / 2)), div_le_iff₀ (by linarith),
        abs_mul, abs_of_pos (by linarith : 0 < β), pow_succ, abs_mul, abs_of_nonneg (sq_nonneg z)]
      have : β * |z| ≤ 150 * (d / 2000) :=
        mul_le_mul hβ2 (hz.trans hr) (abs_nonneg _) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg z), sq_nonneg z,
        mul_nonneg (sq_nonneg z) (sub_nonneg.2 hsd)]
    obtain ⟨k2, k3⟩ := abs_le.1 k1
    obtain ⟨e1, e2⟩ := hE w hw
    unfold kin
    generalize β * z ^ 3 / (3 * (d - α * w / 2)) = k at *
    generalize Real.exp (-2 * χ * w) = E at *
  · nlinarith [mul_nonneg (by linarith : 0 ≤ E - 9 / 10) (by linarith [sq_nonneg z] :
      0 ≤ z ^ 2 / 2 + k), sq_nonneg z, sq_nonneg w, mul_nonneg hd.le (sq_nonneg w),
      mul_nonneg (by linarith : 0 ≤ 1 / 100 - d) (sq_nonneg z)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 11 / 10 - E) (by linarith [sq_nonneg z] :
      0 ≤ z ^ 2 / 2 + k), sq_nonneg z, sq_nonneg w,
      mul_nonneg (by linarith : 0 ≤ 1 / 100 - d) (sq_nonneg w)]

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane poincare_bendixson)

/-- A `C¹` planar field on a ball agrees on a smaller ball with a global `C¹` Lipschitz field. -/
private theorem exists_cutoff {F : Plane → Plane} {r : ℝ} (hr : 0 < r)
    (hF : ∀ p ∈ Metric.ball (0 : Plane) (3 * r), ContDiffAt ℝ 1 F p) :
    ∃ G : Plane → Plane, ContDiff ℝ 1 G ∧ (∃ K : NNReal, LipschitzWith K G) ∧
      ∀ p ∈ Metric.closedBall (0 : Plane) r, G p = F p := by
  let b : ContDiffBump (0 : Plane) := ⟨r, 2 * r, hr, by linarith⟩
  have hG : ContDiff ℝ 1 fun p => b p • F p := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ Metric.ball (0 : Plane) (3 * r)
    · exact b.contDiff.contDiffAt.smul (hF p hp)
    · have hn : p ∈ (Metric.closedBall (0 : Plane) (2 * r))ᶜ := fun h => hp
        (Metric.closedBall_subset_ball (by linarith) h)
      have he : (fun p => b p • F p) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hn] with q hq
        have : b q = 0 := b.zero_of_le_dist (not_le.1 fun h => hq h).le
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hcs : HasCompactSupport fun p => b p • F p := b.hasCompactSupport.smul_right
  refine ⟨_, hG, hG.lipschitzWith_of_hasCompactSupport hcs one_ne_zero, fun p hp => ?_⟩
  have : b p = 1 := b.one_of_mem_closedBall hp
  simp [this]

private theorem nf_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ}
    {T α β χ c A w z : E → ℝ} {e : E} (hT : ContDiffAt ℝ 1 T e) (hα : ContDiffAt ℝ 1 α e)
    (hβ : ContDiffAt ℝ 1 β e) (hχ : ContDiffAt ℝ 1 χ e) (hc : ContDiffAt ℝ 1 c e)
    (hA : ContDiffAt ℝ 1 A e) (hw : ContDiffAt ℝ 1 w e) (hz : ContDiffAt ℝ 1 z e)
    (h : A e - (3 * w e + z e / 3) ≠ 0) :
    ContDiffAt ℝ 1 (fun e => nf D (T e) (α e) (β e) (χ e) (c e) (A e) (w e) (z e)) e := by
  have hm : ContDiffAt ℝ 1 (fun e => 3 * w e + z e / 3) e :=
    (contDiffAt_const.mul hw).add (hz.div_const 3)
  exact (((((contDiffAt_const.mul hw).add (hT.mul hz)).add (hα.mul (hw.pow 2))).add
    ((hβ.mul hw).mul hz)).add (hχ.mul (hz.pow 2))).sub
    (((contDiffAt_const.mul hc).mul (hm.pow 3)).div (hA.sub hm) h)

private theorem nf_contDiffAt {D T α β χ c A : ℝ} {p : Plane}
    (h : A - (3 * p 0 + p 1 / 3) ≠ 0) :
    ContDiffAt ℝ 1 (fun p : Plane => !₂[p 1, nf D T α β χ c A (p 0) (p 1)]) p := by
  rw [contDiffAt_piLp]
  have h0 : ContDiffAt ℝ 1 (fun p : Plane => p 0) p := by fun_prop
  have h1 : ContDiffAt ℝ 1 (fun p : Plane => p 1) p := by fun_prop
  intro i
  fin_cases i
  · simpa using h1
  · exact nf_smooth contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_const contDiffAt_const h0 h1 h

/-- An energy `V` on the box `|w|, |z| ≤ r`, with derivative `D` along a planar field `G`, with
`0 ≤ D` for `c₁ ≤ V`, `D ≤ 0` for `V ≤ 2 * c₀`, and no equilibria where `c₀ ≤ V`. -/
private structure Annulus (G : Plane → Plane) (V D : ℝ → ℝ → ℝ) (r c₀ c₁ : ℝ) : Prop where
  lip : ∃ K : NNReal, LipschitzWith K G
  smooth : ContDiff ℝ 1 G
  cont : ∀ p : Plane, |p 0| ≤ r → |p 1| ≤ r → ContinuousAt (fun q : Plane => V (q 0) (q 1)) p
  deriv : ∀ Y : ℝ → Plane, (∀ t, HasDerivAt Y (G (Y t)) t) → ∀ t, |Y t 0| ≤ r → |Y t 1| ≤ r →
    HasDerivAt (fun t => V (Y t 0) (Y t 1)) (D (Y t 0) (Y t 1)) t
  level : ∀ w z, |w| ≤ r → |z| ≤ r → V w z ≤ c₁ → |w| < r ∧ |z| < r
  outer : ∀ w z, |w| ≤ r → |z| ≤ r → c₁ ≤ V w z → 0 ≤ D w z
  inner : ∀ w z, |w| ≤ r → |z| ≤ r → V w z ≤ 2 * c₀ → D w z ≤ 0
  equil : ∀ p : Plane, |p 0| ≤ r → |p 1| ≤ r → c₀ ≤ V (p 0) (p 1) → G p ≠ 0
  pos : 0 < c₀
  le : c₀ ≤ c₁

private theorem plane_coord {Y : ℝ → Plane} {v : Plane} {t : ℝ} (hY : HasDerivAt Y v t)
    (i : Fin 2) : HasDerivAt (fun t => Y t i) (v i) t :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hY

private theorem plane_coord_continuous {G : Plane → Plane} {Y : ℝ → Plane}
    (hY : ∀ t, HasDerivAt Y (G (Y t)) t) (i : Fin 2) : Continuous fun t => Y t i :=
  continuous_iff_continuousAt.2 fun t => (plane_coord (hY t) i).continuousAt

private theorem mem_ball_of_box {p : Plane} {r : ℝ} (hr : 0 ≤ r) (h0 : |p 0| ≤ r)
    (h1 : |p 1| ≤ r) : p ∈ Metric.closedBall (0 : Plane) (2 * r) := by
  refine mem_closedBall_zero_iff.2 ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]

section Trapping

variable {G : Plane → Plane} {V D : ℝ → ℝ → ℝ} {r c₀ c₁ : ℝ}

private theorem Annulus.forward (H : Annulus G V D r c₀ c₁) {Y : ℝ → Plane}
    (hY : ∀ t, HasDerivAt Y (G (Y t)) t) {e : ℝ} (he : e ≤ c₀) (h0 : |Y 0 0| ≤ r)
    (h1 : |Y 0 1| ≤ r) (h2 : V (Y 0 0) (Y 0 1) ≤ e) {t : ℝ} (ht : 0 ≤ t) :
    |Y t 0| ≤ r ∧ |Y t 1| ≤ r ∧ V (Y t 0) (Y t 1) ≤ e :=
  trap (c' := 2 * c₀) (plane_coord_continuous hY 0) (plane_coord_continuous hY 1)
    (by linarith [H.pos]) (fun t a0 a1 => ⟨H.deriv Y hY t a0 a1, fun _ hle => H.inner _ _ a0 a1 hle,
      fun hle => H.level _ _ a0 a1 (by linarith [H.le])⟩) ⟨h0, h1, h2⟩ ht

private theorem Annulus.backward (H : Annulus G V D r c₀ c₁) {Y : ℝ → Plane}
    (hY : ∀ t, HasDerivAt Y (G (Y t)) t) (h0 : |Y 0 0| ≤ r) (h1 : |Y 0 1| ≤ r)
    (h2 : V (Y 0 0) (Y 0 1) ≤ c₁) {t : ℝ} (ht : 0 ≤ t) :
    |Y (-t) 0| ≤ r ∧ |Y (-t) 1| ≤ r ∧ V (Y (-t) 0) (Y (-t) 1) ≤ c₁ := by
  refine trap (c' := c₁ + 1) (w := fun t => Y (-t) 0) (z := fun t => Y (-t) 1)
    (U := fun t => V (Y (-t) 0) (Y (-t) 1)) (U' := fun t => -D (Y (-t) 0) (Y (-t) 1))
    ((plane_coord_continuous hY 0).comp continuous_neg)
    ((plane_coord_continuous hY 1).comp continuous_neg) (by linarith)
    (fun t a0 a1 => ⟨?_, fun hle _ => neg_nonpos.2 (H.outer _ _ a0 a1 hle),
      fun hle => H.level _ _ a0 a1 hle⟩) (by simpa using ⟨h0, h1, h2⟩) ht
  simpa [Function.comp_def] using (H.deriv Y hY (-t) a0 a1).scomp t (hasDerivAt_neg t)

private theorem Annulus.above (H : Annulus G V D r c₀ c₁) {Y : ℝ → Plane}
    (hY : ∀ t, HasDerivAt Y (G (Y t)) t) (h0 : |Y 0 0| ≤ r) (h1 : |Y 0 1| ≤ r)
    (h2 : V (Y 0 0) (Y 0 1) = c₀) {t : ℝ} (ht : 0 ≤ t) : c₀ ≤ V (Y (-t) 0) (Y (-t) 1) := by
  by_contra! hlt
  obtain ⟨a0, a1, -⟩ := H.backward hY h0 h1 (h2.trans_le H.le) ht
  have h := H.forward (Y := fun u => Y (u + -t)) (fun u => (hY (u + -t)).comp_add_const u (-t))
    hlt.le (by simpa using a0) (by simpa using a1) (by simp) ht
  have h3 := h.2.2
  simp only [add_neg_cancel, h2] at h3
  linarith

private theorem Annulus.limit (H : Annulus G V D r c₀ c₁) {Y : ℝ → Plane}
    (hY : ∀ t, HasDerivAt Y (G (Y t)) t) (h0 : |Y 0 0| ≤ r) (h1 : |Y 0 1| ≤ r)
    (h2 : V (Y 0 0) (Y 0 1) = c₀) {p : Plane}
    (hp : p ∈ ⋂ s : ℝ, closure ((fun t => Y (-t)) '' Ici s)) :
    |p 0| ≤ r ∧ |p 1| ≤ r ∧ c₀ ≤ V (p 0) (p 1) := by
  obtain ⟨x, hx, hxp⟩ := mem_closure_iff_seq_limit.1 (mem_iInter.1 hp 0)
  have hx' : ∀ n, |x n 0| ≤ r ∧ |x n 1| ≤ r ∧ c₀ ≤ V (x n 0) (x n 1) := fun n => by
    obtain ⟨t, ht, he⟩ := hx n
    have h := H.backward hY h0 h1 (h2.trans_le H.le) ht
    rw [← he]
    exact ⟨h.1, h.2.1, H.above hY h0 h1 h2 ht⟩
  have hci : ∀ i, Continuous fun q : Plane => |q i| := fun i => by fun_prop
  have b0 : |p 0| ≤ r :=
    le_of_tendsto (((hci 0).tendsto p).comp hxp) (.of_forall fun n => (hx' n).1)
  have b1 : |p 1| ≤ r :=
    le_of_tendsto (((hci 1).tendsto p).comp hxp) (.of_forall fun n => (hx' n).2.1)
  exact ⟨b0, b1, ge_of_tendsto ((H.cont p b0 b1).tendsto.comp hxp)
    (.of_forall fun n => (hx' n).2.2)⟩

/-- The backward orbit of a point on the inner level accumulates on a periodic orbit, by the
Poincaré–Bendixson theorem, while the forward orbit drops below the inner level. -/
private theorem Annulus.exists_periodic (H : Annulus G V D r c₀ c₁) (hr : 0 ≤ r) {x : Plane}
    (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) (h2 : V (x 0) (x 1) = c₀) (h3 : D (x 0) (x 1) < 0) :
    ∃ X b : ℝ → Plane, (∀ t, HasDerivAt X (G (X t)) t) ∧ (∀ t, HasDerivAt b (G (b t)) t) ∧
      (∀ t, |X t 0| ≤ r ∧ |X t 1| ≤ r) ∧ (∀ t, |b t 0| ≤ r ∧ |b t 1| ≤ r) ∧
      (∃ P > 0, Periodic b P) ∧ G (b 0) ≠ 0 ∧ (∀ ε > 0, ∃ s ≥ 0, dist (X (-s)) (b 0) < ε) ∧
      ∃ t₁ ≥ 0, ∀ t, X t₁ ≠ b t := by
  obtain ⟨K, hK⟩ := H.lip
  obtain ⟨X, ⟨hX0, hX⟩, -⟩ := ode_global_exists_of_global_lipschitz (fun _ => G) 0 x K
    (hK.continuous.comp continuous_snd) (fun _ => hK)
  subst hX0
  have hback := fun t (ht : 0 ≤ t) => H.backward hX h0 h1 (h2.trans_le H.le) ht
  have hΩ := fun p => H.limit hX h0 h1 h2 (p := p)
  rcases poincare_bendixson (fun p => -G p) H.smooth.neg (fun t => X (-t))
    (fun t _ => (sol_neg hX t).hasDerivWithinAt) with
    h | ⟨p, hp0, hp⟩ | ⟨P, hP, b, hb, hper, hne, hΩb⟩
  · refine absurd ((Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2 * r)).subset ?_) h
    rintro _ ⟨t, ht, rfl⟩
    exact mem_ball_of_box hr (hback t ht).1 (hback t ht).2.1
  · obtain ⟨a0, a1, a2⟩ := hΩ p hp
    exact absurd (neg_eq_zero.1 hp0) (H.equil p a0 a1 a2)
  have hbb : ∀ t, |b t 0| ≤ r ∧ |b t 1| ≤ r ∧ c₀ ≤ V (b t 0) (b t 1) := fun t =>
    hΩ _ (hΩb ▸ mem_range_self t)
  refine ⟨X, fun t => b (-t), hX, fun t => by simpa using sol_neg (F := fun p => -G p) hb t,
    fun t => ?_, fun t => ⟨(hbb _).1, (hbb _).2.1⟩, ⟨P, hP, fun t => ?_⟩, by simpa using hne,
    fun ε hε => ?_, ?_⟩
  · rcases le_total 0 t with ht | ht
    · have h := H.forward hX le_rfl h0 h1 h2.le ht
      exact ⟨h.1, h.2.1⟩
    · have := hback (-t) (by linarith)
      rw [neg_neg] at this
      exact ⟨this.1, this.2.1⟩
  · change b (-(t + P)) = b (-t)
    rw [← hper (-(t + P))]
    congr 1
    ring
  · have hmem : b 0 ∈ ⋂ s : ℝ, closure ((fun t => X (-t)) '' Ici s) := hΩb ▸ mem_range_self 0
    obtain ⟨_, ⟨s, hs, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hmem 0) ε hε
    exact ⟨s, hs, by simpa [dist_comm] using hd⟩
  · obtain ⟨δ, hδ, h⟩ := pos_after (H.deriv X hX 0 h0 h1).neg (neg_pos.2 h3)
    have h4 := h (δ / 2) (by linarith) (by linarith)
    simp only [Pi.neg_apply, h2] at h4
    refine ⟨δ / 2, by linarith, fun t ht => ?_⟩
    rw [ht] at h4
    linarith [(hbb (-t)).2.2]

end Trapping

/-- The derivative of the energy along orbits of the normal form. -/
private noncomputable def dV (d T α β χ c A w z : ℝ) : ℝ :=
  Real.exp (-2 * χ * w) * z ^ 2 * qq d T α β χ c A w z

private theorem qq_outer {d T α β χ c A r w z v : ℝ} (R : Rng α β χ c A) (hd : 0 < d)
    (hd' : d ≤ 1 / 1000) (hrd : r ≤ d / 2000) (hT : T < 0) (hT' : -(r ^ 2) < T)
    (hw : |w| ≤ r) (hz : |z| ≤ r) (s1 : d / 2 ≤ d - α * w / 2) (s2 : d - α * w / 2 ≤ 2 * d)
    (v2 : v ≤ 2 * (w ^ 2 + z ^ 2)) (hle : d * r ^ 2 / 16 ≤ v) : 0 ≤ qq d T α β χ c A w z := by
  have h1 := qq_ge (d := d) (T := T) R (hw.trans (by linarith)) (hz.trans (by linarith))
    (by linarith) (by linarith)
  have hβ1 := R.β₁
  have hβ2 := R.β₂
  have h2 : |β * z| ≤ d := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < β)]
    have := mul_le_mul hβ2 (hz.trans hrd) (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  generalize d - α * w / 2 = s at *
  generalize β * z = y at *
  have h3 : s * (s + y) ≤ 6 * d ^ 2 := by nlinarith
  have h4 : -(6 * d ^ 2 * r ^ 2) ≤ T * s * (s + y) := by
    by_cases h5 : 0 ≤ s * (s + y)
    · nlinarith [mul_nonneg h5 (by linarith : 0 ≤ T + r ^ 2),
        mul_nonneg (sq_nonneg r) (sub_nonneg.2 h3)]
    · nlinarith [mul_pos_of_neg_of_neg hT (not_le.1 h5), mul_nonneg (sq_nonneg d) (sq_nonneg r)]
  have h6 : d * r ^ 2 / 32 ≤ w ^ 2 + z ^ 2 := by linarith
  have h7 : d / 2 * (w ^ 2 + z ^ 2) ≤ s * w ^ 2 + z ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right s1 (sq_nonneg w), sq_nonneg z,
      mul_nonneg (by linarith : 0 ≤ 1 - d / 2) (sq_nonneg z)]
  have h8 : d / 2 * (d * r ^ 2 / 32) ≤ d / 2 * (w ^ 2 + z ^ 2) :=
    mul_le_mul_of_nonneg_left h6 (by linarith)
  have h9 : 0 ≤ s ^ 2 * qq d T α β χ c A w z := by
    have : 5000 * (d / 2 * (d * r ^ 2 / 32)) = 5000 / 64 * (d ^ 2 * r ^ 2) := by ring
    nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg r)]
  exact nonneg_of_mul_nonneg_right h9 (by nlinarith)

private theorem Nn_continuousAt {c A : ℝ} {p : ℝ × ℝ} (h1 : A - (3 * p.1 + p.2 / 3) ≠ 0)
    (h2 : A - 3 * p.1 ≠ 0) : ContinuousAt (fun p : ℝ × ℝ => Nn c A p.1 p.2) p := by
  have n1 : Continuous fun p : ℝ × ℝ => c * (A * ((3 * p.1 + p.2 / 3) ^ 2
      + (3 * p.1 + p.2 / 3) * (3 * p.1) + (3 * p.1) ^ 2)
      - (3 * p.1 + p.2 / 3) * (3 * p.1) * (3 * p.1 + p.2 / 3 + 3 * p.1)) := by fun_prop
  have n2 : Continuous fun p : ℝ × ℝ => (A - (3 * p.1 + p.2 / 3)) * (A - 3 * p.1) := by fun_prop
  exact n1.continuousAt.div n2.continuousAt (mul_ne_zero h1 h2)

private theorem qq_continuousAt {d T α β χ c A : ℝ} {p : ℝ × ℝ}
    (h1 : A - (3 * p.1 + p.2 / 3) ≠ 0) (h2 : A - 3 * p.1 ≠ 0) (h3 : d - α * p.1 / 2 ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => qq d T α β χ c A p.1 p.2) p := by
  have cs : Continuous fun p : ℝ × ℝ => d - α * p.1 / 2 := by fun_prop
  have cA : Continuous fun p : ℝ × ℝ => A - 3 * p.1 := by fun_prop
  have b1 : Continuous fun p : ℝ × ℝ => β * p.2 := by fun_prop
  have b2 : Continuous fun p : ℝ × ℝ => α * β * p.1 ^ 2 := by fun_prop
  have b3 : Continuous fun p : ℝ × ℝ => α * β * p.2 ^ 2 := by fun_prop
  have b4 : Continuous fun p : ℝ × ℝ => β * χ * p.2 ^ 2 := by fun_prop
  have b5 : Continuous fun p : ℝ × ℝ => β ^ 2 * p.1 * p.2 := by fun_prop
  have b6 : Continuous fun p : ℝ × ℝ => 81 * c * β * p.1 ^ 3 := by fun_prop
  have e1 := (continuousAt_const (y := T)).sub (Nn_continuousAt (c := c) h1 h2)
  have e2 := (continuousAt_const (y := (1 : ℝ))).add (b1.continuousAt.div cs.continuousAt h3)
  have e3 := b2.continuousAt.div (continuous_const.mul cs).continuousAt
    (mul_ne_zero two_ne_zero h3)
  have e4 := b3.continuousAt.div (continuous_const.mul (cs.pow 2)).continuousAt
    (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) (pow_ne_zero 2 h3))
  have e5 := b4.continuousAt.div (continuous_const.mul cs).continuousAt
    (mul_ne_zero three_ne_zero h3)
  have e6 := b5.continuousAt.div cs.continuousAt h3
  have e7 := b6.continuousAt.div (cA.mul cs).continuousAt (mul_ne_zero h2 h3)
  exact (((((e1.mul e2).add e3).add e4).add e5).add e6).sub e7

private theorem qq_inner {d T α β χ c A : ℝ} (hA : 0 < A) (hd : 0 < d) (hT : T < 0) :
    ∃ ρ > 0, ∀ w z, |w| < ρ → |z| < ρ → qq d T α β χ c A w z < 0 := by
  have hcq : ContinuousAt (fun p : ℝ × ℝ => qq d T α β χ c A p.1 p.2) (0, 0) :=
    qq_continuousAt (by simpa using hA.ne') (by simpa using hA.ne') (by simpa using hd.ne')
  have h0 : qq d T α β χ c A 0 0 < 0 := by simp [qq, Nn, hT]
  have := hcq.eventually (gt_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at this
  obtain ⟨ρ, hρ, h⟩ := this
  refine ⟨ρ, hρ, fun w z hw hz => h (y := (w, z)) ?_⟩
  simpa [Prod.dist_eq] using ⟨hw, hz⟩

private theorem exists_small {r c ρ : ℝ} (hr : 0 < r) (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ z > 0, z ≤ r ∧ 2 * z ^ 2 ≤ c ∧ 4 * z ^ 2 < ρ := by
  have h1 : Tendsto (fun x : ℝ => 4 * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ => 4 * x ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨x, ⟨h2, h3⟩, h4⟩ := (((h1.eventually (gt_mem_nhds hc)).and (h1.eventually
    (gt_mem_nhds hρ))).and (Ioo_mem_nhdsGT hr)).exists
  exact ⟨x, h4.1, h4.2.le, by linarith [sq_nonneg x], h3⟩

/-- A steady state of the normal form in the box is the origin. -/
private theorem nf_zero {d T α β χ c A w : ℝ} (R : Rng α β χ c A) (hw : |w| ≤ 1 / 10000)
    (hs : d / 2 ≤ d - α * w / 2) (h : nf (-d) T α β χ c A w 0 = 0) : w = 0 := by
  have e3 : nf (-d) T α β χ c A w 0 = -(w * (d - α * w + 81 * c * w ^ 2 / (A - 3 * w))) := by
    unfold nf
    rw [show A - (3 * w + 0 / 3) = A - 3 * w by ring]
    ring
  rw [e3, neg_eq_zero, mul_eq_zero] at h
  rcases h with h | h
  · exact h
  · by_contra hne
    have h2 := (abs_le.1 hw).2
    have hc1 := R.c₁
    have hA := R.A₁
    have : 0 < 81 * c * w ^ 2 / (A - 3 * w) := div_pos (by positivity) (by linarith)
    linarith

private theorem kin_continuousAt {d α β χ : ℝ} {p : Plane} (h : d - α * p 0 / 2 ≠ 0) :
    ContinuousAt (fun q : Plane => kin d α β χ (q 0) (q 1)) p := by
  have a1 : ContinuousAt (fun q : Plane => Real.exp (-2 * χ * q 0)) p := by fun_prop
  have a2 : ContinuousAt (fun q : Plane => q 1 ^ 2 / 2) p := by fun_prop
  have a3 : ContinuousAt (fun q : Plane => β * q 1 ^ 3) p := by fun_prop
  have a4 : ContinuousAt (fun q : Plane => 3 * (d - α * q 0 / 2)) p := by fun_prop
  exact a1.mul (a2.add (a3.div a4 (mul_ne_zero three_ne_zero h)))

/-- A global field that agrees with the normal form on a box. -/
private theorem exists_global {D T α β χ c A r : ℝ} (hA : 1 / 4 ≤ A) (hr : 0 < r)
    (hr' : r ≤ 1 / 10000) : ∃ G : Plane → Plane, ContDiff ℝ 1 G ∧
      (∃ K : NNReal, LipschitzWith K G) ∧ ∀ p : Plane, |p 0| ≤ r → |p 1| ≤ r →
        G p = !₂[p 1, nf D T α β χ c A (p 0) (p 1)] := by
  obtain ⟨G, hGC, hK, hG⟩ := exists_cutoff (r := 2 * r)
    (F := fun p : Plane => !₂[p 1, nf D T α β χ c A (p 0) (p 1)]) (by linarith) fun p hp => by
      refine nf_contDiffAt ?_
      have h0 := (PiLp.norm_apply_le p 0).trans_lt (mem_ball_zero_iff.1 hp)
      have h1 := (PiLp.norm_apply_le p 1).trans_lt (mem_ball_zero_iff.1 hp)
      rw [Real.norm_eq_abs, abs_lt] at h0 h1
      apply ne_of_gt
      linarith [h0.2, h1.2]
  exact ⟨G, hGC, hK, fun p h0 h1 => hG p (mem_ball_of_box hr.le h0 h1)⟩

private theorem nf_coords {D T α β χ c A r : ℝ} {G : Plane → Plane}
    (hG : ∀ p : Plane, |p 0| ≤ r → |p 1| ≤ r → G p = !₂[p 1, nf D T α β χ c A (p 0) (p 1)])
    {Y : ℝ → Plane} (hY : ∀ t, HasDerivAt Y (G (Y t)) t) {t : ℝ} (h0 : |Y t 0| ≤ r)
    (h1 : |Y t 1| ≤ r) : HasDerivAt (fun t => Y t 0) (Y t 1) t ∧
      HasDerivAt (fun t => Y t 1) (nf D T α β χ c A (Y t 0) (Y t 1)) t := by
  have e0 := plane_coord (hY t) 0
  have e1 := plane_coord (hY t) 1
  rw [hG _ h0 h1] at e0 e1
  exact ⟨by simpa using e0, by simpa using e1⟩

/-- If the trace is negative and small, the energy bounds an annulus around the steady state. -/
private theorem exists_annulus {d T α β χ c A r : ℝ} (R : Rng α β χ c A) (hd : 0 < d)
    (hd' : d ≤ 1 / 1000) (hr : 0 < r) (hrd : r ≤ d / 2000) (hT : T < 0) (hT' : -(r ^ 2) < T)
    {G : Plane → Plane} (hGC : ContDiff ℝ 1 G) (hK : ∃ K : NNReal, LipschitzWith K G)
    (hG : ∀ p : Plane, |p 0| ≤ r → |p 1| ≤ r → G p = !₂[p 1, nf (-d) T α β χ c A (p 0) (p 1)]) :
    ∃ V : ℝ → ℝ → ℝ, ∃ c₀ z₀ : ℝ, Annulus G V (dV d T α β χ c A) r c₀ (d * r ^ 2 / 16) ∧
      |z₀| ≤ r ∧ V 0 z₀ = c₀ ∧ dV d T α β χ c A 0 z₀ < 0 := by
  have hr4 : r ≤ 1 / 10000 := by linarith
  have hA := R.A₁
  obtain ⟨I, hI0, hI⟩ := exists_potential R d
  have hVb := fun w z (hw : |w| ≤ r) (hz : |z| ≤ r) =>
    energy_bounds (I := I) R hd (by linarith) hrd hI0 hI hw hz
  obtain ⟨ρ, hρ, hin⟩ := qq_inner (α := α) (β := β) (χ := χ) (c := c) (by linarith : 0 < A) hd hT
  obtain ⟨z₀, hz₀, hzr, hzc, hzρ⟩ := exists_small (c := d * r ^ 2 / 16) (ρ := d / 8 * ρ ^ 2) hr
    (by positivity) (by positivity)
  have habs : |(0 : ℝ)| ≤ r := by simpa using hr.le
  have hz₀r : |z₀| ≤ r := by rwa [abs_of_pos hz₀]
  obtain ⟨-, -, hb1, hb2⟩ := hVb 0 z₀ habs hz₀r
  have hpos : 0 < kin d α β χ 0 z₀ - I 0 := lt_of_lt_of_le (by positivity) hb1
  have hb2' : kin d α β χ 0 z₀ - I 0 ≤ 2 * z₀ ^ 2 := by simpa using hb2
  have hinner : ∀ w z, |w| ≤ r → |z| ≤ r →
      kin d α β χ w z - I w ≤ 2 * (kin d α β χ 0 z₀ - I 0) → qq d T α β χ c A w z < 0 := by
    intro w z hw hz hle
    have h1 := (hVb w z hw hz).2.2.1
    have h2 : w ^ 2 + z ^ 2 < ρ ^ 2 := by
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity : 0 ≤ d / 8)]
    exact hin w z (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg z]) hρ.le)
      (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg w]) hρ.le)
  refine ⟨fun w z => kin d α β χ w z - I w, kin d α β χ 0 z₀ - I 0, z₀, ?_, hz₀r, rfl, ?_⟩
  · refine ⟨hK, hGC, fun p h0 h1 => ?_, fun Y hY t h0 h1 => ?_, fun w z hw hz hle => ?_,
      fun w z hw hz hle => ?_, fun w z hw hz hle => ?_, fun p h0 h1 hle hG0 => ?_, hpos,
      by linarith⟩
    · have hs := (hVb _ _ h0 h1).1
      exact (kin_continuousAt (by linarith)).sub (ContinuousAt.comp (g := I)
        (f := fun q : Plane => q 0) (hI _ (h0.trans hr4)).continuousAt (by fun_prop))
    · obtain ⟨e0, e1⟩ := nf_coords hG hY h0 h1
      have hs := (hVb _ _ h0 h1).1
      obtain ⟨w1, w2⟩ := abs_le.1 h0
      obtain ⟨z1, z2⟩ := abs_le.1 h1
      exact energy_deriv (by linarith) (by linarith) (by linarith) (hI _ (h0.trans hr4)) e0 e1
    · have h1 := (hVb w z hw hz).2.2.1
      have h2 : w ^ 2 + z ^ 2 < r ^ 2 := by
        by_contra hc
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity : 0 ≤ d / 8),
          (by positivity : 0 < d * r ^ 2)]
      exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg z]) hr.le,
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg w]) hr.le⟩
    · obtain ⟨s1, s2, -, v2⟩ := hVb w z hw hz
      have := qq_outer R hd hd' hrd hT hT' hw hz s1 s2 v2 hle
      unfold dV
      positivity
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hinner w z hw hz hle).le
    · rw [hG p h0 h1] at hG0
      have e1 : p 1 = 0 := by simpa using congrArg (fun q : Plane => q 0) hG0
      have e2 : nf (-d) T α β χ c A (p 0) (p 1) = 0 := by
        simpa using congrArg (fun q : Plane => q 1) hG0
      rw [e1] at e2
      have e4 := nf_zero R (h0.trans hr4) (hVb _ _ h0 h1).1 e2
      rw [e4, e1] at hle
      have : kin d α β χ 0 0 - I 0 = 0 := by simp [kin, hI0]
      linarith
  · refine mul_neg_of_pos_of_neg (by positivity) (hinner 0 z₀ habs hz₀r (by linarith))

/-- If the trace is negative and small, a nonconstant periodic orbit stays in `|w|, |z| ≤ r`,
and a distinct orbit in that box approaches a point of it arbitrarily closely backward in
time. -/
private theorem exists_cycle {d T α β χ c A r : ℝ} (R : Rng α β χ c A) (hd : 0 < d)
    (hd' : d ≤ 1 / 1000) (hr : 0 < r) (hrd : r ≤ d / 2000) (hT : T < 0) (hT' : -(r ^ 2) < T) :
    ∃ w z w₁ z₁ : ℝ → ℝ, (∀ t, HasDerivAt w (z t) t) ∧
      (∀ t, HasDerivAt z (nf (-d) T α β χ c A (w t) (z t)) t) ∧
      (∀ t, HasDerivAt w₁ (z₁ t) t) ∧
      (∀ t, HasDerivAt z₁ (nf (-d) T α β χ c A (w₁ t) (z₁ t)) t) ∧
      (∀ t, |w t| ≤ r ∧ |z t| ≤ r) ∧ (∀ t, |w₁ t| ≤ r ∧ |z₁ t| ≤ r) ∧
      (∃ P > 0, Periodic w P ∧ Periodic z P) ∧ (∃ t, z t ≠ 0) ∧
      (∀ ε > 0, ∃ s ≥ 0, |w₁ (-s) - w 0| < ε ∧ |z₁ (-s) - z 0| < ε) ∧
      ∃ t₁ ≥ 0, ∀ t, ¬ (w₁ t₁ = w t ∧ z₁ t₁ = z t) := by
  obtain ⟨G, hGC, hK, hG⟩ := exists_global (D := -d) (T := T) (α := α) (β := β) (χ := χ) (c := c)
    R.A₁ hr (by linarith)
  obtain ⟨V, c₀, z₀, H, h1, h2, h3⟩ := exists_annulus R hd hd' hr hrd hT hT' hGC hK hG
  obtain ⟨X, b, hX, hb, hXb, hbb, ⟨P, hP, hper⟩, hne, happ, t₁, ht₁, hoff⟩ :=
    H.exists_periodic hr.le (x := !₂[0, z₀]) (by simpa using hr.le) (by simpa using h1)
      (by simpa using h2) (by simpa using h3)
  have cX := fun t => nf_coords hG hX (hXb t).1 (hXb t).2
  have cb := fun t => nf_coords hG hb (hbb t).1 (hbb t).2
  refine ⟨fun t => b t 0, fun t => b t 1, fun t => X t 0, fun t => X t 1, fun t => (cb t).1,
    fun t => (cb t).2, fun t => (cX t).1, fun t => (cX t).2, hbb, hXb,
    ⟨P, hP, fun t => by simp only [hper t], fun t => by simp only [hper t]⟩, ?_, fun ε hε => ?_,
    t₁, ht₁, fun t ht => hoff t ?_⟩
  · by_contra! hz
    refine hne ?_
    rw [hG _ (hbb 0).1 (hbb 0).2]
    have e1 : HasDerivAt (fun t => b t 1) 0 0 := by
      simpa only [hz] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have e2 := (cb 0).2.unique e1
    rw [hz 0] at e2 ⊢
    rw [e2]
    ext i
    fin_cases i <;> simp
  · obtain ⟨s, hs, h⟩ := happ ε hε
    rw [dist_eq_norm] at h
    refine ⟨s, hs, ?_, ?_⟩
    · simpa using (PiLp.norm_apply_le (X (-s) - b 0) 0).trans_lt h
    · simpa using (PiLp.norm_apply_le (X (-s) - b 0) 1).trans_lt h
  · ext i
    fin_cases i
    · exact ht.1
    · exact ht.2

/-- The first component of the reduced field as an explicit function. -/
private def phi (p : Parameter) (a b : ℝ) : ℝ :=
  -a + 8 * b + 16384 / 819 * (3 / 2 - a - b) / (11 / 468 + (3 / 2 - a - b))
    - p 1 * a * (3 / 2 - a - b + p 0 * a)

private theorem vectorField_eq (p : Parameter) (x : State) :
    vectorField p x = ![phi p (x 0) (x 1), 6 - 3 * x 0 - 12 * x 1] := by
  have e : beta * (1 + 1) = 11 / 468 := by norm_num [beta]
  have e1 : xi p = 1 := by simp [xi, rates]
  ext i
  fin_cases i
  · simp only [vectorField, e1, e, phi, remaining, total, rates]
    simp
  · simp only [vectorField, e1, remaining, total, rates]
    simp
    ring

/-- The shifted denominator of the saturating term at the steady state with `x₂ = u`. -/
private def AA (u : ℝ) : ℝ := 11 / 468 + (3 * u - 1 / 2)

/-- The negative of the quadratic Taylor coefficient of the saturating term in `phi`. -/
private def cc (u : ℝ) : ℝ := 16384 / 819 * (11 / 468) / AA u ^ 3

/-- The derivative of the saturating term. -/
private def mm (u : ℝ) : ℝ := 16384 / 819 * (11 / 468) / AA u ^ 2

/-- The first component of the field on the line where the second component vanishes. -/
private def gg (p : Parameter) (u : ℝ) : ℝ := phi p (2 - 4 * u) u

private def al (p : Parameter) (u : ℝ) : ℝ := 3 * (-9 * cc u + 12 * p 1 - 16 * (p 0 * p 1))

private def be (p : Parameter) (u : ℝ) : ℝ := -6 * cc u + 7 * p 1 - 8 * (p 0 * p 1)

private def ch (p : Parameter) (u : ℝ) : ℝ := (p 1 - p 0 * p 1 - cc u) / 3

/-- The trace of the Jacobian at the steady state with `x₂ = u`. -/
private def tr (p : Parameter) (u : ℝ) : ℝ :=
  -13 - mm u - p 1 * (3 * u - 1 / 2 - (2 - 4 * u)) - 2 * (p 0 * p 1) * (2 - 4 * u)

/-- Minus the determinant of the Jacobian at the steady state with `x₂ = u`. -/
private def dt (p : Parameter) (u : ℝ) : ℝ :=
  3 * (-12 - 3 * mm u - p 1 * (4 * (3 * u - 1 / 2) - 3 * (2 - 4 * u))
    - 8 * (p 0 * p 1) * (2 - 4 * u))

private theorem phi_eq_nf {p : Parameter} {u w z : ℝ} (hA : AA u ≠ 0)
    (hm : AA u - (3 * w + z / 3) ≠ 0) :
    3 * phi p (2 - 4 * u + 4 * w + z / 3) (u - w) - 12 * z =
      3 * gg p u + nf (dt p u) (tr p u) (al p u) (be p u) (ch p u) (cc u) (AA u) w z := by
  have e1 : 11 / 468 + (3 / 2 - (2 - 4 * u + 4 * w + z / 3) - (u - w)) =
      AA u - (3 * w + z / 3) := by unfold AA; ring
  have e2 : 11 / 468 + (3 / 2 - (2 - 4 * u) - u) = AA u := by unfold AA; ring
  have e3 : 3 / 2 - (2 - 4 * u + 4 * w + z / 3) - (u - w) =
      AA u - (3 * w + z / 3) - 11 / 468 := by unfold AA; ring
  have e4 : 3 / 2 - (2 - 4 * u) - u = AA u - 11 / 468 := by unfold AA; ring
  have e5 : u = (AA u + 223 / 468) / 3 := by unfold AA; ring
  unfold gg phi nf dt tr al be ch cc mm
  rw [e1, e2, e3, e4]
  generalize hP : AA u - (3 * w + z / 3) = P at *
  generalize AA u = Q at *
  subst e5
  obtain rfl : z = 3 * (Q - P - 3 * w) := by linarith
  field_simp
  ring

/-- The affine chart around the steady state with `x₂ = u`, in which the system becomes
`w' = z`. -/
private def chart (u w z : ℝ) : State := ![2 - 4 * u + 4 * w + z / 3, u - w]

private theorem vectorField_chart {p : Parameter} {u w z : ℝ} (hg : gg p u = 0) (hA : AA u ≠ 0)
    (hm : AA u - (3 * w + z / 3) ≠ 0) :
    vectorField p (chart u w z) =
      ![4 * z + nf (dt p u) (tr p u) (al p u) (be p u) (ch p u) (cc u) (AA u) w z / 3, -z] := by
  have h := phi_eq_nf (p := p) hA hm
  rw [vectorField_eq]
  ext i
  fin_cases i
  · simp only [chart]
    simp
    linarith
  · simp only [chart]
    simp
    ring

/-- Orbits of the normal form give orbits of the reduced system. -/
private theorem hasDerivAt_chart {p : Parameter} {u : ℝ} (hg : gg p u = 0) (hA : AA u ≠ 0)
    {w z : ℝ → ℝ} {t : ℝ} (hm : AA u - (3 * w t + z t / 3) ≠ 0) (hw : HasDerivAt w (z t) t)
    (hz : HasDerivAt z
      (nf (dt p u) (tr p u) (al p u) (be p u) (ch p u) (cc u) (AA u) (w t) (z t)) t) :
    HasDerivAt (fun t => chart u (w t) (z t)) (vectorField p (chart u (w t) (z t))) t := by
  rw [vectorField_chart hg hA hm, hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [chart] using ((hw.const_mul 4).const_add (2 - 4 * u)).fun_add (hz.div_const 3)
  · simpa [chart] using hw.const_sub u

/-- Orbits of the reduced system give orbits of the normal form. -/
private theorem hasDerivAt_unchart {p : Parameter} {u : ℝ} (hg : gg p u = 0) (hA : AA u ≠ 0)
    {γ : ℝ → State} (hγ : ∀ t, HasDerivAt γ (vectorField p (γ t)) t)
    (hm : ∀ t, 11 / 468 + (3 / 2 - γ t 0 - γ t 1) ≠ 0) :
    ∃ w z : ℝ → ℝ, (∀ t, γ t = chart u (w t) (z t)) ∧ (∀ t, HasDerivAt w (z t) t) ∧
      (∀ t, w t = u - γ t 1) ∧ (∀ t, z t = 3 * γ t 0 + 12 * γ t 1 - 6) ∧
      ∀ t, HasDerivAt z
        (nf (dt p u) (tr p u) (al p u) (be p u) (ch p u) (cc u) (AA u) (w t) (z t)) t := by
  have he : ∀ t, γ t = chart u (u - γ t 1) (3 * γ t 0 + 12 * γ t 1 - 6) := fun t => by
    ext i
    fin_cases i
    · simp [chart]; ring
    · simp [chart]
  have hd : ∀ t, HasDerivAt (fun t => γ t 0) (vectorField p (γ t) 0) t ∧
      HasDerivAt (fun t => γ t 1) (vectorField p (γ t) 1) t := fun t =>
    ⟨hasDerivAt_pi.1 (hγ t) 0, hasDerivAt_pi.1 (hγ t) 1⟩
  have hv : ∀ t, vectorField p (γ t) = ![4 * (3 * γ t 0 + 12 * γ t 1 - 6) + nf (dt p u) (tr p u)
      (al p u) (be p u) (ch p u) (cc u) (AA u) (u - γ t 1) (3 * γ t 0 + 12 * γ t 1 - 6) / 3,
      -(3 * γ t 0 + 12 * γ t 1 - 6)] := fun t => by
    conv_lhs => rw [he t]
    refine vectorField_chart hg hA fun h => hm t ?_
    rw [← h]; unfold AA; ring
  refine ⟨_, _, he, fun t => ?_, fun _ => rfl, fun _ => rfl, fun t => ?_⟩
  · have := (hd t).2.const_sub u
    rw [hv t] at this
    simpa using this
  · refine ((((hd t).1.const_mul 3).add ((hd t).2.const_mul 12)).sub_const 6).congr_deriv ?_
    rw [hv t]
    simp
    ring

/-- The explicit Jacobian of the reduced field. -/
private def jac (p : Parameter) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 - 16384 / 819 * (11 / 468) / (11 / 468 + (3 / 2 - a - b)) ^ 2
      - p 1 * (3 / 2 - a - b + p 0 * a) - p 1 * a * (-1 + p 0),
    8 - 16384 / 819 * (11 / 468) / (11 / 468 + (3 / 2 - a - b)) ^ 2 + p 1 * a; -3, -12]

private theorem hasFDerivAt_vectorField {p : Parameter} {x : State}
    (h : 11 / 468 + (3 / 2 - x 0 - x 1) ≠ 0) :
    HasFDerivAt (vectorField p) (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (jac p (x 0) (x 1)))) x := by
  have e : vectorField p = fun x => ![phi p (x 0) (x 1), 6 - 3 * x 0 - 12 * x 1] :=
    funext (vectorField_eq p)
  rw [e, hasFDerivAt_pi']
  have h0 : HasFDerivAt (fun x : State => x 0)
      (ContinuousLinearMap.proj 0 : State →L[ℝ] ℝ) x := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have h1 : HasFDerivAt (fun x : State => x 1)
      (ContinuousLinearMap.proj 1 : State →L[ℝ] ℝ) x := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hy := (h0.const_sub (3 / 2)).sub h1
  intro i
  fin_cases i
  · have := (((h0.neg.add (h1.const_mul 8)).add (((hy.const_mul (16384 / 819)).mul
      ((hasDerivAt_inv h).comp_hasFDerivAt x (hy.const_add (11 / 468))))))).sub
      ((h0.const_mul (p 1)).mul (hy.add (h0.const_mul (p 0))))
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
    · simp [phi, div_eq_mul_inv]
  · refine ((((h0.const_mul 3).const_sub 6).sub (h1.const_mul 12)).congr_fderiv ?_)
    ext v
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

private theorem jacobian_eq {p : Parameter} {x : State}
    (h : 11 / 468 + (3 / 2 - x 0 - x 1) ≠ 0) : jacobian p x = jac p (x 0) (x 1) := by
  ext i j
  rw [jacobian, (hasFDerivAt_vectorField h).fderiv]
  simp [Matrix.toLin'_apply]

/-- Candidate equilibrium point `![2 - 4 * u, u]` where the second component vanishes (a zero of
the vector field when `gg p u = 0`, and a physical `SteadyState` when also `1 / 6 < u < 1 / 2`,
`steady_pt`). -/
private def pt (u : ℝ) : State := ![2 - 4 * u, u]

private theorem jac_trace (p : Parameter) (u : ℝ) : (jac p (2 - 4 * u) u).trace = tr p u := by
  have : 11 / 468 + (3 / 2 - (2 - 4 * u) - u) = AA u := by unfold AA; ring
  simp only [jac, Matrix.trace_fin_two_of, this, tr, mm]
  ring

private theorem jac_det (p : Parameter) (u : ℝ) : (jac p (2 - 4 * u) u).det = -dt p u := by
  have : 11 / 468 + (3 / 2 - (2 - 4 * u) - u) = AA u := by unfold AA; ring
  simp only [jac, Matrix.det_fin_two_of, this, dt, mm]
  ring

private theorem pt_physical {u : ℝ} (h1 : 1 / 6 < u) (h2 : u < 1 / 2) : pt u ∈ physical := by
  simp only [physical, pt, remaining, total, mem_ofPred_eq]
  simp
  constructor
  · linarith
  · constructor <;> linarith

private theorem steady_iff {p : Parameter} {x : State} : vectorField p x = 0 ↔
    x = pt (x 1) ∧ gg p (x 1) = 0 := by
  rw [vectorField_eq]
  constructor
  · intro h
    have h0 : phi p (x 0) (x 1) = 0 := by simpa using congrFun h 0
    have h1 : 6 - 3 * x 0 - 12 * x 1 = 0 := by simpa using congrFun h 1
    have h2 : x 0 = 2 - 4 * x 1 := by linarith
    refine ⟨?_, by rw [gg, ← h2, h0]⟩
    ext i
    fin_cases i
    · simp [pt, h2]
    · simp [pt]
  · rintro ⟨h1, h2⟩
    have h0 : x 0 = 2 - 4 * x 1 := by simpa [pt] using congrFun h1 0
    ext i
    fin_cases i
    · simpa [h0, gg] using h2
    · simp [h0]; ring

private theorem steady_pt {p : Parameter} {u : ℝ} (h1 : 1 / 6 < u) (h2 : u < 1 / 2)
    (hg : gg p u = 0) : SteadyState p (pt u) :=
  ⟨pt_physical h1 h2, steady_iff.2 (by simpa [pt] using hg)⟩

private theorem saddle_pt {p : Parameter} {u : ℝ} (h1 : 1 / 6 < u) (h2 : u < 1 / 2)
    (hg : gg p u = 0) (hd : 0 < dt p u) : Saddle p (pt u) := by
  refine ⟨steady_pt h1 h2 hg, ?_⟩
  have h : 11 / 468 + (3 / 2 - pt u 0 - pt u 1) ≠ 0 := by
    rw [show pt u 0 = 2 - 4 * u by simp [pt], show pt u 1 = u by simp [pt]]
    apply ne_of_gt
    linarith
  rw [jacobian_eq h]
  simpa [pt, jac_det] using hd

private theorem isHurwitz_two {J : Matrix (Fin 2) (Fin 2) ℝ} (ht : J.trace < 0) (hd : 0 < J.det) :
    J.IsHurwitz := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  rw [Matrix.det_fin_two] at hμ hd
  rw [Matrix.trace_fin_two] at ht
  have e : (μ - J 0 0) * (μ - J 1 1) - J 0 1 * J 1 0 = 0 := by
    simpa [Matrix.algebraMap_matrix_apply] using hμ
  have h1 : (μ.re - J 0 0) * (μ.re - J 1 1) - μ.im * μ.im - J 0 1 * J 1 0 = 0 := by
    simpa using congrArg Complex.re e
  have h2 : (μ.re - J 0 0) * μ.im + μ.im * (μ.re - J 1 1) = 0 := by
    simpa using congrArg Complex.im e
  by_contra! hc
  by_cases hi : μ.im = 0
  · rw [hi] at h1
    nlinarith [mul_nonneg hc hc, mul_nonneg hc (neg_nonneg.2 ht.le)]
  · have : (2 * μ.re - (J 0 0 + J 1 1)) * μ.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact hi h

private theorem contDiffAt_vectorField {p : Parameter} {x : State}
    (h : 11 / 468 + (3 / 2 - x 0 - x 1) ≠ 0) : ContDiffAt ℝ 1 (vectorField p) x := by
  have e : vectorField p = fun x => ![phi p (x 0) (x 1), 6 - 3 * x 0 - 12 * x 1] :=
    funext (vectorField_eq p)
  rw [e, contDiffAt_pi]
  have h0 : ContDiffAt ℝ 1 (fun x : State => x 0) x := by fun_prop
  have h1 : ContDiffAt ℝ 1 (fun x : State => x 1) x := by fun_prop
  have hy := (contDiffAt_const (c := (3 / 2 : ℝ))).sub h0 |>.sub h1
  intro i
  fin_cases i
  · exact ((h0.neg.add (contDiffAt_const.mul h1)).add ((contDiffAt_const.mul hy).div
      (contDiffAt_const.add hy) h)).sub ((contDiffAt_const.mul h0).mul
      (hy.add (contDiffAt_const.mul h0)))
  · exact (contDiffAt_const.sub (contDiffAt_const.mul h0)).sub (contDiffAt_const.mul h1)

private theorem isOpen_physical : IsOpen physical := by
  have c0 : Continuous fun x : State => x 0 := continuous_apply 0
  have c1 : Continuous fun x : State => x 1 := continuous_apply 1
  have c2 : Continuous remaining := by unfold remaining; fun_prop
  have e : physical = {x | 0 < x 0} ∩ ({x | 0 < x 1} ∩ {x | 0 < remaining x}) := rfl
  rw [e]
  exact (isOpen_lt continuous_const c0).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2))

/-- A steady state whose Jacobian has negative trace and positive determinant is stable. -/
private theorem stable_pt {p : Parameter} {u : ℝ} (h1 : 1 / 6 < u) (h2 : u < 1 / 2)
    (hg : gg p u = 0) (ht : tr p u < 0) (hd : dt p u < 0) : AsymptoticallyStable p (pt u) := by
  have hS := steady_pt h1 h2 hg
  have hx0 : pt u 0 = 2 - 4 * u := by simp [pt]
  have hx1 : pt u 1 = u := by simp [pt]
  have hy : 11 / 468 + (3 / 2 - pt u 0 - pt u 1) ≠ 0 := by
    rw [hx0, hx1]; apply ne_of_gt; linarith
  have hJ : (jac p (pt u 0) (pt u 1)).IsHurwitz := by
    rw [hx0, hx1]
    exact isHurwitz_two (by rwa [jac_trace]) (by rw [jac_det]; linarith)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_physical _ hS.1
  obtain ⟨δ, C, a, hδ, hC, ha, H⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
      hS.2 (hasFDerivAt_vectorField hy) hJ (contDiffAt_vectorField hy)
  -- forward solutions extended to negative times by their tangent line
  have hext : ∀ γ : ℝ → State, ForwardSolution p γ → dist (γ 0) (pt u) < δ → ∀ t, 0 ≤ t →
      ‖γ t - pt u‖ ≤ C * Real.exp (-(a * t)) * ‖γ 0 - pt u‖ := by
    intro γ hγ hd t ht
    let γ' : ℝ → State := fun t => if 0 ≤ t then γ t else γ 0 + t • vectorField p (γ 0)
    have e0 : ∀ t, 0 ≤ t → γ' t = γ t := fun t ht => ite_eq_left ht
    have hγ' : ∀ t, 0 ≤ t → HasDerivAt γ' (vectorField p (γ' t)) t := by
      intro t ht
      rw [e0 t ht]
      rcases ht.eq_or_lt with h | h
      · subst h
        have r1 : HasDerivWithinAt γ' (vectorField p (γ 0)) (Ici 0) 0 :=
          (hγ.1 0 self_mem_Ici).congr (fun t ht => e0 t ht) (e0 0 le_rfl)
        have r2 : HasDerivWithinAt γ' (vectorField p (γ 0)) (Iic 0) 0 := by
          have : HasDerivAt (fun t : ℝ => γ 0 + t • vectorField p (γ 0))
              (vectorField p (γ 0)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vectorField p (γ 0))).const_add (γ 0)
          refine this.hasDerivWithinAt.congr (fun t ht => ?_) (by simp [γ'])
          rcases (mem_Iic.1 ht).eq_or_lt with h | h
          · simp [γ', h]
          · simp [γ', not_le.2 h]
        simpa using r2.union r1
      · refine ((hγ.1 t ht).hasDerivAt (Ici_mem_nhds h)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds h] with s hs using e0 s hs.le
    have := (H (γ 0) (by rwa [← dist_eq_norm])).2 γ' hγ' (e0 0 le_rfl) t ht
    rwa [e0 t ht] at this
  refine ⟨hS, ⟨min δ (ρ / (C + 1)), by positivity, fun z hz hd => ?_⟩, fun ε hε =>
    ⟨min δ (ε / (C + 1)), by positivity, fun γ hγ hd t ht => ?_⟩, δ, hδ, fun γ hγ hd => ?_⟩
  · have hzδ : ‖z - pt u‖ < δ := by rw [← dist_eq_norm]; exact hd.trans_le (min_le_left _ _)
    obtain ⟨γ, h0, hγ⟩ := (H z hzδ).1
    refine ⟨γ, ⟨fun t ht => (hγ t ht).hasDerivWithinAt, fun t ht => hball ?_⟩, h0⟩
    have h3 := (H z hzδ).2 γ hγ h0 t ht
    have h4 : dist z (pt u) < ρ / (C + 1) := hd.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith), dist_eq_norm] at h4
    rw [Metric.mem_ball, dist_eq_norm]
    have h5 : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h6 : C * Real.exp (-(a * t)) * ‖z - pt u‖ ≤ C * 1 * ‖z - pt u‖ := by gcongr
    nlinarith [norm_nonneg (z - pt u)]
  · have h3 := hext γ hγ (hd.trans_le (min_le_left _ _)) t ht
    have h4 : dist (γ 0) (pt u) < ε / (C + 1) := hd.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith), dist_eq_norm] at h4
    rw [dist_eq_norm]
    have h5 : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h6 : C * Real.exp (-(a * t)) * ‖γ 0 - pt u‖ ≤ C * 1 * ‖γ 0 - pt u‖ := by gcongr
    nlinarith [norm_nonneg (γ 0 - pt u)]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 := hext γ hγ hd
    have h4 : Tendsto (fun t => C * Real.exp (-(a * t)) * ‖γ 0 - pt u‖) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop ha)).const_mul C |>.mul_const ‖γ 0 - pt u‖
      simpa using this
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h4
    filter_upwards [eventually_ge_atTop 0] with t ht using h3 t ht

private theorem bif_apply : bifurcationParameter 0 = 1 / 6 ∧ bifurcationParameter 1 = 324 / 7 := by
  simp [bifurcationParameter]

private theorem pt_bif : pt (1 / 4) = bifurcationState := by
  ext i
  fin_cases i
  · simp [pt, bifurcationState]; norm_num
  · simp [pt, bifurcationState]

private theorem AA_bif : AA (1 / 4) = 32 / 117 := by norm_num [AA]

private theorem cc_bif : cc (1 / 4) = 1287 / 56 := by rw [cc, AA_bif]; norm_num

private theorem mm_bif : mm (1 / 4) = 44 / 7 := by rw [mm, AA_bif]; norm_num

private theorem coef_bif : gg bifurcationParameter (1 / 4) = 0 ∧
    tr bifurcationParameter (1 / 4) = 0 ∧ dt bifurcationParameter (1 / 4) = 0 ∧
    al bifurcationParameter (1 / 4) = 37827 / 56 ∧ be bifurcationParameter (1 / 4) = 3483 / 28 ∧
    ch bifurcationParameter (1 / 4) = 291 / 56 := by
  obtain ⟨h0, h1⟩ := bif_apply
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gg, phi, h0, h1]; norm_num
  · rw [tr, h0, h1, mm_bif]; norm_num
  · rw [dt, h0, h1, mm_bif]; norm_num
  · rw [al, h0, h1, cc_bif]; norm_num
  · rw [be, h0, h1, cc_bif]; norm_num
  · rw [ch, h0, h1, cc_bif]; norm_num

/-- The second Jordan component of the field at the bifurcation. -/
private def jf (a b : ℝ) : ℝ :=
  (37827 / 56 * (3 * a) ^ 2 + 3483 / 28 * (3 * a) * (3 * b) + 291 / 56 * (3 * b) ^ 2
    - 3 * (1287 / 56) * (9 * a + b) ^ 3 / (32 / 117 - (9 * a + b))) / 3

private theorem jordanField_eq {y : State} (h : 32 / 117 - (9 * y 0 + y 1) ≠ 0) :
    jordanField bifurcationParameter y = ![y 1, jf (y 0) (y 1)] := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := coef_bif
  have e : fromJordan y = chart (1 / 4) (3 * y 0) (3 * y 1) := by
    ext i
    fin_cases i
    · simp [fromJordan, chart]; ring
    · simp [fromJordan, chart]
  have hv := vectorField_chart (p := bifurcationParameter) (u := 1 / 4) (w := 3 * y 0)
    (z := 3 * y 1) c1 (by rw [AA_bif]; norm_num) (by
      rw [AA_bif]; intro h0; apply h; linarith)
  rw [c2, c3, c4, c5, c6, cc_bif, AA_bif] at hv
  ext i
  simp only [jordanField, e, hv]
  fin_cases i
  · simp
  · simp [nf, jf]; ring

private theorem jordanField_zero (p : Parameter) (y : State) : jordanField p y 0 = y 1 := by
  simp [jordanField, vectorField_eq, fromJordan]
  ring

private theorem ev_near : ∀ᶠ y : State in 𝓝 0, 32 / 117 - (9 * y 0 + y 1) ≠ 0 := by
  have hc : Continuous fun y : State => 32 / 117 - (9 * y 0 + y 1) := by fun_prop
  exact (hc.tendsto 0).eventually_ne (by simp)

private theorem hasFDerivAt_jf :
    HasFDerivAt (fun y : State => jf (y 0) (y 1)) (0 : State →L[ℝ] ℝ) 0 := by
  have van : ∀ {f g : State → ℝ}, DifferentiableAt ℝ f 0 → DifferentiableAt ℝ g 0 → f 0 = 0 →
      g 0 = 0 → HasFDerivAt (fun y => f y * g y) (0 : State →L[ℝ] ℝ) 0 := by
    intro f g hf hg h1 h2
    simpa [h1, h2] using hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  have v1 := van (f := fun y => y 0) (g := fun y => 3 * (37827 / 56) * y 0 + 3 * (3483 / 28) * y 1)
    (by fun_prop) (by fun_prop) (by simp) (by simp)
  have v2 := van (f := fun y => y 1) (g := fun y => 3 * (291 / 56) * y 1)
    (by fun_prop) (by fun_prop) (by simp) (by simp)
  have v3 := van (f := fun y => 9 * y 0 + y 1)
    (g := fun y => 1287 / 56 * (9 * y 0 + y 1) ^ 2 / (32 / 117 - (9 * y 0 + y 1)))
    (by fun_prop) (by fun_prop (disch := simp)) (by simp) (by simp)
  have v4 : HasFDerivAt _ ((0 + 0 - 0 : State →L[ℝ] ℝ)) (0 : State) := (v1.add v2).sub v3
  rw [add_zero, sub_zero] at v4
  refine v4.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [jf, Pi.add_apply, Pi.sub_apply]
  ring

private theorem fderiv_jordanField (v : State) :
    fderiv ℝ (jordanField bifurcationParameter) 0 v = ![v 1, 0] := by
  have he : jordanField bifurcationParameter =ᶠ[𝓝 0] fun y => ![y 1, jf (y 0) (y 1)] := by
    filter_upwards [ev_near] with y hy using jordanField_eq hy
  have h1 : HasFDerivAt (fun x : State => x 1)
      (ContinuousLinearMap.proj 1 : State →L[ℝ] ℝ) 0 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) 0
  have hj := hasFDerivAt_jf
  have hL : HasFDerivAt (fun y : State => (![y 1, jf (y 0) (y 1)] : State))
      (ContinuousLinearMap.pi ![(ContinuousLinearMap.proj 1 : State →L[ℝ] ℝ), 0]) 0 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact h1.congr_fderiv (by ext v; simp)
    · exact hj.congr_fderiv (by ext v; simp)
  rw [he.fderiv_eq, hL.fderiv]
  ext i
  fin_cases i <;> simp

private theorem quadratic20_zero : quadratic20 bifurcationParameter 0 = 0 := by
  have : (fun u : ℝ => jordanField bifurcationParameter ![u, 0] 0) = fun _ => 0 := by
    funext u; simp [jordanField_zero]
  simp [quadratic20, this]

private theorem quadratic20_pos : 0 < quadratic20 bifurcationParameter 1 := by
  have hnb : ∀ᶠ u : ℝ in 𝓝 0, 32 / 117 - 9 * u ≠ 0 := by
    have hc : Continuous fun u : ℝ => 32 / 117 - 9 * u := by fun_prop
    exact (hc.tendsto 0).eventually_ne (by simp)
  have h1 : (fun u : ℝ => jordanField bifurcationParameter ![u, 0] 1) =ᶠ[𝓝 0] fun u => jf u 0 := by
    filter_upwards [hnb] with u hu
    rw [jordanField_eq (by simpa using hu)]
    simp
  -- the first derivative close to the origin
  have hsub : ∀ u, HasDerivAt (fun u : ℝ => 32 / 117 - 9 * u) (-9) u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul 9).const_sub (32 / 117)
  have hd : ∀ u, 32 / 117 - 9 * u ≠ 0 → HasDerivAt (fun u => jf u 0)
      (6 * (37827 / 56) * u - 1287 / 56 * (2187 * u ^ 2 * (32 / 117 - 9 * u) + 6561 * u ^ 3) *
        ((32 / 117 - 9 * u) ^ 2)⁻¹) u := by
    intro u hu
    have a1 := ((hasDerivAt_pow 2 u).const_mul (3 * (37827 / 56))).sub
      (((hasDerivAt_pow 3 u).const_mul (729 * (1287 / 56))).mul ((hsub u).inv hu))
    refine (a1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · norm_num
      field_simp
      ring
    · simp only [jf, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply, Pi.inv_apply]
      ring_nf
  have h2 : deriv (fun u : ℝ => jordanField bifurcationParameter ![u, 0] 1) =ᶠ[𝓝 0] fun u =>
      6 * (37827 / 56) * u - 1287 / 56 * (2187 * u ^ 2 * (32 / 117 - 9 * u) + 6561 * u ^ 3) *
        ((32 / 117 - 9 * u) ^ 2)⁻¹ := by
    filter_upwards [h1.deriv, hnb] with u hu hu'
    rw [hu, (hd u hu').deriv]
  have h3 : HasDerivAt (fun u : ℝ =>
      6 * (37827 / 56) * u - 1287 / 56 * (2187 * u ^ 2 * (32 / 117 - 9 * u) + 6561 * u ^ 3) *
        ((32 / 117 - 9 * u) ^ 2)⁻¹) (6 * (37827 / 56)) 0 := by
    have b1 := (hasDerivAt_id (0 : ℝ)).const_mul (6 * (37827 / 56 : ℝ))
    have b2 := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2187 : ℝ)).mul (hsub 0)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (6561 : ℝ))
    have b3 := ((hsub 0).pow 2).inv (by norm_num)
    refine ((b1.sub ((b2.const_mul (1287 / 56 : ℝ)).mul b3)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
    · norm_num
    · simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, Pi.add_apply, Pi.pow_apply, id]
  rw [quadratic20, h2.deriv_eq, h3.deriv]
  norm_num

private theorem quadratic11_pos : 0 < quadratic11 bifurcationParameter := by
  have hnb : ∀ᶠ u : ℝ in 𝓝 0, 32 / 117 - 9 * u ≠ 0 := by
    have hc : Continuous fun u : ℝ => 32 / 117 - 9 * u := by fun_prop
    exact (hc.tendsto 0).eventually_ne (by simp)
  have h1 : (fun u : ℝ => deriv (fun v : ℝ => jordanField bifurcationParameter ![u, v] 1) 0)
      =ᶠ[𝓝 0] fun u => 3 * (3483 / 28) * u - 1287 / 56 * (243 * u ^ 2 * (32 / 117 - 9 * u)
        + 729 * u ^ 3) * ((32 / 117 - 9 * u) ^ 2)⁻¹ := by
    filter_upwards [hnb] with u hu
    have hc : Continuous fun v : ℝ => 32 / 117 - (9 * u + v) := by fun_prop
    have e1 : (fun v : ℝ => jordanField bifurcationParameter ![u, v] 1) =ᶠ[𝓝 0]
        fun v => jf u v := by
      filter_upwards [(hc.tendsto 0).eventually_ne (by simpa using hu)] with v hv
      rw [jordanField_eq (by simpa using hv)]
      simp
    rw [e1.deriv_eq]
    refine HasDerivAt.deriv ?_
    have hv : HasDerivAt (fun v : ℝ => 9 * u + v) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (9 * u)
    have hu' : 32 / 117 - (9 * u + 0) ≠ 0 := by simpa using hu
    have a1 := (((hasDerivAt_id (0 : ℝ)).const_mul (3483 / 28 * (3 * u))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * (291 / 56) : ℝ))).sub
      (((hv.pow 3).const_mul (1287 / 56 : ℝ)).mul ((hv.const_sub (32 / 117)).inv hu'))
    refine ((a1.const_add (3 * (37827 / 56) * u ^ 2)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
    · norm_num
      field_simp
      ring
    · simp only [jf, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, Pi.add_apply,
        Pi.pow_apply, id]
      ring
  have hsub : ∀ u, HasDerivAt (fun u : ℝ => 32 / 117 - 9 * u) (-9) u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul 9).const_sub (32 / 117)
  have h3 : HasDerivAt (fun u : ℝ => 3 * (3483 / 28) * u - 1287 / 56 *
      (243 * u ^ 2 * (32 / 117 - 9 * u) + 729 * u ^ 3) * ((32 / 117 - 9 * u) ^ 2)⁻¹)
      (3 * (3483 / 28)) 0 := by
    have b1 := (hasDerivAt_id (0 : ℝ)).const_mul (3 * (3483 / 28 : ℝ))
    have b2 := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (243 : ℝ)).mul (hsub 0)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (729 : ℝ))
    have b3 := ((hsub 0).pow 2).inv (by norm_num)
    refine ((b1.sub ((b2.const_mul (1287 / 56 : ℝ)).mul b3)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
    · norm_num
    · simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, Pi.add_apply, Pi.pow_apply, id]
  rw [quadratic11, h1.deriv_eq, h3.deriv]
  norm_num

private theorem smooth_field : ContDiffAt ℝ 3 (fun z : Fin 4 → ℝ =>
    vectorField ![z 2, z 3] ![z 0, z 1]) ![1, 1 / 4, 1 / 6, 324 / 7] := by
  have e : (fun z : Fin 4 → ℝ => vectorField ![z 2, z 3] ![z 0, z 1]) = fun z =>
      ![phi ![z 2, z 3] (z 0) (z 1), 6 - 3 * z 0 - 12 * z 1] := by
    funext z; simp [vectorField_eq]
  rw [e, contDiffAt_pi]
  have h : ∀ i, ContDiffAt ℝ 3 (fun z : Fin 4 → ℝ => z i) ![1, 1 / 4, 1 / 6, 324 / 7] := fun i => by
    fun_prop
  have hy := ((contDiffAt_const (c := (3 / 2 : ℝ))).sub (h 0)).sub (h 1)
  intro i
  fin_cases i
  · simp only [phi]
    exact (((h 0).neg.add (contDiffAt_const.mul (h 1))).add ((contDiffAt_const.mul hy).div
      (contDiffAt_const.add hy) (by simp; norm_num))).sub ((h 3).mul (h 0) |>.mul
      (hy.add ((h 2).mul (h 0))))
  · exact (contDiffAt_const.sub (contDiffAt_const.mul (h 0))).sub (contDiffAt_const.mul (h 1))

private theorem unfolding_regular :
    DifferentiableAt ℝ unfoldingMap ![1, 1 / 4, 1 / 6, 324 / 7] ∧
      Function.Bijective (fderiv ℝ unfoldingMap ![1, 1 / 4, 1 / 6, 324 / 7]) := by
  set w : Fin 4 → ℝ := ![1, 1 / 4, 1 / 6, 324 / 7] with hw
  have hw0 : w 0 = 1 := by simp [hw]
  have hw1 : w 1 = 1 / 4 := by simp [hw]
  have hw2 : w 2 = 1 / 6 := by simp [hw]
  have hw3 : w 3 = 324 / 7 := by simp [hw]
  have h : ∀ i, HasFDerivAt (fun z : Fin 4 → ℝ => z i)
      (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ) w := fun i =>
    hasFDerivAt_apply (𝕜 := ℝ) i w
  have hy := ((h 0).const_sub (3 / 2)).sub (h 1)
  have hq := hy.const_add (11 / 468)
  have hne : (11 / 468 : ℝ) + (3 / 2 - w 0 - w 1) ≠ 0 := by rw [hw0, hw1]; norm_num
  have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt w hq
  have hN := (hinv.pow 2).const_mul (16384 / 819 * (11 / 468))
  have hin := hy.add ((h 2).mul (h 0))
  have j0 := ((hN.const_sub (-1)).sub ((h 3).mul hin)).sub
    (((h 3).mul (h 0)).mul ((h 2).const_add (-1)))
  have j1 := (hN.const_sub 8).add ((h 3).mul (h 0))
  obtain ⟨L0, f0, e0⟩ : ∃ L : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : Fin 4 → ℝ => phi ![z 2, z 3] (z 0) (z 1)) L w ∧
      ∀ v, L v = 12 * v 0 + 48 * v 1 - 324 / 7 * v 2 - 5 / 12 * v 3 := by
    refine ⟨_, ((((h 0).neg.add ((h 1).const_mul 8)).add ((hy.const_mul (16384 / 819)).mul
      hinv)).sub (((h 3).mul (h 0)).mul hin)).congr_of_eventuallyEq (.of_forall fun z => ?_),
      fun v => ?_⟩
    · simp [phi, div_eq_mul_inv]
    · simp [hw0, hw1, hw2, hw3]
      norm_num
      ring
  obtain ⟨L1, f1, e1⟩ : ∃ L : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : Fin 4 → ℝ => 6 - 3 * z 0 - 12 * z 1) L w ∧
      ∀ v, L v = -3 * v 0 - 12 * v 1 :=
    ⟨_, (((h 0).const_mul 3).const_sub 6).sub ((h 1).const_mul 12), fun v => by simp⟩
  obtain ⟨L2, f2, e2⟩ : ∃ L : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : Fin 4 → ℝ => (jac ![z 2, z 3] (z 0) (z 1)).trace) L w ∧
      ∀ v, L v = 873 / 28 * v 0 + 9 / 28 * v 1 - 648 / 7 * v 2 + 5 / 12 * v 3 := by
    refine ⟨_, (j0.add_const (-12)).congr_of_eventuallyEq (.of_forall fun z => ?_), fun v => ?_⟩
    · simp [jac, Matrix.trace_fin_two, div_eq_mul_inv]
    · simp [hw0, hw1, hw2, hw3]
      norm_num
      ring
  obtain ⟨L3, f3, e3⟩ : ∃ L : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : Fin 4 → ℝ => (jac ![z 2, z 3] (z 0) (z 1)).det) L w ∧
      ∀ v, L v = -(10449 / 28) * v 0 - 3969 / 28 * v 1 + 7776 / 7 * v 2 - 2 * v 3 := by
    refine ⟨_, ((j0.const_mul (-12)).add (j1.const_mul 3)).congr_of_eventuallyEq
      (.of_forall fun z => ?_), fun v => ?_⟩
    · simp [jac, Matrix.det_fin_two, div_eq_mul_inv]
      ring
    · simp [hw0, hw1, hw2, hw3]
      norm_num
      ring
  have hL : HasFDerivAt unfoldingMap (ContinuousLinearMap.pi ![L0, L1, L2, L3]) w := by
    have hc : Continuous fun z : Fin 4 → ℝ => 11 / 468 + (3 / 2 - z 0 - z 1) := by fun_prop
    have he : unfoldingMap =ᶠ[𝓝 w] fun z => ![phi ![z 2, z 3] (z 0) (z 1),
        6 - 3 * z 0 - 12 * z 1, (jac ![z 2, z 3] (z 0) (z 1)).trace,
        (jac ![z 2, z 3] (z 0) (z 1)).det] := by
      filter_upwards [(hc.tendsto w).eventually_ne hne] with z hz
      have hJ : jacobian ![z 2, z 3] ![z 0, z 1] = jac ![z 2, z 3] (z 0) (z 1) := by
        rw [jacobian_eq (by simpa using hz)]; simp
      simp only [unfoldingMap, hJ, vectorField_eq]
      simp
    refine HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_pi'.2 fun i => ?_) he
    fin_cases i
    · exact f0.congr_fderiv (by ext v; simp)
    · exact f1.congr_fderiv (by ext v; simp)
    · exact f2.congr_fderiv (by ext v; simp)
    · exact f3.congr_fderiv (by ext v; simp)
  refine ⟨hL.differentiableAt, ?_⟩
  rw [hL.fderiv]
  set L := ContinuousLinearMap.pi ![L0, L1, L2, L3] with hLdef
  have hinj : Function.Injective (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have g0 : L0 v = 0 := by simpa [hLdef] using congrFun hv 0
    have g1 : L1 v = 0 := by simpa [hLdef] using congrFun hv 1
    have g2 : L2 v = 0 := by simpa [hLdef] using congrFun hv 2
    have g3 : L3 v = 0 := by simpa [hLdef] using congrFun hv 3
    rw [e0] at g0
    rw [e1] at g1
    rw [e2] at g2
    rw [e3] at g3
    ext i
    fin_cases i <;> simp <;> linarith
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

private theorem generic_bif : GenericSubcriticalBT := by
  obtain ⟨h0, h1⟩ := bif_apply
  simp only [GenericSubcriticalBT, h0, h1]
  refine ⟨?_, smooth_field, fderiv_jordanField, quadratic20_zero, quadratic20_pos,
    quadratic11_pos, unfolding_regular⟩
  rw [← pt_bif]
  exact steady_pt (by norm_num) (by norm_num) coef_bif.1

/-- The cleared steady-state equation, a cubic polynomial in `u = x₂`. -/
private def QQ (p : Parameter) (u : ℝ) : ℝ :=
  (12 * u - 2 - p 1 * (2 - 4 * u) * (3 * u - 1 / 2 + p 0 * (2 - 4 * u))) * AA u
    + 16384 / 819 * (3 * u - 1 / 2)

private theorem QQ_eq (p : Parameter) {u : ℝ} (h : AA u ≠ 0) : QQ p u = gg p u * AA u := by
  have e : 11 / 468 + (3 / 2 - (2 - 4 * u) - u) = AA u := by unfold AA; ring
  unfold QQ gg phi
  rw [e]
  field_simp
  ring

/-- The leading coefficient of the cubic. -/
private def lc (p : Parameter) : ℝ := 12 * p 1 * (3 - 4 * p 0)

private theorem cubic_factor {L M N O a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : L * a ^ 3 + M * a ^ 2 + N * a + O = 0) (hb : L * b ^ 3 + M * b ^ 2 + N * b + O = 0)
    (hc : L * c ^ 3 + M * c ^ 2 + N * c + O = 0) (u : ℝ) :
    L * u ^ 3 + M * u ^ 2 + N * u + O = L * (u - a) * (u - b) * (u - c) := by
  have h1 : L * (a ^ 2 + a * b + b ^ 2) + M * (a + b) + N = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hab) (by linear_combination ha - hb)
  have h2 : L * (a ^ 2 + a * c + c ^ 2) + M * (a + c) + N = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hac) (by linear_combination ha - hc)
  have h3 : L * (a + b + c) + M = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hbc) (by linear_combination h1 - h2)
  have hM : M = -L * (a + b + c) := by linarith
  have hN : N = L * (a * b + b * c + c * a) := by
    rw [hM] at h1; linear_combination h1
  have hO : O = -L * a * b * c := by
    rw [hM, hN] at ha; linear_combination ha
  rw [hM, hN, hO]
  ring

/-- Three distinct roots of the cubic `QQ p` factor it (while `QQ_deriv` and `jac_det` give
`QQ'(u) = det(J) * AA(u) / 3` at a physical equilibrium). -/
private theorem QQ_factor {p : Parameter} {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : QQ p a = 0) (hb : QQ p b = 0) (hc : QQ p c = 0) (u : ℝ) :
    QQ p u = lc p * (u - a) * (u - b) * (u - c) := by
  obtain ⟨M, N, O, h⟩ : ∃ M N O : ℝ, ∀ u, QQ p u = lc p * u ^ 3 + M * u ^ 2 + N * u + O := by
    refine ⟨36 - 12 * p 1 * (3 / 4 - p 0) * 0 + (QQ p 1 + QQ p (-1) - 2 * QQ p 0) / 2 - 36,
      (QQ p 1 - QQ p (-1)) / 2 - lc p, QQ p 0, fun u => ?_⟩
    unfold QQ lc AA
    ring
  rw [h] at ha hb hc ⊢
  exact cubic_factor hab hac hbc ha hb hc u

private theorem QQ_deriv (p : Parameter) {u : ℝ} (hg : gg p u = 0) (h : AA u ≠ 0) :
    HasDerivAt (QQ p) (-(dt p u) * AA u / 3) u := by
  have hA : HasDerivAt AA 3 u := by
    have := (((hasDerivAt_id u).const_mul 3).sub_const (1 / 2)).const_add (11 / 468)
    rw [show AA = fun u => 11 / 468 + (3 * u - 1 / 2) from rfl]
    simpa using this
  have hX : HasDerivAt (fun u : ℝ => 2 - 4 * u) (-4) u := by
    simpa using ((hasDerivAt_id u).const_mul 4).const_sub 2
  have hY : HasDerivAt (fun u : ℝ => 3 * u - 1 / 2) 3 u := by
    simpa using ((hasDerivAt_id u).const_mul 3).sub_const (1 / 2)
  have hZ : HasDerivAt (fun u : ℝ => 12 * u - 2) 12 u := by
    simpa using ((hasDerivAt_id u).const_mul 12).sub_const 2
  have h1 := ((hZ.sub ((hX.const_mul (p 1)).mul (hY.add (hX.const_mul (p 0))))).mul hA).add
    (hY.const_mul (16384 / 819))
  refine h1.congr_deriv ?_
  have hg' : 3 * QQ p u / AA u = 0 := by rw [QQ_eq p h, hg]; simp
  have e : u = (AA u + 223 / 468) / 3 := by unfold AA; ring
  rw [← add_zero (-(dt p u) * AA u / 3), ← hg']
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  unfold dt mm QQ
  generalize AA u = Q at *
  subst e
  field_simp
  ring

/-- The parameters and positions close to the bifurcation at which all estimates hold. -/
private structure Good' (p : Parameter) : Prop where
  p0 : |p 0 - 1 / 6| < 1 / 1000000
  p1 : |p 1 - 324 / 7| < 1 / 1000000
  q1 : QQ p (1 / 5) < 0
  q2 : 0 < QQ p (41 / 200)
  q3 : 0 < QQ p (1 / 4 - 1 / 1000000)
  q4 : 0 < QQ p (1 / 4 + 1 / 1000000)

private theorem QQ_cont (u : ℝ) : Continuous fun p : Parameter => QQ p u := by
  unfold QQ; fun_prop

private theorem ev_good : ∀ᶠ p : Parameter in 𝓝 bifurcationParameter, Good' p := by
  obtain ⟨h0, h1⟩ := bif_apply
  have lo : ∀ {f : Parameter → ℝ} {c : ℝ}, Continuous f → f bifurcationParameter < c →
      ∀ᶠ p in 𝓝 bifurcationParameter, f p < c := fun hf h =>
    (hf.tendsto _).eventually (gt_mem_nhds h)
  have hi : ∀ {f : Parameter → ℝ} {c : ℝ}, Continuous f → c < f bifurcationParameter →
      ∀ᶠ p in 𝓝 bifurcationParameter, c < f p := fun hf h =>
    (hf.tendsto _).eventually (lt_mem_nhds h)
  have a1 := lo (f := fun p => |p 0 - 1 / 6|) (c := 1 / 1000000) (by fun_prop)
    (by simp only [h0]; norm_num)
  have a2 := lo (f := fun p => |p 1 - 324 / 7|) (c := 1 / 1000000) (by fun_prop)
    (by simp only [h1]; norm_num)
  have a3 := lo (QQ_cont (1 / 5)) (c := 0) (by simp only [QQ, h0, h1, AA]; norm_num)
  have a4 := hi (QQ_cont (41 / 200)) (c := 0) (by simp only [QQ, h0, h1, AA]; norm_num)
  have a5 := hi (QQ_cont (1 / 4 - 1 / 1000000)) (c := 0)
    (by simp only [QQ, h0, h1, AA]; norm_num)
  have a6 := hi (QQ_cont (1 / 4 + 1 / 1000000)) (c := 0)
    (by simp only [QQ, h0, h1, AA]; norm_num)
  filter_upwards [a1, a2, a3, a4, a5, a6] with p b1 b2 b3 b4 b5 b6 using
    ⟨b1, b2, b3, b4, b5, b6⟩

private theorem prod_bounds {p : Parameter} (h0 : |p 0 - 1 / 6| < 1 / 1000000)
    (h1 : |p 1 - 324 / 7| < 1 / 1000000) : |p 0 * p 1 - 54 / 7| < 1 / 20000 := by
  rw [abs_lt] at *
  constructor <;> nlinarith

private theorem AA_near {u : ℝ} (hu : |u - 1 / 4| ≤ 1 / 10000) :
    27 / 100 ≤ AA u ∧ AA u ≤ 28 / 100 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  unfold AA
  constructor <;> linarith

private theorem cc_near {u : ℝ} (hu : |u - 1 / 4| ≤ 1 / 10000) :
    229 / 10 ≤ cc u ∧ cc u ≤ 231 / 10 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have a1 : 2732 / 10000 ≤ AA u := by unfold AA; linarith
  have a2 : AA u ≤ 27381 / 100000 := by unfold AA; linarith
  have b1 : (2732 / 10000 : ℝ) ^ 3 ≤ AA u ^ 3 := pow_le_pow_left₀ (by norm_num) a1 3
  have b2 : AA u ^ 3 ≤ (27381 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) a2 3
  have b3 : 0 < AA u ^ 3 := by positivity
  unfold cc
  rw [le_div_iff₀ b3, div_le_iff₀ b3]
  norm_num at b1 b2 ⊢
  constructor <;> linarith

private theorem rng_near {p : Parameter} {u : ℝ} (h0 : |p 0 - 1 / 6| < 1 / 1000000)
    (h1 : |p 1 - 324 / 7| < 1 / 1000000) (hu : |u - 1 / 4| ≤ 1 / 10000) :
    Rng (al p u) (be p u) (ch p u) (cc u) (AA u) := by
  obtain ⟨a1, a2⟩ := AA_near hu
  obtain ⟨c1, c2⟩ := cc_near hu
  obtain ⟨k1, k2⟩ := abs_lt.1 (prod_bounds h0 h1)
  obtain ⟨p1, p2⟩ := abs_lt.1 h1
  constructor <;> first | linarith | (unfold al; linarith) | (unfold be; linarith) |
    (unfold ch; linarith)

private theorem lipschitz_near (p : Parameter) : ∃ K : NNReal, LipschitzOnWith K (vectorField p)
    (Metric.closedBall bifurcationState (1 / 100)) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    (ContDiffOn.locallyLipschitzOn (convex_closedBall _ _) fun x hx => ?_)
  refine (contDiffAt_vectorField ?_).contDiffWithinAt
  have h0 := (dist_le_pi_dist x bifurcationState 0).trans (Metric.mem_closedBall.1 hx)
  have h1 := (dist_le_pi_dist x bifurcationState 1).trans (Metric.mem_closedBall.1 hx)
  rw [Real.dist_eq, abs_le] at h0 h1
  simp [bifurcationState] at h0 h1
  apply ne_of_gt
  linarith [h0.2, h1.2]

private theorem state_close {x : State} {r : ℝ} (h : dist x bifurcationState < r) :
    |x 0 - 1| < r ∧ |x 1 - 1 / 4| < r := by
  have h0 := (dist_le_pi_dist x bifurcationState 0).trans_lt h
  have h1 := (dist_le_pi_dist x bifurcationState 1).trans_lt h
  rw [Real.dist_eq] at h0 h1
  simpa [bifurcationState] using And.intro h0 h1

/-- At the lowest point of a periodic orbit the cleared steady-state equation is negative. -/
private theorem exists_low {p : Parameter} {γ : ℝ → State} (hγ : PeriodicSolution p γ)
    (hr : ∀ t, dist (γ t) bifurcationState < 1 / 10000000) :
    ∃ u, |u - 1 / 4| < 1 / 10000000 ∧ gg p u < 0 ∧ ∀ t, u ≤ γ t 1 := by
  obtain ⟨hsol, -, ⟨P, hP, hper⟩, s₁, s₂, hne⟩ := hγ
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hsol t).continuousAt
  have hc1 : Continuous fun t => γ t 1 := (continuous_apply 1).comp hc
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hP.le)
    (hc1.continuousOn (s := Icc 0 P))
  have hmin' : ∀ t, γ t₀ 1 ≤ γ t 1 := fun t => by
    obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ hP t
    rw [he]
    exact hmin (Ico_subset_Icc_self hy)
  have hd : ∀ t, HasDerivAt (fun t => γ t 0) (phi p (γ t 0) (γ t 1)) t ∧
      HasDerivAt (fun t => γ t 1) (6 - 3 * γ t 0 - 12 * γ t 1) t := fun t => by
    have : HasDerivAt γ (vectorField p (γ t)) t := hsol t
    rw [vectorField_eq, hasDerivAt_pi] at this
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  have h0 : 6 - 3 * γ t₀ 0 - 12 * γ t₀ 1 = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (.of_forall hmin') (hd t₀).2
  have hx : γ t₀ 0 = 2 - 4 * γ t₀ 1 := by linarith
  refine ⟨γ t₀ 1, (state_close (hr t₀)).2, ?_, hmin'⟩
  have hval : phi p (γ t₀ 0) (γ t₀ 1) = gg p (γ t₀ 1) := by rw [gg, ← hx]
  by_contra! hge
  rcases hge.eq_or_lt with h | h
  · -- the orbit meets a steady state
    obtain ⟨K, hK⟩ := lipschitz_near p
    have hst : vectorField p (γ t₀) = 0 := steady_iff.2 ⟨by
      ext i
      fin_cases i
      · simpa [pt] using hx
      · simp [pt], h.symm⟩
    have hball : ∀ t, γ t ∈ Metric.closedBall bifurcationState (1 / 100) := fun t =>
      Metric.mem_closedBall.2 (by linarith [hr t])
    have := ODE_solution_unique_univ (v := fun _ => vectorField p) (f := γ) (g := fun _ => γ t₀)
      (s := fun _ => Metric.closedBall bifurcationState (1 / 100)) (t₀ := t₀) (fun _ => hK)
      (fun t => ⟨hsol t, hball t⟩)
      (fun t => ⟨by simpa [hst] using hasDerivAt_const t (γ t₀), hball t₀⟩) rfl
    exact hne (by rw [congrFun this s₁, congrFun this s₂])
  · -- otherwise the orbit continues below its lowest point
    have hs : HasDerivAt (fun t => -(6 - 3 * γ t 0 - 12 * γ t 1)) (3 * gg p (γ t₀ 1)) t₀ := by
      refine ((((hd t₀).1.const_mul 3).const_sub 6).sub ((hd t₀).2.const_mul 12)).neg.congr_deriv ?_
      rw [hval, h0]
      ring
    obtain ⟨δ, hδ, h1⟩ := pos_after hs (by linarith)
    have hanti : StrictAntiOn (fun t => γ t 1) (Icc t₀ (t₀ + δ / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc1.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hd t).2.deriv]
      have := h1 t ht.1 (by linarith [ht.2])
      rw [h0] at this
      linarith
    have := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by linarith : t₀ < t₀ + δ / 2)
    exact absurd (hmin' (t₀ + δ / 2)) (not_le.2 this)

private theorem QQ_continuous (p : Parameter) : Continuous (QQ p) := by
  unfold QQ AA; fun_prop

/-- Close to the bifurcation, a negative value of the cleared steady-state equation near `1 / 4`
gives three ordered steady states, and their determinants have alternating signs. -/
private theorem exists_three {p : Parameter} (G : Good' p) {u : ℝ} (hu : |u - 1 / 4| < 1 / 10000000)
    (hgu : gg p u < 0) : ∃ a b c : ℝ, c ∈ Icc (1 / 5) (41 / 200) ∧ a ∈ Ico (1 / 4 - 1 / 1000000) u ∧
      b ∈ Ioc u (1 / 4 + 1 / 1000000) ∧ gg p a = 0 ∧ gg p b = 0 ∧ gg p c = 0 ∧
      (∀ x, QQ p x = lc p * (x - a) * (x - b) * (x - c)) ∧ 0 < lc p ∧
      0 < dt p a ∧ dt p b < 0 ∧ dt p c < 0 := by
  obtain ⟨G0, G1, G2, G3, G4, G5⟩ := G
  obtain ⟨u1, u2⟩ := abs_lt.1 hu
  obtain ⟨p1, p2⟩ := abs_lt.1 G0
  obtain ⟨p3, p4⟩ := abs_lt.1 G1
  have hAu : 0 < AA u := by unfold AA; linarith
  have hQu : QQ p u < 0 := by rw [QQ_eq p hAu.ne']; exact mul_neg_of_neg_of_pos hgu hAu
  have ivt := fun x y (hxy : x ≤ y) => intermediate_value_Icc hxy (QQ_continuous p).continuousOn
  have ivt' := fun x y (hxy : x ≤ y) => intermediate_value_Icc' hxy (QQ_continuous p).continuousOn
  obtain ⟨c, hc, hQc⟩ := ivt (1 / 5) (41 / 200) (by norm_num) ⟨G2.le, G3.le⟩
  obtain ⟨a, ha, hQa⟩ := ivt' (1 / 4 - 1 / 1000000) u (by linarith) ⟨hQu.le, G4.le⟩
  obtain ⟨b, hb, hQb⟩ := ivt u (1 / 4 + 1 / 1000000) (by linarith) ⟨hQu.le, G5.le⟩
  have hau : a < u := lt_of_le_of_ne ha.2 fun h => by rw [h] at hQa; exact hQu.ne hQa
  have hub : u < b := lt_of_le_of_ne hb.1 fun h => by rw [← h] at hQb; exact hQu.ne hQb
  have hac : c < a := by linarith [hc.2, ha.1]
  have hf := QQ_factor (hau.trans hub).ne hac.ne' (hac.trans (hau.trans hub)).ne' hQa hQb hQc
  have hl : 0 < lc p := by unfold lc; exact mul_pos (by linarith) (by linarith)
  have hA : ∀ x, 1 / 6 < x → 0 < AA x := fun x hx => by unfold AA; linarith
  have hg : ∀ x, 1 / 6 < x → QQ p x = 0 → gg p x = 0 := fun x hx h => by
    rw [QQ_eq p (hA x hx).ne'] at h
    exact (mul_eq_zero.1 h).resolve_right (hA x hx).ne'
  have hder : ∀ x, HasDerivAt (QQ p) (lc p * ((x - b) * (x - c) + (x - a) * (x - c)
      + (x - a) * (x - b))) x := by
    intro x
    have h1 := (((((hasDerivAt_id x).sub_const a).const_mul (lc p)).mul
      ((hasDerivAt_id x).sub_const b)).mul ((hasDerivAt_id x).sub_const c))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · simp only [Pi.mul_apply, id]; ring
    · simp only [Pi.mul_apply, id]; exact hf y
  have hdt : ∀ x, 1 / 6 < x → QQ p x = 0 → -(dt p x) * AA x / 3 =
      lc p * ((x - b) * (x - c) + (x - a) * (x - c) + (x - a) * (x - b)) := fun x hx h =>
    (QQ_deriv p (hg x hx h) (hA x hx).ne').unique (hder x)
  have a6 : 1 / 6 < a := by linarith [ha.1]
  have b6 : 1 / 6 < b := by linarith [hb.1]
  have c6 : 1 / 6 < c := by linarith [hc.1]
  refine ⟨a, b, c, hc, ⟨ha.1, hau⟩, ⟨hub, hb.2⟩, hg a a6 hQa, hg b b6 hQb, hg c c6 hQc, hf, hl,
    ?_, ?_, ?_⟩
  · have h1 := hdt a a6 hQa
    have h2 := hA a a6
    have h3 : lc p * ((a - b) * (a - c)) < 0 :=
      mul_neg_of_pos_of_neg hl (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    by_contra! hle
    nlinarith [mul_nonneg (neg_nonneg.2 hle) h2.le]
  · have h1 := hdt b b6 hQb
    have h2 := hA b b6
    have h3 : 0 < lc p * ((b - a) * (b - c)) := mul_pos hl (mul_pos (by linarith) (by linarith))
    by_contra! hle
    nlinarith [mul_nonneg hle h2.le]
  · have h1 := hdt c c6 hQc
    have h2 := hA c c6
    have h3 : 0 < lc p * ((c - a) * (c - b)) :=
      mul_pos hl (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    by_contra! hle
    nlinarith [mul_nonneg hle h2.le]

private theorem tr_far {p : Parameter} (h0 : |p 0 - 1 / 6| < 1 / 1000000)
    (h1 : |p 1 - 324 / 7| < 1 / 1000000) {c : ℝ} (hc : c ∈ Icc (1 / 5 : ℝ) (41 / 200)) :
    tr p c < 0 := by
  obtain ⟨k1, k2⟩ := abs_lt.1 (prod_bounds h0 h1)
  obtain ⟨p3, p4⟩ := abs_lt.1 h1
  have h1 : 0 < AA c := by unfold AA; linarith [hc.1]
  have h2 : AA c ≤ 1386 / 10000 := by unfold AA; linarith [hc.2]
  have h3 : 24 ≤ mm c := by
    unfold mm
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold tr
  nlinarith [hc.1, hc.2, mul_nonneg (by linarith : 0 ≤ p 1) (by linarith [hc.1] : 0 ≤ c - 1 / 5),
    mul_nonneg (by linarith : 0 ≤ p 0 * p 1 - 7) (by linarith [hc.2] : 0 ≤ 41 / 200 - c)]

/-- The determinant and the trace are small close to the bifurcation. -/
private theorem small_near {p : Parameter} (h0 : |p 0 - 1 / 6| < 1 / 1000000)
    (h1 : |p 1 - 324 / 7| < 1 / 1000000) {b : ℝ} (hbn : |b - 1 / 4| ≤ 1 / 1000000) :
    |dt p b| ≤ 1 / 100 ∧ |tr p b| ≤ 1 / 10 := by
  obtain ⟨k1, k2⟩ := abs_lt.1 (prod_bounds h0 h1)
  obtain ⟨p1, p2⟩ := abs_lt.1 h0
  obtain ⟨p3, p4⟩ := abs_lt.1 h1
  obtain ⟨q1, q2⟩ := abs_le.1 hbn
  have hmb : |mm b - 44 / 7| ≤ 1 / 6000 := by
    have a1 : 2735012 / 10000000 ≤ AA b := by unfold AA; linarith
    have a2 : AA b ≤ 2735073 / 10000000 := by unfold AA; linarith
    have b1 : (2735012 / 10000000 : ℝ) ^ 2 ≤ AA b ^ 2 := pow_le_pow_left₀ (by norm_num) a1 2
    have b2 : AA b ^ 2 ≤ (2735073 / 10000000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
    have b3 : 0 < AA b ^ 2 := by positivity
    unfold mm
    rw [abs_le]
    norm_num at b1 b2 ⊢
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ b3]
      norm_num
      linarith
    · rw [div_le_iff₀ b3]
      linarith
  obtain ⟨m1, m2⟩ := abs_le.1 hmb
  have hkx : |p 1 * (b - 1 / 4)| ≤ 47 * (1 / 1000000) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < p 1)]
    exact mul_le_mul (by linarith) hbn (abs_nonneg _) (by norm_num)
  have hqx : |p 0 * p 1 * (b - 1 / 4)| ≤ 8 * (1 / 1000000) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < p 0 * p 1)]
    exact mul_le_mul (by linarith) hbn (abs_nonneg _) (by norm_num)
  obtain ⟨n1, n2⟩ := abs_le.1 hkx
  obtain ⟨n3, n4⟩ := abs_le.1 hqx
  have e1 : dt p b = -(3 * (12 + 3 * mm b - 2 * p 1 + 24 * (p 1 * (b - 1 / 4))
      + 8 * (p 0 * p 1) - 32 * (p 0 * p 1 * (b - 1 / 4)))) := by unfold dt; ring
  have e2 : tr p b = -13 - mm b + 3 / 4 * p 1 - 7 * (p 1 * (b - 1 / 4)) - 2 * (p 0 * p 1)
      + 8 * (p 0 * p 1 * (b - 1 / 4)) := by unfold tr; ring
  rw [e1, e2, abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Between saddle `a` and focus `b` (`a, c ≤ b - w < b`), the restoring coefficient is `≥ 0`. -/
private theorem force_sign {p : Parameter} {a b c w : ℝ} (h6 : 1 / 6 < b - w) (hgb : gg p b = 0)
    (hAb : AA b ≠ 0) (hf : QQ p (b - w) = lc p * (b - w - a) * (b - w - b) * (b - w - c))
    (hl : 0 < lc p) (h0 : 0 < w) (ha : a ≤ b - w) (hc : c ≤ b - w) :
    0 ≤ -(dt p b) - al p b * w + 81 * cc b * w ^ 2 / (AA b - 3 * w) := by
  have hA' : 0 < AA (b - w) := by unfold AA; linarith
  have eA : AA (b - w) = AA b - 3 * w := by unfold AA; ring
  have hQ' : QQ p (b - w) ≤ 0 := by
    rw [hf]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hl.le (by linarith)) (by linarith)) (by linarith)
  rw [QQ_eq p hA'.ne'] at hQ'
  have hg' : gg p (b - w) ≤ 0 := by
    by_contra! h
    nlinarith [mul_pos h hA']
  have hnf := phi_eq_nf (p := p) (u := b) (w := w) (z := 0) hAb (by
    rw [show 3 * w + 0 / 3 = 3 * w by ring, ← eA]; exact hA'.ne')
  have e1 : phi p (2 - 4 * b + 4 * w + 0 / 3) (b - w) = gg p (b - w) := by
    unfold gg; congr 1; ring
  have e2 : nf (dt p b) (tr p b) (al p b) (be p b) (ch p b) (cc b) (AA b) w 0 =
      -(w * (-(dt p b) - al p b * w + 81 * cc b * w ^ 2 / (AA b - 3 * w))) := by
    unfold nf
    rw [show AA b - (3 * w + 0 / 3) = AA b - 3 * w by ring]
    ring
  rw [e1, e2, hgb] at hnf
  have : 0 ≤ w * (-(dt p b) - al p b * w + 81 * cc b * w ^ 2 / (AA b - 3 * w)) := by linarith
  exact nonneg_of_mul_nonneg_right this h0

/-- A periodic orbit forces a negative trace at the focus. -/
private theorem tr_focus {p : Parameter} (h0 : |p 0 - 1 / 6| < 1 / 1000000)
    (h1 : |p 1 - 324 / 7| < 1 / 1000000) {γ : ℝ → State} (hγ : PeriodicSolution p γ)
    (hr : ∀ t, dist (γ t) bifurcationState < 1 / 10000000) {a b c u : ℝ}
    (hlow : ∀ t, u ≤ γ t 1) (hau : a < u) (hub : u < b) (hb : b ≤ 1 / 4 + 1 / 1000000)
    (hu : 1 / 4 - 1 / 1000000 < u) (hc : c ≤ 41 / 200) (hgb : gg p b = 0)
    (hf : ∀ x, QQ p x = lc p * (x - a) * (x - b) * (x - c)) (hl : 0 < lc p) (hdb : dt p b < 0) :
    tr p b < 0 := by
  have hbn : |b - 1 / 4| ≤ 1 / 1000000 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨d1, d2⟩ := small_near h0 h1 hbn
  by_contra! hT
  obtain ⟨hsol, -, ⟨P, hP, hper⟩, s₁, s₂, hne⟩ := hγ
  have hcl := fun t => state_close (hr t)
  have hAb : 0 < AA b := by unfold AA; linarith
  obtain ⟨w, z, he, hw, hwe, hze, hz⟩ := hasDerivAt_unchart hgb hAb.ne' (γ := γ) hsol
    fun t => by
      obtain ⟨h0, h1⟩ := hcl t
      rw [abs_lt] at h0 h1
      apply ne_of_gt
      linarith [h0.2, h1.2]
  have hbox : ∀ t, |w t| ≤ 1 / 10000 ∧ |z t| ≤ 1 / 10000 := fun t => by
    obtain ⟨h0, h1⟩ := hcl t
    rw [abs_lt] at h0 h1
    rw [hwe, hze, abs_le, abs_le]
    exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩,
      by linarith [h1.1, h0.1], by linarith [h1.2, h0.2]⟩
  have hR := rng_near h0 h1 (hbn.trans (by norm_num))
  have hz0 := no_cycle (d := -(dt p b)) (T := tr p b) hR (by linarith)
    (by linarith [(abs_le.1 d1).1]) hT (abs_le.1 d2).2 hw
    (by simpa only [neg_neg] using hz) hbox (fun t => ?_) hP
    (fun t => by rw [hwe, hwe, hper]) (fun t => by rw [hze, hze, hper])
  · have hwc : ∀ t, w t = w 0 := fun t =>
      is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt)
        (fun t => by rw [(hw t).deriv, hz0]) t 0
    exact hne (by rw [he, he, hwc s₁, hwc s₂, hz0, hz0])
  · rcases le_or_gt (w t) 0 with h0 | h0
    · exact Or.inl h0
    · have hwt := hwe t
      have hut := hlow t
      exact Or.inr (force_sign (by linarith) hgb hAb.ne' (hf _) hl h0 (by linarith) (by linarith))

private theorem physical_steady {p : Parameter} {x : State} (hx : x ∈ physical)
    (h : vectorField p x = 0) : x = pt (x 1) ∧ QQ p (x 1) = 0 := by
  obtain ⟨h1, h2⟩ := steady_iff.1 h
  have hx0 : x 0 = 2 - 4 * x 1 := by simpa [pt] using congrFun h1 0
  have hx1 : 1 / 6 < x 1 := by
    have := hx.2.2
    simp only [remaining, total] at this
    linarith
  have hA : 0 < AA (x 1) := by unfold AA; linarith
  exact ⟨h1, by rw [QQ_eq p hA.ne', h2, zero_mul]⟩

/-- The coexistence clause. -/
private theorem bistable_of_periodic {p : Parameter} (G : Good' p) {γ : ℝ → State}
    (hγ : PeriodicSolution p γ) (hr : ∀ t, dist (γ t) bifurcationState < 1 / 10000000) :
    BistableWithSaddle p := by
  obtain ⟨u, hu, hgu, hlow⟩ := exists_low hγ hr
  obtain ⟨a, b, c, hc, ha, hb, hga, hgb, hgc, hf, hl, hda, hdb, hdc⟩ := exists_three G hu hgu
  obtain ⟨u1, u2⟩ := abs_lt.1 hu
  have hau := ha.2
  have hub := hb.1
  have hac : c < a := by linarith [hc.2, ha.1]
  have hbc : c < b := hac.trans (hau.trans hub)
  have htb := tr_focus G.p0 G.p1 hγ hr hlow hau hub hb.2 (by linarith) hc.2 hgb hf hl hdb
  have htc := tr_far G.p0 G.p1 hc
  have hpt : ∀ {x y : ℝ}, x ≠ y → pt x ≠ pt y := fun h he => h (by simpa [pt] using congrFun he 1)
  have a6 : 1 / 6 < a := by linarith [ha.1]
  have b6 : 1 / 6 < b := by linarith
  have c6 : 1 / 6 < c := by linarith [hc.1]
  have a2 : a < 1 / 2 := by linarith
  have b2 : b < 1 / 2 := by linarith [hb.2]
  have c2 : c < 1 / 2 := by linarith [hc.2]
  refine ⟨pt b, pt c, pt a, hpt hbc.ne', hpt (hau.trans hub).ne', hpt hac.ne,
    stable_pt b6 b2 hgb htb hdb, stable_pt c6 c2 hgc htc hdc, saddle_pt a6 a2 hga hda,
    fun x hx => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h1, hq⟩ := physical_steady hx h
    rw [hf] at hq
    rcases mul_eq_zero.1 hq with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · right; right
        rw [h1, sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hl.ne')]
      · left; rw [h1, sub_eq_zero.1 h4]
    · right; left; rw [h1, sub_eq_zero.1 h3]
  · rintro (rfl | rfl | rfl)
    · exact (steady_pt b6 b2 hgb).2
    · exact (steady_pt c6 c2 hgc).2
    · exact (steady_pt a6 a2 hga).2

/-- The part of the first component of the field, on the line where the second one vanishes, that
does not depend on the parameters. -/
private def SS (u : ℝ) : ℝ := 12 * u - 2 + 16384 / 819 * (3 * u - 1 / 2) / AA u

/-- The value of `k₃` at the parameter `pp u D`. -/
private def kk (u D : ℝ) : ℝ := D / 12 + 3 + 3 / 4 * mm u + 2 * (SS u / (2 - 4 * u))

/-- Value of `δ k₃` at `pp u D` on the regular chart (`kk u D ≠ 0`, see `pp_apply`). -/
private def qk (u D : ℝ) : ℝ := (SS u / (2 - 4 * u) - kk u D * (3 * u - 1 / 2)) / (2 - 4 * u)

/-- Parameter `pp u D` giving steady state `x₂ = u` of det `-D` on the regular chart (`gg_pp`). -/
private def pp (u D : ℝ) : Parameter := ![qk u D / kk u D, kk u D]

/-- Formula `TT u D`: Jacobian trace at `pt u` for `pp u D` on the regular chart (`tr_pp`). -/
private def TT (u D : ℝ) : ℝ :=
  3 * u - 19 / 2 + 8192 / 819 - 3 / 4 * (16384 / 819 * (11 / 468)) / AA u
    + 16384 / 819 * (11 / 468) * (11 / 468) / 4 / AA u ^ 2 + (3 / 2 - u) * D / 12

private theorem pp_apply {u D : ℝ} (hk : kk u D ≠ 0) :
    pp u D 1 = kk u D ∧ pp u D 0 * pp u D 1 = qk u D := by
  constructor
  · simp [pp]
  · simp [pp, hk]

private theorem qk_mul {u : ℝ} (D : ℝ) (hu : 2 - 4 * u ≠ 0) :
    qk u D * (2 - 4 * u) = SS u / (2 - 4 * u) - kk u D * (3 * u - 1 / 2) :=
  div_mul_cancel₀ _ hu

private theorem gg_pp {u D : ℝ} (hu : 2 - 4 * u ≠ 0) (hk : kk u D ≠ 0) : gg (pp u D) u = 0 := by
  obtain ⟨h1, h2⟩ := pp_apply hk
  have e : 11 / 468 + (3 / 2 - (2 - 4 * u) - u) = AA u := by unfold AA; ring
  have e1 : gg (pp u D) u = SS u - (2 - 4 * u) * (pp u D 1 * (3 * u - 1 / 2)
      + pp u D 0 * pp u D 1 * (2 - 4 * u)) := by
    unfold gg phi SS
    rw [e]
    ring
  have e3 : (2 - 4 * u) * (SS u / (2 - 4 * u)) = SS u := by field_simp
  rw [e1, h2, h1, qk_mul D hu]
  linear_combination -e3

private theorem dt_pp {u D : ℝ} (hu : 2 - 4 * u ≠ 0) (hk : kk u D ≠ 0) : dt (pp u D) u = D := by
  obtain ⟨h1, h2⟩ := pp_apply hk
  have e4 : kk u D = D / 12 + 3 + 3 / 4 * mm u + 2 * (SS u / (2 - 4 * u)) := rfl
  rw [dt, h2, h1]
  linear_combination -24 * qk_mul D hu + 12 * e4

private theorem tr_pp {u D : ℝ} (hA : AA u ≠ 0) (hu : 2 - 4 * u ≠ 0) (hk : kk u D ≠ 0) :
    tr (pp u D) u = TT u D := by
  obtain ⟨h1, h2⟩ := pp_apply hk
  have e4 : kk u D = D / 12 + 3 + 3 / 4 * mm u + 2 * (SS u / (2 - 4 * u)) := rfl
  have e3 : (2 - 4 * u) * (SS u / (2 - 4 * u)) = SS u := by field_simp
  have h : (3 / 2 - u) * (D / 12 + 3 + 3 / 4 * mm u) - 13 - mm u + SS u / 2 = TT u D := by
    have e : u = (AA u + 223 / 468) / 3 := by unfold AA; ring
    unfold TT mm SS
    generalize AA u = Q at *
    subst e
    field_simp
    ring
  rw [tr, h2, h1]
  linear_combination h - 2 * qk_mul D hu + (3 / 2 - u) * e4 + 1 / 2 * e3

/-- Continuous extension of the secant slope of `TT · 0` between `1 / 4` and `u` (in `TT_eq`,
matching the equilibrium trace secant on the regular chart when `u ≠ 1 / 4`, `AA u ≠ 0`). -/
private def RR (u : ℝ) : ℝ :=
  (3 * AA u ^ 2 + 9 / 4 * (16384 / 819 * (11 / 468)) * (117 / 32) * AA u
    - 3 / 4 * (16384 / 819 * (11 / 468) * (11 / 468)) * (117 / 32) ^ 2 * (AA u + 32 / 117))
      / AA u ^ 2

private theorem TT_eq {u : ℝ} (D : ℝ) (hA : AA u ≠ 0) :
    TT u D = (u - 1 / 4) * RR u + (3 / 2 - u) * D / 12 := by
  have e : u = (AA u + 223 / 468) / 3 := by unfold AA; ring
  unfold TT RR
  generalize AA u = Q at *
  subst e
  field_simp
  ring

private theorem RR_bounds {u : ℝ} (hu : |u - 1 / 4| ≤ 1 / 1000) : 16 ≤ RR u ∧ RR u ≤ 17 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have a1 : 2705 / 10000 ≤ AA u := by unfold AA; linarith
  have a2 : AA u ≤ 2766 / 10000 := by unfold AA; linarith
  unfold RR
  generalize AA u = Q at *
  have hQ : 0 < Q ^ 2 := by positivity
  rw [le_div_iff₀ hQ, div_le_iff₀ hQ]
  norm_num
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]

private theorem AA_continuous : Continuous AA := by unfold AA; fun_prop

private theorem TT_continuousOn (D : ℝ) : ContinuousOn (fun u => TT u D) (Ioi (1 / 6)) := by
  intro u hu
  have hA : AA u ≠ 0 := by
    have := mem_Ioi.1 hu
    unfold AA
    apply ne_of_gt
    linarith
  have hc := AA_continuous.continuousAt (x := u)
  have h1 : Continuous fun u : ℝ => 3 * u - 19 / 2 + 8192 / 819 := by fun_prop
  have h2 : Continuous fun u : ℝ => (3 / 2 - u) * D / 12 := by fun_prop
  exact (((h1.continuousAt.sub (continuousAt_const.div hc hA)).add
    (continuousAt_const.div (hc.pow 2) (pow_ne_zero 2 hA))).add
    h2.continuousAt).continuousWithinAt

private theorem pp_bif : pp (1 / 4) 0 = bifurcationParameter := by
  have hS : SS (1 / 4) = 135 / 7 := by rw [SS, AA_bif]; norm_num
  have hk : kk (1 / 4) 0 = 324 / 7 := by rw [kk, hS, mm_bif]; norm_num
  have hq : qk (1 / 4) 0 = 54 / 7 := by rw [qk, hk, hS]; norm_num
  rw [pp, hk, hq, bifurcationParameter]
  norm_num

private theorem kk_continuousAt :
    ContinuousAt (fun x : ℝ × ℝ => SS x.1 / (2 - 4 * x.1)) (1 / 4, 0) ∧
    ContinuousAt (fun x : ℝ × ℝ => kk x.1 x.2) (1 / 4, 0) := by
  have hA : AA (1 / 4) ≠ 0 := by rw [AA_bif]; norm_num
  have hc : ContinuousAt (fun x : ℝ × ℝ => AA x.1) (1 / 4, 0) :=
    (AA_continuous.comp continuous_fst).continuousAt
  have h1 : Continuous fun x : ℝ × ℝ => 12 * x.1 - 2 := by fun_prop
  have h2 : Continuous fun x : ℝ × ℝ => 16384 / 819 * (3 * x.1 - 1 / 2) := by fun_prop
  have h3 : Continuous fun x : ℝ × ℝ => 2 - 4 * x.1 := by fun_prop
  have h4 : Continuous fun x : ℝ × ℝ => x.2 / 12 + 3 := by fun_prop
  have hv := (h1.continuousAt.add (h2.continuousAt.div hc hA)).div h3.continuousAt
    (by norm_num : (2 : ℝ) - 4 * (1 / 4 : ℝ) ≠ 0)
  have hm : ContinuousAt (fun x : ℝ × ℝ => mm x.1) (1 / 4, 0) :=
    continuousAt_const.div (hc.pow 2) (pow_ne_zero 2 hA)
  exact ⟨hv, (h4.continuousAt.add (continuousAt_const.mul hm)).add (continuousAt_const.mul hv)⟩

private theorem kk_bif : kk (1 / 4) 0 = 324 / 7 := by
  have := congrFun pp_bif 1
  simpa [pp, bifurcationParameter] using this

private theorem pp_continuousAt : ContinuousAt (fun x : ℝ × ℝ => pp x.1 x.2) (1 / 4, 0) := by
  obtain ⟨hv, hk⟩ := kk_continuousAt
  have hk0 : kk ((1 / 4, 0) : ℝ × ℝ).1 ((1 / 4, 0) : ℝ × ℝ).2 ≠ 0 := by
    simp only [kk_bif]; norm_num
  have h1 : Continuous fun x : ℝ × ℝ => 3 * x.1 - 1 / 2 := by fun_prop
  have h3 : Continuous fun x : ℝ × ℝ => 2 - 4 * x.1 := by fun_prop
  have hq : ContinuousAt (fun x : ℝ × ℝ => qk x.1 x.2) (1 / 4, 0) :=
    (hv.sub (hk.mul h1.continuousAt)).div h3.continuousAt
      (by norm_num : (2 : ℝ) - 4 * (1 / 4 : ℝ) ≠ 0)
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact hq.div hk hk0
  · exact hk

/-- The parameters `pp u D` close to the bifurcation. -/
private theorem exists_radius {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ρ ≤ 1 / 10000 ∧
    ∀ u D, |u - 1 / 4| < ρ → |D| < ρ → 0 < kk u D ∧ Good' (pp u D) ∧
      dist (pp u D) bifurcationParameter < η ∧ |al (pp u D) u - 37827 / 56| < 1 / 10 := by
  have hpp := pp_continuousAt
  have e1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (1 / 4, 0), 0 < kk x.1 x.2 :=
    kk_continuousAt.2.eventually (lt_mem_nhds (by simp only [kk_bif]; norm_num))
  have hev : ∀ {P : Parameter → Prop}, (∀ᶠ p in 𝓝 bifurcationParameter, P p) →
      ∀ᶠ x : ℝ × ℝ in 𝓝 (1 / 4, 0), P (pp x.1 x.2) := fun h => by
    have := hpp.tendsto
    simp only [pp_bif] at this
    exact this.eventually h
  have e2 := hev ev_good
  have e3 := hev (Metric.ball_mem_nhds bifurcationParameter hη)
  have hc : ContinuousAt (fun x : ℝ × ℝ => al (pp x.1 x.2) x.1) (1 / 4, 0) := by
    have hA : AA (1 / 4) ≠ 0 := by rw [AA_bif]; norm_num
    have h0 := continuousAt_pi.1 hpp 0
    have h1 := continuousAt_pi.1 hpp 1
    have h2 : ContinuousAt (fun x : ℝ × ℝ => cc x.1) (1 / 4, 0) := continuousAt_const.div
      (((AA_continuous.comp continuous_fst).continuousAt (x := ((1 / 4, 0) : ℝ × ℝ))).pow 3)
      (pow_ne_zero 3 hA)
    exact continuousAt_const.mul (((continuousAt_const.mul h2).add (continuousAt_const.mul h1)).sub
      (continuousAt_const.mul (h0.mul h1)))
  have e4 := hc.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 10))
  simp only [pp_bif, coef_bif.2.2.2.1] at e4
  obtain ⟨ρ, hρ, H⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨min ρ (1 / 10000), by positivity, min_le_right _ _, fun u D hu hD => ?_⟩
  have := H (y := (u, D)) (by
    rw [Prod.dist_eq]
    exact max_lt (hu.trans_le (min_le_left _ _)) (by
      simpa [Real.dist_eq] using hD.trans_le (min_le_left _ _)))
  exact ⟨this.1, this.2.1, this.2.2.1, by simpa [Real.dist_eq] using this.2.2.2⟩

private theorem chart_dist (u w z w' z' : ℝ) :
    dist (chart u w z) (chart u w' z') ≤ 4 * |w - w'| + |z - z'| := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq]
  have h1 := abs_nonneg (w - w')
  have h2 := abs_nonneg (z - z')
  fin_cases i
  · have e : chart u w z 0 - chart u w' z' 0 = 4 * (w - w') + (z - z') / 3 := by
      simp [chart]; ring
    change |chart u w z 0 - chart u w' z' 0| ≤ _
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  · have e : chart u w z 1 - chart u w' z' 1 = -(w - w') := by
      simp [chart]
    change |chart u w z 1 - chart u w' z' 1| ≤ _
    rw [e, abs_neg]
    linarith

private theorem chart_near {u w z r : ℝ} (hu : |u - 1 / 4| ≤ r) (hw : |w| ≤ r) (hz : |z| ≤ r) :
    dist (chart u w z) bifurcationState ≤ 9 * r := by
  have hr := (abs_nonneg _).trans hu
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq, abs_le]
  fin_cases i
  · simp only [chart, bifurcationState]
    simp
    constructor <;> linarith
  · simp only [chart, bifurcationState]
    simp
    constructor <;> linarith

private theorem physical_near {x : State} (h : dist x bifurcationState < 1 / 100) :
    x ∈ physical := by
  obtain ⟨h0, h1⟩ := state_close h
  rw [abs_lt] at h0 h1
  refine ⟨by linarith [h0.1], by linarith [h1.1], ?_⟩
  simp only [remaining, total]
  linarith [h0.2, h1.2]

private theorem chart_continuous (u : ℝ) : Continuous fun p : ℝ × ℝ => chart u p.1 p.2 := by
  unfold chart
  fun_prop

private theorem chart_injective {u w z w' z' : ℝ} (h : chart u w z = chart u w' z') :
    w = w' ∧ z = z' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [chart] at h0 h1
  constructor <;> linarith

/-- At the bifurcation parameter, a steady state close to `1 / 4` has a singular Jacobian. -/
private theorem ne_bif {p : Parameter} {u : ℝ} (hu : |u - 1 / 4| ≤ 1 / 1000) (hg : gg p u = 0)
    (hd : dt p u ≠ 0) : p ≠ bifurcationParameter := by
  rintro rfl
  obtain ⟨h0, h1⟩ := bif_apply
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hA : 0 < AA u := by unfold AA; linarith
  have h := QQ_eq bifurcationParameter hA.ne'
  have e : QQ bifurcationParameter u = 1296 * (u - 1 / 4) ^ 2 * (u - 995 / 4914) := by
    unfold QQ AA
    rw [h0, h1]
    ring
  rw [hg, zero_mul, e] at h
  have h2 : u - 995 / 4914 ≠ 0 := by apply ne_of_gt; linarith
  have h3 : u - 1 / 4 = 0 := by simpa [h2] using h
  rw [sub_eq_zero.1 h3] at hd
  exact hd coef_bif.2.2.1

/-- Close to the bifurcation there are positions at which the trace is negative and small. -/
private theorem exists_position {d v : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 1000) (hv : 0 < v)
    (hv' : v ≤ d / 10) : ∃ u, |u - 1 / 4| ≤ d / 10 ∧ TT u (-d) = -v := by
  have hA : ∀ u : ℝ, 1 / 6 < u → AA u ≠ 0 := fun u hu => by
    unfold AA
    apply ne_of_gt
    linarith
  have h1 : TT (1 / 4) (-d) ≤ -v := by rw [TT_eq _ (hA _ (by norm_num))]; linarith
  have h2 : -v ≤ TT (1 / 4 + d / 10) (-d) := by
    rw [TT_eq _ (hA _ (by linarith))]
    have := (RR_bounds (u := 1 / 4 + d / 10) (by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)).1
    nlinarith
  obtain ⟨u, hu, hT⟩ := intermediate_value_Icc (by linarith : (1 / 4 : ℝ) ≤ 1 / 4 + d / 10)
    ((TT_continuousOn (-d)).mono fun x hx => mem_Ioi.2 (by linarith [hx.1])) ⟨h1, h2⟩
  exact ⟨u, abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, hT⟩

/-- An orbit that approaches a periodic orbit backward in time and does not lie on it makes the
periodic orbit unstable. -/
private theorem unstable_of_backward {p : Parameter} {γ η : ℝ → State} {P t₁ : ℝ} (hP : 0 < P)
    (hc : Continuous γ) (hper : Periodic γ P) (hη : ∀ t, HasDerivAt η (vectorField p (η t)) t)
    (hph : ∀ t, η t ∈ physical) (happ : ∀ ε > 0, ∃ s ≥ 0, dist (η (-s)) (γ 0) < ε)
    (ht₁ : 0 ≤ t₁) (hoff : ∀ t, η t₁ ≠ γ t) : UnstableOrbit p γ := by
  have hcl : IsClosed (range γ) := by
    rw [← hper.image_Icc hP 0]
    exact (isCompact_Icc.image hc).isClosed
  have hpos : 0 < Metric.infDist (η t₁) (range γ) :=
    (hcl.notMem_iff_infDist_pos (range_nonempty γ)).1 fun ⟨t, ht⟩ => hoff t ht.symm
  refine ⟨_, hpos, fun r hr => ?_⟩
  obtain ⟨s, hs, h⟩ := happ r hr
  refine ⟨fun t => η (t + -s), s + t₁, by positivity, ⟨fun t _ => ?_, fun t _ => hph _⟩, ?_, ?_⟩
  · exact ((hη (t + -s)).comp_add_const t (-s)).hasDerivWithinAt
  · change Metric.infDist (η (0 + -s)) (range γ) < r
    rw [zero_add]
    exact (Metric.infDist_le_dist_of_mem (mem_range_self 0)).trans_lt h
  · change _ ≤ Metric.infDist (η (s + t₁ + -s)) (range γ)
    rw [show s + t₁ + -s = t₁ by ring]

/-- Unstable periodic orbits exist arbitrarily close to the bifurcation. -/
private theorem exists_unstable_cycle {ε : ℝ} (hε : 0 < ε) : ∃ p : Parameter, ∃ γ : ℝ → State,
    Admissible p ∧ 0 < dist p bifurcationParameter ∧ dist p bifurcationParameter < ε ∧
      PeriodicSolution p γ ∧ UnstableOrbit p γ ∧ ∀ t, dist (γ t) bifurcationState < ε := by
  obtain ⟨ρ, hρ, hρ', H⟩ := exists_radius hε
  obtain ⟨d, hd, hdρ, hdε, hd'⟩ : ∃ d > 0, d < ρ ∧ d < ε ∧ d ≤ 1 / 1000 :=
    ⟨min (ρ / 2) (min (ε / 2) (1 / 1000)), by positivity,
      (min_le_left _ _).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set r := d / 2000 with hr
  have hrpos : 0 < r := by positivity
  obtain ⟨u, hu, hT⟩ := exists_position (v := r ^ 2 / 2) hd hd' (by positivity)
    (by rw [hr]; nlinarith)
  obtain ⟨hk, G, hdist, -⟩ := H u (-d) (by linarith) (by rwa [abs_neg, abs_of_pos hd])
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have h2u : 2 - 4 * u ≠ 0 := by apply ne_of_gt; linarith
  have hA : 0 < AA u := by unfold AA; linarith
  have hg := gg_pp h2u hk.ne'
  have hdt := dt_pp h2u hk.ne'
  have htr := tr_pp hA.ne' h2u hk.ne'
  have R := rng_near G.p0 G.p1 (u := u) (by linarith)
  obtain ⟨w, z, w₁, z₁, hw, hz, hw₁, hz₁, hb, hb₁, ⟨P, hP, hwP, hzP⟩, ⟨t₀, ht₀⟩, happ, t₁, ht₁,
    hoff⟩ := exists_cycle (T := TT u (-d)) R hd hd' hrpos le_rfl
      (by rw [hT, neg_lt_zero]; positivity)
      (by rw [hT, neg_lt_neg_iff]; exact half_lt_self (by positivity))
  have hden : ∀ w z, |w| ≤ r → |z| ≤ r → AA u - (3 * w + z / 3) ≠ 0 := by
    intro w z h1 h2
    have h3 := R.A₁
    apply ne_of_gt
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  have hsol : ∀ t, HasDerivAt (fun t => chart u (w t) (z t))
      (vectorField (pp u (-d)) (chart u (w t) (z t))) t := fun t =>
    hasDerivAt_chart hg hA.ne' (hden _ _ (hb t).1 (hb t).2) (hw t)
      (by rw [hdt, htr]; exact hz t)
  have hsol₁ : ∀ t, HasDerivAt (fun t => chart u (w₁ t) (z₁ t))
      (vectorField (pp u (-d)) (chart u (w₁ t) (z₁ t))) t := fun t =>
    hasDerivAt_chart hg hA.ne' (hden _ _ (hb₁ t).1 (hb₁ t).2) (hw₁ t)
      (by rw [hdt, htr]; exact hz₁ t)
  have hnear : ∀ w z, |w| ≤ r → |z| ≤ r → dist (chart u w z) bifurcationState < d := by
    intro w z h1 h2
    have := chart_near (r := d / 10) hu (h1.trans (by linarith)) (h2.trans (by linarith))
    linarith
  have hphys : ∀ w z, |w| ≤ r → |z| ≤ r → chart u w z ∈ physical := fun w z h1 h2 =>
    physical_near ((hnear w z h1 h2).trans_le (by linarith))
  have hper : Periodic (fun t => chart u (w t) (z t)) P := fun t => by
    simp only [hwP t, hzP t]
  refine ⟨pp u (-d), fun t => chart u (w t) (z t), ⟨?_, ?_⟩,
    dist_pos.2 (ne_bif (by linarith) hg (by rw [hdt]; linarith)), hdist,
    ⟨hsol, fun t => hphys _ _ (hb t).1 (hb t).2, ⟨P, hP, hper⟩, ?_⟩, ?_, fun t => ?_⟩
  · linarith [(abs_lt.1 G.p0).1]
  · linarith [(abs_lt.1 G.p1).1]
  · by_contra! hc
    have hwc : ∀ t, w t = w 0 := fun t => (chart_injective (hc t 0)).1
    exact ht₀ ((hw t₀).unique
      ((hasDerivAt_const t₀ (w 0)).congr_of_eventuallyEq (.of_forall hwc)))
  · refine unstable_of_backward (η := fun t => chart u (w₁ t) (z₁ t)) hP
      (continuous_iff_continuousAt.2 fun t => (hsol t).continuousAt) hper hsol₁
      (fun t => hphys _ _ (hb₁ t).1 (hb₁ t).2) (fun e he => ?_) ht₁
      fun t h => hoff t (chart_injective h)
    obtain ⟨s, hs, h1, h2⟩ := happ (e / 5) (by positivity)
    exact ⟨s, hs, (chart_dist _ _ _ _ _).trans_lt (by linarith)⟩
  · exact (hnear _ _ (hb t).1 (hb t).2).trans hdε

/-- The normal form in the scaled variables `w = 2 ε² x / 1351`, `z = 2 ε³ y / 1351`, where
`1351 / 2` approximates the coefficient `α` at the bifurcation. -/
private def sc (ε T α β χ c A x y : ℝ) : ℝ :=
  1351 / 2 / ε ^ 4 * nf (ε ^ 2) T α β χ c A (2 / 1351 * ε ^ 2 * x) (2 / 1351 * ε ^ 3 * y)

private theorem sc_box {ε x : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10000) (hx : |x| ≤ 2) :
    |2 / 1351 * ε ^ 2 * x| ≤ 1 / 10000 ∧ |2 / 1351 * ε ^ 3 * x| ≤ 1 / 10000 := by
  have h2 : ε ^ 2 ≤ 1 / 10000 := by nlinarith
  have h3 : ε ^ 3 ≤ 1 / 10000 := by
    rw [pow_succ]
    nlinarith [sq_nonneg ε]
  constructor
  · rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul h2 hx (abs_nonneg x) (by norm_num)
    linarith
  · rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul h3 hx (abs_nonneg x) (by norm_num)
    linarith

private theorem den_ne {α β χ c A w z : ℝ} (R : Rng α β χ c A) (hw : |w| ≤ 1 / 10000)
    (hz : |z| ≤ 1 / 10000) : A - (3 * w + z / 3) ≠ 0 ∧ 1 / 5 ≤ A - 3 * w := by
  have hA := R.A₁
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  exact ⟨by apply ne_of_gt; linarith, by linarith⟩

private theorem sc_diff {ε T α β χ c A x y : ℝ} (R : Rng α β χ c A) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10000) (hx : |x| ≤ 2) (hy : |y| ≤ 2) : ∃ r, |r| ≤ 1 / 100 ∧
      sc ε T α β χ c A x y - sc ε T α β χ c A x 0 =
        ε * y * (T / ε ^ 2 + 2 / 1351 * β * x + r) := by
  obtain ⟨b1, -⟩ := sc_box hε hε' hx
  obtain ⟨-, b2⟩ := sc_box hε hε' hy
  have hN := Nn_abs R b1 b2
  obtain ⟨n1, n2⟩ := den_ne R b1 b2
  obtain ⟨n3, -⟩ := den_ne (z := 0) R b1 (by norm_num)
  have n4 : A - 3 * (2 / 1351 * ε ^ 2 * x) ≠ 0 := by linarith
  refine ⟨ε * (2 / 1351) * χ * y - Nn c A (2 / 1351 * ε ^ 2 * x) (2 / 1351 * ε ^ 3 * y) / ε ^ 2,
    ?_, ?_⟩
  · have h1 : |ε * (2 / 1351) * χ * y| ≤ 1 / 200 := by
      have := R.χ₁
      rw [abs_mul, abs_of_pos (by positivity)]
      have h3 : ε * χ ≤ 1 / 10000 * 8 := mul_le_mul hε' R.χ₂ (by linarith) (by norm_num)
      have h4 := mul_le_mul h3 hy (abs_nonneg y) (by norm_num)
      linarith
    have h2 : |Nn c A (2 / 1351 * ε ^ 2 * x) (2 / 1351 * ε ^ 3 * y) / ε ^ 2| ≤ 1 / 200 := by
      have e2 : ε ^ 2 ≤ 1 / 1000 := by nlinarith
      have x2 : x ^ 2 ≤ 4 := by nlinarith [abs_nonneg x, sq_abs x]
      have y2 : y ^ 2 ≤ 4 := by nlinarith [abs_nonneg y, sq_abs y]
      have h3 : ε ^ 2 * x ^ 2 ≤ 1 / 1000 * 4 := mul_le_mul e2 x2 (sq_nonneg x) (by norm_num)
      have h4 : ε ^ 2 * y ^ 2 ≤ 1 / 1000 * 4 := mul_le_mul e2 y2 (sq_nonneg y) (by norm_num)
      have h5 : ε ^ 2 * (ε ^ 2 * y ^ 2) ≤ 1 / 1000 * (1 / 1000 * 4) :=
        mul_le_mul e2 h4 (by positivity) (by norm_num)
      rw [abs_div, abs_of_pos (by positivity : 0 < ε ^ 2), div_le_iff₀ (by positivity)]
      refine hN.trans ?_
      have e : 9200 * ((2 / 1351 * ε ^ 2 * x) ^ 2 + (2 / 1351 * ε ^ 3 * y) ^ 2) =
          36800 / 1825201 * (ε ^ 2 * x ^ 2 + ε ^ 2 * (ε ^ 2 * y ^ 2)) * ε ^ 2 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    exact (abs_sub _ _).trans (by linarith)
  · simp only [sc, mul_zero]
    rw [nf_split n1 n4, nf_split n3 n4]
    generalize Nn c A (2 / 1351 * ε ^ 2 * x) (2 / 1351 * ε ^ 3 * y) = N
    generalize 81 * c * (2 / 1351 * ε ^ 2 * x) ^ 3 / (A - 3 * (2 / 1351 * ε ^ 2 * x)) = M
    field_simp
    ring

private theorem sc_zero_near {ε T α β χ c A x : ℝ} (R : Rng α β χ c A) (hα : |α - 1351 / 2| ≤ 1 / 8)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10000) (hx : |x| ≤ 2) :
    |sc ε T α β χ c A x 0 - (x + x ^ 2)| ≤ 1 / 1000 * |x| := by
  obtain ⟨b1, -⟩ := sc_box hε hε' hx
  obtain ⟨n3, n2⟩ := den_ne (z := 0) R b1 (by norm_num)
  have n4 : A - 3 * (2 / 1351 * ε ^ 2 * x) ≠ 0 := by linarith
  have e : sc ε T α β χ c A x 0 - (x + x ^ 2) = x * (2 / 1351 * (α - 1351 / 2) * x
      - 324 / 1825201 * (c * (ε ^ 2 * x ^ 2)) / (A - 3 * (2 / 1351 * ε ^ 2 * x))) := by
    simp only [sc, mul_zero]
    rw [nf_split n3 n4]
    generalize A - 3 * (2 / 1351 * ε ^ 2 * x) = Q at *
    field_simp
    ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
  have h1 : |2 / 1351 * (α - 1351 / 2) * x| ≤ 1 / 2000 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 1351)]
    have := mul_le_mul hα hx (abs_nonneg x) (by norm_num)
    linarith
  have h2 : |324 / 1825201 * (c * (ε ^ 2 * x ^ 2)) / (A - 3 * (2 / 1351 * ε ^ 2 * x))| ≤
      1 / 2000 := by
    have hc := R.c₁
    rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith)), div_le_iff₀ (by linarith)]
    have e2 : ε ^ 2 ≤ 1 / 1000 := by nlinarith
    have x2 : x ^ 2 ≤ 4 := by nlinarith [abs_nonneg x, sq_abs x]
    have h3 : ε ^ 2 * x ^ 2 ≤ 1 / 1000 * 4 := mul_le_mul e2 x2 (sq_nonneg x) (by norm_num)
    have h4 : c * (ε ^ 2 * x ^ 2) ≤ 26 * (1 / 1000 * 4) :=
      mul_le_mul R.c₂ h3 (by positivity) (by norm_num)
    linarith
  exact (abs_sub _ _).trans (by linarith)

/-- The nonlinear part of the normal form has a small Lipschitz constant close to the origin. -/
private theorem nf_strict {D T α β χ c A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) : ∃ ρ > 0,
    ∀ w w' z z', |w| ≤ ρ → |w'| ≤ ρ → |z| ≤ ρ → |z'| ≤ ρ →
      |nf D T α β χ c A w z - nf D T α β χ c A w' z' - (D * (w - w') + T * (z - z'))| ≤
        κ * (|w - w'| + |z - z'|) := by
  have van : ∀ {f g : ℝ × ℝ → ℝ}, ContDiffAt ℝ 1 f 0 → ContDiffAt ℝ 1 g 0 → f 0 = 0 → g 0 = 0 →
      HasStrictFDerivAt (fun p => f p * g p) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    intro f g hf hg h1 h2
    have hf' := hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
    have hg' := hg.hasStrictFDerivAt (hg.differentiableAt (by simp)).hasFDerivAt (by simp)
    simpa [h1, h2] using hf'.fun_mul hg'
  have v1 := van (f := fun p => p.1) (g := fun p => α * p.1 + β * p.2) (by fun_prop)
    (by fun_prop) (by simp) (by simp)
  have v2 := van (f := fun p => p.2) (g := fun p => χ * p.2) (by fun_prop) (by fun_prop)
    (by simp) (by simp)
  have v3 := van (f := fun p => 3 * p.1 + p.2 / 3)
    (g := fun p => 3 * c * (3 * p.1 + p.2 / 3) ^ 2 / (A - (3 * p.1 + p.2 / 3))) (by fun_prop)
    (ContDiffAt.div (by fun_prop) (by fun_prop) (by simpa using hA.ne')) (by simp) (by simp)
  have v := ((v1.add v2).sub v3).isLittleO.def hκ
  rw [Metric.eventually_nhds_iff] at v
  obtain ⟨ρ, hρ, h⟩ := v
  refine ⟨ρ / 2, by positivity, fun w w' z z' h1 h2 h3 h4 => ?_⟩
  have key := h (y := ((w, z), (w', z'))) (by
    simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith)))
  have e : nf D T α β χ c A w z - nf D T α β χ c A w' z' - (D * (w - w') + T * (z - z')) =
      (w * (α * w + β * z) + z * (χ * z)
        - (3 * w + z / 3) * (3 * c * (3 * w + z / 3) ^ 2 / (A - (3 * w + z / 3)))) -
      (w' * (α * w' + β * z') + z' * (χ * z')
        - (3 * w' + z' / 3) * (3 * c * (3 * w' + z' / 3) ^ 2 / (A - (3 * w' + z' / 3)))) := by
    unfold nf
    ring
  rw [e]
  refine le_trans ?_ (key.trans (mul_le_mul_of_nonneg_left ?_ hκ.le))
  · simp
  · rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private theorem sc_saddle {ε T α β χ c A : ℝ} (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 1 / 10000)
    (hT : |T| ≤ 2 * ε ^ 2) : ∃ ρ > 0, ρ ≤ 2 ∧ ∀ x x' y y', |x| ≤ ρ → |x'| ≤ ρ → |y| ≤ ρ →
      |y'| ≤ ρ → |sc ε T α β χ c A x y - sc ε T α β χ c A x' y' - (x - x')| ≤
        1 / 4 * (|x - x'| + |y - y'|) := by
  obtain ⟨ρ, hρ, H⟩ := nf_strict (D := ε ^ 2) (T := T) (α := α) (β := β) (χ := χ) (c := c) hA
    (by positivity : 0 < ε ^ 2 / 8)
  have e2 : ε ^ 2 ≤ 1 := by nlinarith
  have e3 : ε ^ 3 ≤ 1 := by rw [pow_succ]; nlinarith [sq_nonneg ε]
  have s2 : ∀ {x : ℝ}, |x| ≤ min ρ 2 → |2 / 1351 * ε ^ 2 * x| ≤ ρ := fun {x} hx => by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_nonneg x, min_le_left ρ 2]
  have s3 : ∀ {x : ℝ}, |x| ≤ min ρ 2 → |2 / 1351 * ε ^ 3 * x| ≤ ρ := fun {x} hx => by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_nonneg x, min_le_left ρ 2]
  refine ⟨min ρ 2, by positivity, min_le_right _ _, fun x x' y y' h1 h2 h3 h4 => ?_⟩
  have h := H _ _ _ _ (s2 h1) (s2 h2) (s3 h3) (s3 h4)
  rw [← mul_sub, ← mul_sub, abs_mul (2 / 1351 * ε ^ 2), abs_mul (2 / 1351 * ε ^ 3),
    abs_of_pos (by positivity : 0 < 2 / 1351 * ε ^ 2),
    abs_of_pos (by positivity : 0 < 2 / 1351 * ε ^ 3)] at h
  have e : sc ε T α β χ c A x y - sc ε T α β χ c A x' y' - (x - x') = 1351 / 2 / ε ^ 4 *
      (nf (ε ^ 2) T α β χ c A (2 / 1351 * ε ^ 2 * x) (2 / 1351 * ε ^ 3 * y)
        - nf (ε ^ 2) T α β χ c A (2 / 1351 * ε ^ 2 * x') (2 / 1351 * ε ^ 3 * y')
        - (ε ^ 2 * (2 / 1351 * ε ^ 2 * (x - x')) + T * (2 / 1351 * ε ^ 3 * (y - y'))))
      + T / ε * (y - y') := by
    unfold sc
    field_simp
    ring
  have k1 : |T / ε| ≤ 1 / 16 := by
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
    nlinarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1351 / 2 / ε ^ 4)]
  have k2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1351 / 2 / ε ^ 4)
  have k3 : 1351 / 2 / ε ^ 4 * (ε ^ 2 / 8 * (2 / 1351 * ε ^ 2 * |x - x'| +
      2 / 1351 * ε ^ 3 * |y - y'|)) = 1 / 8 * (|x - x'| + ε * |y - y'|) := by
    field_simp
  rw [k3] at k2
  have k4 := mul_le_mul_of_nonneg_right k1 (abs_nonneg (y - y'))
  have k5 : ε * |y - y'| ≤ 1 / 10000 * |y - y'| :=
    mul_le_mul_of_nonneg_right hε' (abs_nonneg _)
  have k6 := abs_nonneg (x - x')
  have k7 := abs_nonneg (y - y')
  linarith

/-- The projection of the line onto `[-2, 2]`. -/
private def cl (x : ℝ) : ℝ := projIcc (-2 : ℝ) 2 (by norm_num) x

private theorem cl_abs (x : ℝ) : |cl x| ≤ 2 :=
  abs_le.2 (projIcc (-2 : ℝ) 2 (by norm_num) x).2

private theorem cl_eq {x : ℝ} (h : |x| ≤ 2) : cl x = x := by
  rw [cl, projIcc_of_mem _ (abs_le.1 h)]

private theorem cl_zero : cl 0 = 0 := cl_eq (by norm_num)

private theorem sc_near {ε T α β χ c A : ℝ} (R : Rng α β χ c A) (hα : |α - 1351 / 2| ≤ 1 / 8)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10000) (hT : |T| ≤ 2 * ε ^ 2)
    (hL : ∃ K : NNReal, LipschitzWith K fun p : ℝ × ℝ =>
      (p.2, sc ε T α β χ c A (cl p.1) (cl p.2))) :
    Near (fun x => sc ε T α β χ c A (cl x) (cl 0)) fun x y =>
      sc ε T α β χ c A (cl x) (cl y) - sc ε T α β χ c A (cl x) (cl 0) where
  lip := by simpa only [add_sub_cancel] using hL
  g_near := fun x hx => by
    have h : |x| ≤ 2 := abs_le.2 ⟨hx.1, by linarith [hx.2]⟩
    rw [cl_eq h, cl_zero]
    exact sc_zero_near R hα hε hε' h
  h_le := fun x y => by
    obtain ⟨r, hr, h⟩ := sc_diff (T := T) R hε hε' (cl_abs x) (cl_abs y)
    have hβ := R.β₁
    have h1 : |T / ε ^ 2| ≤ 2 := by
      rwa [abs_div, abs_of_pos (by positivity : 0 < ε ^ 2), div_le_iff₀ (by positivity)]
    have h2 : |2 / 1351 * β * cl x| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have := mul_le_mul R.β₂ (cl_abs x) (abs_nonneg _) (by norm_num)
      linarith
    have h3 : |T / ε ^ 2 + 2 / 1351 * β * cl x + r| ≤ 4 := by
      refine (abs_add_le _ _).trans ?_
      linarith [abs_add_le (T / ε ^ 2) (2 / 1351 * β * cl x)]
    have h4 : |ε * cl y| ≤ 1 / 10000 * 2 := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul hε' (cl_abs y) (abs_nonneg _) (by norm_num)
    rw [cl_zero, h, abs_mul]
    exact (mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  h_zero := fun x => sub_self _
  saddle := by
    obtain ⟨ρ, hρ, hρ2, H⟩ := sc_saddle (α := α) (β := β) (χ := χ) (c := c)
      (by linarith [R.A₁] : 0 < A) hε hε' hT
    refine ⟨ρ, hρ, fun x x' y y' h1 h2 h3 h4 => ?_⟩
    simp only [add_sub_cancel]
    rw [cl_eq (h1.trans hρ2), cl_eq (h2.trans hρ2), cl_eq (h3.trans hρ2), cl_eq (h4.trans hρ2)]
    exact H x x' y y' h1 h2 h3 h4

/-- The sign of the damping is the sign of the trace once the trace dominates. -/
private theorem sc_sign {ε T α β χ c A x y : ℝ} (R : Rng α β χ c A) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10000) (hx : -2 ≤ x) (hx' : x ≤ 0) (hy : 0 < y) (hy' : y ≤ 2) :
    (ε ^ 2 ≤ T → 0 < sc ε T α β χ c A x y - sc ε T α β χ c A x 0 ∧
      sc ε T α β χ c A x (-y) - sc ε T α β χ c A x 0 < 0) ∧
    (T ≤ -ε ^ 2 → sc ε T α β χ c A x y - sc ε T α β χ c A x 0 < 0 ∧
      0 < sc ε T α β χ c A x (-y) - sc ε T α β χ c A x 0) := by
  have ax : |x| ≤ 2 := abs_le.2 ⟨hx, by linarith⟩
  have ay : |y| ≤ 2 := abs_le.2 ⟨by linarith, hy'⟩
  obtain ⟨r, hr, h⟩ := sc_diff (T := T) R hε hε' ax ay
  obtain ⟨r', hr', h'⟩ := sc_diff (T := T) (y := -y) R hε hε' ax (by rwa [abs_neg])
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨r3, r4⟩ := abs_le.1 hr'
  have hβ := R.β₁
  have hβ' := R.β₂
  have b1 : 2 / 1351 * β * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx'
  have b2 : -(1 / 2) ≤ 2 / 1351 * β * x := by nlinarith
  have hey : 0 < ε * y := by positivity
  rw [h, h', mul_neg, neg_mul]
  constructor
  · intro hT
    have : 1 ≤ T / ε ^ 2 := by rwa [le_div_iff₀ (by positivity), one_mul]
    exact ⟨mul_pos hey (by linarith), neg_neg_of_pos (mul_pos hey (by linarith))⟩
  · intro hT
    have : T / ε ^ 2 ≤ -1 := by rwa [div_le_iff₀ (by positivity), neg_one_mul]
    exact ⟨mul_neg_of_pos_of_neg hey (by linarith),
      neg_pos_of_neg (mul_neg_of_pos_of_neg hey (by linarith))⟩

/-- The position of the saddle in the family of parameters. -/
private def uu (ε ν : ℝ) : ℝ := 1 / 4 + ε ^ 2 * (2 * ν - 1) / 10

/-- The scaled normal form at the saddle `x₂ = uu ε ν` for the parameter `pp (uu ε ν) (ε ^ 2)`. -/
private def fam (ε : ℝ) (e : ℝ × ℝ × ℝ) : ℝ :=
  sc ε (TT (uu ε e.1) (ε ^ 2)) (al (pp (uu ε e.1) (ε ^ 2)) (uu ε e.1))
    (be (pp (uu ε e.1) (ε ^ 2)) (uu ε e.1)) (ch (pp (uu ε e.1) (ε ^ 2)) (uu ε e.1))
    (cc (uu ε e.1)) (AA (uu ε e.1)) e.2.1 e.2.2

/-- The projection of the line onto `[0, 1]`. -/
private def cu (x : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one x

private theorem cu_eq {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : cu x = x := by
  rw [cu, projIcc_of_mem _ h]

private theorem uu_near {ε ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) : |uu ε ν - 1 / 4| ≤ ε ^ 2 / 10 := by
  have h := sq_nonneg ε
  rw [uu, add_sub_cancel_left, abs_le]
  constructor <;> nlinarith [mul_nonneg h hν.1, mul_nonneg h (sub_nonneg.2 hν.2)]

/-- The trace along the family is small and changes sign. -/
private theorem TT_family {ε ν : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10000) (hν : ν ∈ Icc (0 : ℝ) 1) :
    |TT (uu ε ν) (ε ^ 2)| ≤ 2 * ε ^ 2 ∧ (ν = 1 → ε ^ 2 ≤ TT (uu ε ν) (ε ^ 2)) ∧
      (ν = 0 → TT (uu ε ν) (ε ^ 2) ≤ -ε ^ 2) := by
  have h2 : ε ^ 2 ≤ 1 / 10000 := by nlinarith
  have hp : 0 < ε ^ 2 := by positivity
  have hu := uu_near (ε := ε) hν
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨r1, r2⟩ := RR_bounds (hu.trans (by linarith))
  have hA : AA (uu ε ν) ≠ 0 := by unfold AA; apply ne_of_gt; linarith
  have e := TT_eq (ε ^ 2) hA
  have e1 : uu ε ν - 1 / 4 = ε ^ 2 * ((2 * ν - 1) / 10) := by unfold uu; ring
  rw [e1] at e
  have b1 : 0 ≤ (3 / 2 - uu ε ν) * ε ^ 2 / 12 := by
    have : 0 ≤ 3 / 2 - uu ε ν := by linarith
    positivity
  have b2 : (3 / 2 - uu ε ν) * ε ^ 2 / 12 ≤ ε ^ 2 / 9 := by nlinarith
  have c1 : |ε ^ 2 * ((2 * ν - 1) / 10) * RR (uu ε ν)| ≤ ε ^ 2 * (1 / 10) * 17 := by
    rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (by linarith : 0 < RR (uu ε ν))]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hp.le) r2 (by linarith) (by positivity)
    rw [abs_le]
    constructor <;> linarith [hν.1, hν.2]
  obtain ⟨c2, c3⟩ := abs_le.1 c1
  rw [e]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_⟩
  · have : ε ^ 2 * ((2 * ν - 1) / 10) * RR (uu ε ν) = ε ^ 2 * RR (uu ε ν) / 10 := by rw [h]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left r1 hp.le]
  · have : ε ^ 2 * ((2 * ν - 1) / 10) * RR (uu ε ν) = -(ε ^ 2 * RR (uu ε ν) / 10) := by
      rw [h]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left r1 hp.le]

private theorem coef_smooth {u D : ℝ} (hA : AA u ≠ 0) (h2 : 2 - 4 * u ≠ 0) (hk : kk u D ≠ 0) :
    ContDiffAt ℝ 1 AA u ∧ ContDiffAt ℝ 1 cc u ∧ ContDiffAt ℝ 1 (fun u => TT u D) u ∧
      ContDiffAt ℝ 1 (fun u => pp u D 0) u ∧ ContDiffAt ℝ 1 (fun u => pp u D 1) u := by
  have a1 : ContDiffAt ℝ 1 AA u := by unfold AA; fun_prop
  have a2 : ContDiffAt ℝ 1 cc u := contDiffAt_const.div (a1.pow 3) (pow_ne_zero 3 hA)
  have a3 : ContDiffAt ℝ 1 mm u := contDiffAt_const.div (a1.pow 2) (pow_ne_zero 2 hA)
  have p1 : ContDiffAt ℝ 1 (fun u : ℝ => 12 * u - 2) u := by fun_prop
  have p2 : ContDiffAt ℝ 1 (fun u : ℝ => 16384 / 819 * (3 * u - 1 / 2)) u := by fun_prop
  have p3 : ContDiffAt ℝ 1 (fun u : ℝ => 2 - 4 * u) u := by fun_prop
  have p4 : ContDiffAt ℝ 1 (fun u : ℝ => 3 * u - 1 / 2) u := by fun_prop
  have p5 : ContDiffAt ℝ 1 (fun u : ℝ => 3 * u - 19 / 2 + 8192 / 819) u := by fun_prop
  have p6 : ContDiffAt ℝ 1 (fun u : ℝ => (3 / 2 - u) * D / 12) u := by fun_prop
  have a4 : ContDiffAt ℝ 1 (fun u => SS u / (2 - 4 * u)) u := (p1.add (p2.div a1 hA)).div p3 h2
  have a5 : ContDiffAt ℝ 1 (fun u => kk u D) u :=
    (contDiffAt_const.add (contDiffAt_const.mul a3)).add (contDiffAt_const.mul a4)
  have a6 : ContDiffAt ℝ 1 (fun u => qk u D) u := (a4.sub (a5.mul p4)).div p3 h2
  exact ⟨a1, a2, ((p5.sub (contDiffAt_const.div a1 hA)).add
    (contDiffAt_const.div (a1.pow 2) (pow_ne_zero 2 hA))).add p6, a6.div a5 hk, a5⟩

private theorem fam_smooth {ε : ℝ} {e : ℝ × ℝ × ℝ} (hA : AA (uu ε e.1) ≠ 0)
    (h2 : 2 - 4 * uu ε e.1 ≠ 0) (hk : kk (uu ε e.1) (ε ^ 2) ≠ 0)
    (hd : AA (uu ε e.1) - (3 * (2 / 1351 * ε ^ 2 * e.2.1) + 2 / 1351 * ε ^ 3 * e.2.2 / 3) ≠ 0) :
    ContDiffAt ℝ 1 (fam ε) e := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := coef_smooth hA h2 hk
  have hu : ContDiffAt ℝ 1 (fun e : ℝ × ℝ × ℝ => uu ε e.1) e := by unfold uu; fun_prop
  have b1 := a1.comp e hu
  have b2 := a2.comp e hu
  have b3 := a3.comp e hu
  have b4 := a4.comp e hu
  have b5 := a5.comp e hu
  have w1 : ContDiffAt ℝ 1 (fun e : ℝ × ℝ × ℝ => 2 / 1351 * ε ^ 2 * e.2.1) e := by fun_prop
  have z1 : ContDiffAt ℝ 1 (fun e : ℝ × ℝ × ℝ => 2 / 1351 * ε ^ 3 * e.2.2) e := by fun_prop
  change ContDiffAt ℝ 1 (fun e : ℝ × ℝ × ℝ => 1351 / 2 / ε ^ 4 * nf (ε ^ 2)
    (TT (uu ε e.1) (ε ^ 2)) (al (pp (uu ε e.1) (ε ^ 2)) (uu ε e.1))
    (be (pp (uu ε e.1) (ε ^ 2)) (uu ε e.1)) (ch (pp (uu ε e.1) (ε ^ 2)) (uu ε e.1))
    (cc (uu ε e.1)) (AA (uu ε e.1)) (2 / 1351 * ε ^ 2 * e.2.1) (2 / 1351 * ε ^ 3 * e.2.2)) e
  refine contDiffAt_const.mul (nf_smooth b3 ?_ ?_ ?_ b2 b1 w1 z1 hd)
  · exact contDiffAt_const.mul (((contDiffAt_const.mul b2).add (contDiffAt_const.mul b5)).sub
      (contDiffAt_const.mul (b4.mul b5)))
  · exact ((contDiffAt_const.mul b2).add (contDiffAt_const.mul b5)).sub
      (contDiffAt_const.mul (b4.mul b5))
  · exact ((b5.sub (b4.mul b5)).sub b2).div_const 3

private theorem fam_eq (ε ν x y : ℝ) : fam ε (ν, x, y) =
    sc ε (TT (uu ε ν) (ε ^ 2)) (al (pp (uu ε ν) (ε ^ 2)) (uu ε ν))
      (be (pp (uu ε ν) (ε ^ 2)) (uu ε ν)) (ch (pp (uu ε ν) (ε ^ 2)) (uu ε ν))
      (cc (uu ε ν)) (AA (uu ε ν)) x y := rfl

private theorem fam_rng {ε ν : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10000) (hν : ν ∈ Icc (0 : ℝ) 1)
    (G : Good' (pp (uu ε ν) (ε ^ 2))) :
    Rng (al (pp (uu ε ν) (ε ^ 2)) (uu ε ν)) (be (pp (uu ε ν) (ε ^ 2)) (uu ε ν))
      (ch (pp (uu ε ν) (ε ^ 2)) (uu ε ν)) (cc (uu ε ν)) (AA (uu ε ν)) := by
  have h2 : ε ^ 2 ≤ 1 / 10000 := by nlinarith
  exact rng_near G.p0 G.p1 ((uu_near (ε := ε) hν).trans (by linarith))

private theorem cu_mem (ν : ℝ) : cu ν ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one ν).2

/-- The projected family is Lipschitz in the parameter and the state together. -/
private theorem fam_lip {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10000)
    (H : ∀ ν ∈ Icc (0 : ℝ) 1, 0 < kk (uu ε ν) (ε ^ 2) ∧ Good' (pp (uu ε ν) (ε ^ 2))) :
    ∃ K, LipschitzWith K fun e : ℝ × ℝ × ℝ => fam ε (cu e.1, cl e.2.1, cl e.2.2) := by
  have h2 : ε ^ 2 ≤ 1 / 10000 := by nlinarith
  set S : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-2) 2 ×ˢ Icc (-2) 2 with hS
  have hSc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hSx : Convex ℝ S := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (fam ε) S := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hSc
      (ContDiffOn.locallyLipschitzOn hSx fun e he => ?_)
    obtain ⟨u1, u2⟩ := abs_le.1 (uu_near (ε := ε) he.1)
    have b1 := (sc_box hε hε' (abs_le.2 he.2.1)).1
    have b2 := (sc_box hε hε' (abs_le.2 he.2.2)).2
    refine (fam_smooth ?_ ?_ (H _ he.1).1.ne'
      (den_ne (fam_rng hε hε' he.1 (H _ he.1).2) b1 b2).1).contDiffWithinAt
    · unfold AA; apply ne_of_gt; linarith
    · apply ne_of_gt; linarith
  have l1 : LipschitzWith 1 cu := LipschitzWith.subtype_val _ |>.comp (LipschitzWith.projIcc _)
    |>.weaken (by simp)
  have l2 : LipschitzWith 1 cl := LipschitzWith.subtype_val _ |>.comp (LipschitzWith.projIcc _)
    |>.weaken (by simp)
  obtain ⟨K₁, hC⟩ : ∃ K₁, LipschitzWith K₁ fun e : ℝ × ℝ × ℝ =>
      ((cu e.1, cl e.2.1, cl e.2.2) : ℝ × ℝ × ℝ) :=
    ⟨_, (l1.comp LipschitzWith.prod_fst).prodMk
      ((l2.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)).prodMk
        (l2.comp (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd)))⟩
  refine ⟨K * K₁, ?_⟩
  rw [← lipschitzOnWith_univ]
  exact hK.comp hC.lipschitzOnWith fun e _ =>
    ⟨cu_mem _, abs_le.1 (cl_abs _), abs_le.1 (cl_abs _)⟩

private theorem slice_lip {F : ℝ × ℝ × ℝ → ℝ} {K : NNReal} (h : LipschitzWith K F) (ν : ℝ) :
    ∃ K : NNReal, LipschitzWith K fun p : ℝ × ℝ => (p.2, F (ν, p)) := by
  have h1 : LipschitzWith (max 0 1) fun p : ℝ × ℝ => (ν, p) :=
    (LipschitzWith.const ν).prodMk LipschitzWith.id
  have h2 : LipschitzWith (K * max 0 1) fun p : ℝ × ℝ => F (ν, p) := h.comp h1
  exact ⟨_, LipschitzWith.prod_snd.prodMk h2⟩

private theorem fam_near {ε ν : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10000) (hν : ν ∈ Icc (0 : ℝ) 1)
    (G : Good' (pp (uu ε ν) (ε ^ 2)))
    (ha : |al (pp (uu ε ν) (ε ^ 2)) (uu ε ν) - 37827 / 56| < 1 / 10)
    (hL : ∃ K : NNReal, LipschitzWith K fun p : ℝ × ℝ => (p.2, fam ε (ν, cl p.1, cl p.2))) :
    Near (fun x => fam ε (ν, cl x, cl 0)) fun x y =>
      fam ε (ν, cl x, cl y) - fam ε (ν, cl x, cl 0) := by
  have R := fam_rng hε hε' hν G
  simp only [fam_eq] at hL ⊢
  refine sc_near R ?_ hε hε' (TT_family hε hε' hν).1 hL
  rw [abs_lt] at ha
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2]

private theorem fam_sign {ε ν x y : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10000)
    (hν : ν ∈ Icc (0 : ℝ) 1) (G : Good' (pp (uu ε ν) (ε ^ 2))) (h1 : -2 ≤ x) (h2 : x ≤ 0)
    (h3 : 0 < y) (h4 : y ≤ 2) :
    (ε ^ 2 ≤ TT (uu ε ν) (ε ^ 2) → 0 < fam ε (cu ν, cl x, cl y) - fam ε (cu ν, cl x, cl 0) ∧
      fam ε (cu ν, cl x, cl (-y)) - fam ε (cu ν, cl x, cl 0) < 0) ∧
    (TT (uu ε ν) (ε ^ 2) ≤ -ε ^ 2 → fam ε (cu ν, cl x, cl y) - fam ε (cu ν, cl x, cl 0) < 0 ∧
      0 < fam ε (cu ν, cl x, cl (-y)) - fam ε (cu ν, cl x, cl 0)) := by
  have ax : |x| ≤ 2 := abs_le.2 ⟨h1, by linarith⟩
  have ay : |y| ≤ 2 := abs_le.2 ⟨by linarith, h4⟩
  have ay' : |-y| ≤ 2 := by rwa [abs_neg]
  rw [cu_eq hν, cl_eq ax, cl_eq ay, cl_eq ay', cl_zero]
  simp only [fam_eq]
  exact sc_sign (fam_rng hε hε' hν G) hε hε' h1 h2 h3 h4

/-- The scaled normal forms, extended by projections to a jointly Lipschitz family. -/
private theorem family_near {ε ρ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10000) (hερ : ε ^ 2 < ρ)
    (H : ∀ u D, |u - 1 / 4| < ρ → |D| < ρ → 0 < kk u D ∧ Good' (pp u D) ∧
      |al (pp u D) u - 37827 / 56| < 1 / 10) :
    Family fun ν x y => fam ε (cu ν, cl x, cl y) := by
  have hp : 0 < ε ^ 2 := by positivity
  have hH := fun ν (hν : ν ∈ Icc (0 : ℝ) 1) => H (uu ε ν) (ε ^ 2)
    ((uu_near hν).trans_lt (by linarith)) (by rwa [abs_of_pos hp])
  obtain ⟨K, hK⟩ := fam_lip hε hε' fun ν hν => ⟨(hH ν hν).1, (hH ν hν).2.1⟩
  have hfield : LipschitzWith _ (fieldOf fun ν x y => fam ε (cu ν, cl x, cl y)) :=
    (LipschitzWith.const (0 : ℝ)).prodMk
      ((LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).prodMk hK)
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨⟨_, hfield⟩, fun ν _ => fam_near hε hε' (cu_mem ν) (hH _ (cu_mem ν)).2.1
      (hH _ (cu_mem ν)).2.2 (slice_lip hK ν),
    fun x y h1 h2 h3 h4 => (fam_sign hε hε' hone (hH 1 hone).2.1 h1 h2 h3 h4).1
      ((TT_family hε hε' hone).2.1 rfl),
    fun x y h1 h2 h3 h4 => (fam_sign hε hε' hzero (hH 0 hzero).2.1 h1 h2 h3 h4).2
      ((TT_family hε hε' hzero).2.2 rfl)⟩

/-- An orbit of the scaled normal form gives an orbit of the normal form. -/
private theorem unscale {ε T α β χ c A : ℝ} (hε : 0 < ε) {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (y t) t) (hy : ∀ t, HasDerivAt y (sc ε T α β χ c A (x t) (y t)) t)
    (t : ℝ) :
    HasDerivAt (fun t => 2 / 1351 * ε ^ 2 * x (ε * t)) (2 / 1351 * ε ^ 3 * y (ε * t)) t ∧
      HasDerivAt (fun t => 2 / 1351 * ε ^ 3 * y (ε * t)) (nf (ε ^ 2) T α β χ c A
        (2 / 1351 * ε ^ 2 * x (ε * t)) (2 / 1351 * ε ^ 3 * y (ε * t))) t := by
  have hs : HasDerivAt (fun t : ℝ => ε * t) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  constructor
  · refine (((hx (ε * t)).comp t hs).const_mul (2 / 1351 * ε ^ 2)).congr_deriv ?_
    ring
  · refine (((hy (ε * t)).comp t hs).const_mul (2 / 1351 * ε ^ 3)).congr_deriv ?_
    unfold sc
    field_simp

/-- Homoclinic orbits exist arbitrarily close to the bifurcation. -/
private theorem exists_homoclinic_orbit {κ : ℝ} (hκ : 0 < κ) : ∃ q : Parameter, ∃ s : State,
    ∃ γ : ℝ → State, Admissible q ∧ 0 < dist q bifurcationParameter ∧
      dist q bifurcationParameter < κ ∧ HomoclinicOrbit q s γ ∧ dist s bifurcationState < κ ∧
      ∀ t, dist (γ t) bifurcationState < κ := by
  obtain ⟨ρ, hρ, hρ', H⟩ := exists_radius hκ
  obtain ⟨ε, hε, hε', hερ, hεκ⟩ : ∃ ε > 0, ε ≤ 1 / 10000 ∧ ε ^ 2 < ρ ∧ ε ^ 2 < κ := by
    refine ⟨min (1 / 10000) (min ρ κ), by positivity, min_le_left _ _, ?_, ?_⟩
    all_goals
      have h0 : 0 < min (1 / 10000) (min ρ κ) := by positivity
      have h1 : min (1 / 10000) (min ρ κ) ≤ 1 / 10000 := min_le_left _ _
    · have h2 : min (1 / 10000) (min ρ κ) ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith
    · have h2 : min (1 / 10000) (min ρ κ) ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
  have hp : 0 < ε ^ 2 := by positivity
  have h2 : ε ^ 2 ≤ 1 / 10000 := by nlinarith
  obtain ⟨ν, hν, x, y, hx, hy, hb, hx0, l1, l2, l3, l4⟩ := (family_near hε hε' hερ fun u D hu hD =>
    ⟨(H u D hu hD).1, (H u D hu hD).2.1, (H u D hu hD).2.2.2⟩).exists_homoclinic
  have hbx : ∀ t, |x t| ≤ 2 := fun t => abs_le.2 ⟨(hb t).1.1, by linarith [(hb t).1.2]⟩
  have hun := uu_near (ε := ε) hν
  obtain ⟨u1, u2⟩ := abs_le.1 hun
  obtain ⟨hk, G, hdist, -⟩ := H (uu ε ν) (ε ^ 2) (hun.trans_lt (by linarith))
    (by rwa [abs_of_pos hp])
  have h2u : 2 - 4 * uu ε ν ≠ 0 := by apply ne_of_gt; linarith
  have hA : 0 < AA (uu ε ν) := by unfold AA; linarith
  have hg := gg_pp h2u hk.ne'
  have hdt := dt_pp h2u hk.ne'
  have htr := tr_pp hA.ne' h2u hk.ne'
  have R := rng_near G.p0 G.p1 (u := uu ε ν) (by linarith)
  have hy' : ∀ t, HasDerivAt y (sc ε (TT (uu ε ν) (ε ^ 2)) (al (pp (uu ε ν) (ε ^ 2)) (uu ε ν))
      (be (pp (uu ε ν) (ε ^ 2)) (uu ε ν)) (ch (pp (uu ε ν) (ε ^ 2)) (uu ε ν))
      (cc (uu ε ν)) (AA (uu ε ν)) (x t) (y t)) t := fun t => by
    have h := hy t
    rwa [cu_eq hν, cl_eq (hbx t), cl_eq (hb t).2, fam] at h
  have hun' := unscale hε hx hy'
  have hw : ∀ t, |2 / 1351 * ε ^ 2 * x (ε * t)| ≤ 1 / 10000 ∧
      |2 / 1351 * ε ^ 2 * x (ε * t)| ≤ ε ^ 2 / 10 := fun t => by
    refine ⟨(sc_box hε hε' (hbx _)).1, ?_⟩
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (hbx (ε * t)) hp.le]
  have hz : ∀ t, |2 / 1351 * ε ^ 3 * y (ε * t)| ≤ 1 / 10000 ∧
      |2 / 1351 * ε ^ 3 * y (ε * t)| ≤ ε ^ 2 / 10 := fun t => by
    refine ⟨(sc_box hε hε' (hb _).2).2, ?_⟩
    rw [abs_mul, abs_of_pos (by positivity)]
    have h3 : ε ^ 3 ≤ ε ^ 2 := by rw [pow_succ]; nlinarith
    have h4 := mul_le_mul h3 (hb (ε * t)).2 (abs_nonneg _) hp.le
    nlinarith
  have hsol : ∀ t, HasDerivAt
      (fun t => chart (uu ε ν) (2 / 1351 * ε ^ 2 * x (ε * t)) (2 / 1351 * ε ^ 3 * y (ε * t)))
      (vectorField (pp (uu ε ν) (ε ^ 2)) (chart (uu ε ν) (2 / 1351 * ε ^ 2 * x (ε * t))
        (2 / 1351 * ε ^ 3 * y (ε * t)))) t := fun t =>
    hasDerivAt_chart hg hA.ne' (den_ne R (hw t).1 (hz t).1).1 (hun' t).1
      (by rw [hdt, htr]; exact (hun' t).2)
  have hnear : ∀ t, dist (chart (uu ε ν) (2 / 1351 * ε ^ 2 * x (ε * t))
      (2 / 1351 * ε ^ 3 * y (ε * t))) bifurcationState < ε ^ 2 := fun t => by
    have := chart_near hun (hw t).2 (hz t).2
    linarith
  have hs0 : chart (uu ε ν) 0 0 = pt (uu ε ν) := by simp [chart, pt]
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => x (ε * t)) l (𝓝 0) →
      Tendsto (fun t => y (ε * t)) l (𝓝 0) → Tendsto (fun t => chart (uu ε ν)
        (2 / 1351 * ε ^ 2 * x (ε * t)) (2 / 1351 * ε ^ 3 * y (ε * t))) l (𝓝 (pt (uu ε ν))) := by
    intro l hl1 hl2
    have m1 := hl1.const_mul (2 / 1351 * ε ^ 2)
    have m2 := hl2.const_mul (2 / 1351 * ε ^ 3)
    rw [mul_zero] at m1 m2
    have h3 := ((chart_continuous (uu ε ν)).tendsto (0, 0)).comp (m1.prodMk_nhds m2)
    rw [← hs0]
    exact h3
  have t1 : Tendsto (fun t : ℝ => ε * t) atTop atTop := tendsto_id.const_mul_atTop hε
  have t2 : Tendsto (fun t : ℝ => ε * t) atBot atBot := tendsto_id.const_mul_atBot hε
  refine ⟨pp (uu ε ν) (ε ^ 2), pt (uu ε ν), fun t => chart (uu ε ν)
    (2 / 1351 * ε ^ 2 * x (ε * t)) (2 / 1351 * ε ^ 3 * y (ε * t)), ⟨?_, ?_⟩,
    dist_pos.2 (ne_bif (by linarith) hg (by rw [hdt]; exact hp.ne')), hdist,
    ⟨saddle_pt (by linarith) (by linarith) hg (by rwa [hdt]), hsol,
      fun t => physical_near ((hnear t).trans_le (by linarith)), ⟨0, fun h => ?_⟩,
      hlim (l1.comp t1) (l2.comp t1), hlim (l3.comp t2) (l4.comp t2)⟩, ?_,
    fun t => (hnear t).trans hεκ⟩
  · linarith [(abs_lt.1 G.p0).1]
  · linarith [(abs_lt.1 G.p1).1]
  · rw [← hs0] at h
    have h3 := (chart_injective h).1
    rw [mul_zero] at h3
    exact hx0 ((mul_eq_zero.1 h3).resolve_left (by positivity))
  · rw [← hs0]
    have hpos : 0 ≤ ε ^ 2 / 10 := by positivity
    have := chart_near (w := 0) (z := 0) hun (by simpa using hpos) (by simpa using hpos)
    linarith

/-- The reduced model (48)–(49) of wild-type Lck has a generic subcritical Bogdanov–Takens
bifurcation, unstable periodic solutions and homoclinic orbits at arbitrarily nearby
admissible parameters, and two stable steady states and one saddle in the nearby
unstable-periodic regime.

This is the source's explicit instance: `X = 3/2`, `β = 11/936`, `k₁ = 8`,
`k₂ = 1`, `k₄ = 16384/819`, `k₅ = k₆ = 1`, `k₇ = 8`, varying `(δ, k₃)` about
`(1/6, 324/7)`, with bifurcation state `(1, 1/4)`. Nearby cycles and homoclinic
loops are local to that state; the coexistence clause concerns these local cycles.
Stability includes forward existence, Lyapunov stability and attraction. Exhaustion
uses the source's observation that there are at most three physical steady states.

Source: L. M. Kreusser and A. D. Rendall, "Autophosphorylation and the dynamics
of the activation of Lck", arXiv:2101.09295 (2021), Section 5, equations (48)–(57)
and Theorem 5, https://doi.org/10.48550/arXiv.2101.09295; published in Bulletin
of Mathematical Biology 83, article 64, https://doi.org/10.1007/s11538-021-00900-9. -/
public theorem exists_generic_bogdanovTakens :
    (Admissible bifurcationParameter ∧ 0 < total ∧ 0 < beta ∧
      (∀ i, 0 < rates bifurcationParameter i) ∧ GenericSubcriticalBT) ∧
    (∀ ε > 0, ∃ p q : Parameter, ∃ γ η : ℝ → State, ∃ s : State,
      Admissible p ∧ Admissible q ∧ p ≠ q ∧
      0 < dist p bifurcationParameter ∧ dist p bifurcationParameter < ε ∧
      0 < dist q bifurcationParameter ∧ dist q bifurcationParameter < ε ∧
      PeriodicSolution p γ ∧ UnstableOrbit p γ ∧
      (∀ t, dist (γ t) bifurcationState < ε) ∧ HomoclinicOrbit q s η ∧
      dist s bifurcationState < ε ∧ (∀ t, dist (η t) bifurcationState < ε)) ∧
    (∃ r > 0, ∀ p : Parameter, Admissible p →
      0 < dist p bifurcationParameter → dist p bifurcationParameter < r →
      (∃ γ : ℝ → State, PeriodicSolution p γ ∧ UnstableOrbit p γ ∧
        ∀ t, dist (γ t) bifurcationState < r) → BistableWithSaddle p)
    := by
  obtain ⟨h0, h1⟩ := bif_apply
  refine ⟨⟨⟨by rw [h0]; norm_num, by rw [h1]; norm_num⟩, by norm_num [total],
    by norm_num [beta], fun i => ?_, generic_bif⟩, fun ε hε => ?_, ?_⟩
  · fin_cases i <;> norm_num [rates, bifurcationParameter]
  · obtain ⟨p, γ, a1, a2, a3, a4, a5, a6⟩ := exists_unstable_cycle hε
    obtain ⟨q, s, η, b1, b2, b3, b4, b5, b6⟩ := exists_homoclinic_orbit (lt_min hε a2)
    have hq := b3.trans_le (min_le_right _ _)
    exact ⟨p, q, γ, η, s, a1, b1, fun h => by rw [h] at hq; exact lt_irrefl _ hq, a2, a3, b2,
      b3.trans_le (min_le_left _ _), a4, a5, a6, b4, b5.trans_le (min_le_left _ _),
      fun t => (b6 t).trans_le (min_le_left _ _)⟩
  · obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 ev_good
    refine ⟨min r (1 / 10000000), by positivity, fun p _ _ hp ⟨γ, hγ, _, hd⟩ => ?_⟩
    exact bistable_of_periodic (H (hp.trans_le (min_le_left _ _))) hγ
      fun t => (hd t).trans_le (min_le_right _ _)

end WantedExt.Biology.LckBogdanovTakensWanted

end
