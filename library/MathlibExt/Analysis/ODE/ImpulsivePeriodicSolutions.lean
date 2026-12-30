/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Periodic solutions of a scalar impulsive differential equation

Let `g : ℝ → ℝ` be Lipschitz on `U ⊆ ℝ`, where `U = ℝ`, or `g 0 = 0` and `U` is `[0, ∞)` or
`(-∞, 0]` (`IsAdmissibleDomain`), and let `ω > 0` and `α > -1`. This file states and proves the
results of Girel and Crauste on the impulsive equation

  `X' = g(X)` for `t ≠ kω`,   `X(kω⁺) = (1 + α) X(kω⁻)` for `k ≥ 1`,   `X(0) = X₀ ∈ U`,

with right-continuous solutions, and on its periodic solutions, together with their theorem on
the convexity of the time map of a scalar autonomous equation.

## Main definitions

* `IsAdmissibleDomain g U`: the state spaces `U` allowed for `g`.
* `IsFlowOn g U φ`: `φ` is a flow of `x' = g(x)` on `U`, for all real times.
* `impulsiveSolution φ ω α X₀`: the function `X(t) = φ_{t - kω} (F^[k] X₀)` for
  `kω ≤ t < (k + 1) ω`, where `F x = (1 + α) φ_ω x`.
* `IsImpulsiveSolution g U ω α X₀ X`: `X` solves the impulsive equation on `[0, ∞)`.
* `IsAttractiveOn`, `IsRepulsiveOn`: attraction and repulsion of a point, read on the values at
  the impulse times.
* `IsSemiflowOn h S φ`: `φ` is a forward flow of `x' = h(x)` on `S`.

## Main results

* `exists_isFlowOn`, `IsFlowOn.unique`, `IsFlowOn.strictMonoOn`, `IsFlowOn.bijOn`,
  `IsAdmissibleDomain.mul_mem`: the flow exists for all real times and is unique, each time map
  is an increasing bijection of `U`, and `U` is stable under `x ↦ c x` for `c ≥ 0`.
* `isImpulsiveSolution_impulsiveSolution`, `IsImpulsiveSolution.eqOn_impulsiveSolution`: the
  explicit function is a solution, and every solution equals it on `[0, ∞)`;
  `continuousWithinAt_impulsiveSolution` and `absolutelyContinuousOnInterval_impulsiveSolution`:
  it is right-continuous, and absolutely continuous between the impulse times.
* `impulsiveSolution_nat_mul`, `strictMonoOn_stroboscopic`: its values at the impulse times
  form the orbit of the increasing map `F`.
* `strictMono_impulsiveSolution_nat_mul`, `strictAnti_impulsiveSolution_nat_mul`,
  `periodic_iff_apply_period_eq`: monotonicity of that orbit, and `ω`-periodicity iff
  `X(ω) = X(0)`.
* `periodic_iff_mul_flow_eq`, `periodic_iff_eq_div_sub_one`: the solution is periodic iff
  `(1 + α) φ_ω X₀ = X₀`, that is, iff `α = X₀ / φ_ω X₀ - 1` when `φ_ω X₀ ≠ 0`, with the cases
  `φ_ω X₀ = 0`.
* `isLeast_period_of_periodic`: a nonconstant periodic solution has least period `ω`.
* `tendsto_of_lt_mul_flow`, `tendsto_of_mul_flow_lt`: convergence to the periodic solution
  through the nearest fixed point of `F` in the direction of motion, or divergence;
  `exists_tendsto_periodic_of_bounded`: every bounded solution converges to a periodic one.
* `isAttractiveOn_of_sign`, `isRepulsiveOn_of_sign`, `isAttractiveOn_of_div`,
  `isRepulsiveOn_of_div`, `isAttractiveOn_of_div_of_neg`, `isRepulsiveOn_of_div_of_neg`:
  attraction and repulsion from the sign of `F x - x`, or of `x / φ_ω x - 1 - α` where `φ_ω` has
  a fixed sign, on both sides of a fixed point.
* `IsFlowOn.hasDerivAt_apply_of_ne_zero`: for a flow on `ℝ` of a Lipschitz `h`, the derivative of
  each time map in the initial value at a point where `h ≠ 0`.
* `exists_isSemiflowOn`, `IsSemiflowOn.hasDerivAt_apply`, `IsSemiflowOn.deriv_deriv_apply`,
  `strictConvexOn_of_deriv_lt_deriv_apply`, `strictConcaveOn_of_deriv_apply_lt_deriv`: for
  `x' = h(x)` with `h` of class `C¹` on `[a, b]`, positive on `(a, b)` and `h b = 0`, the forward
  flow on `[a, b]` exists, its first and second derivatives in the initial value, and the strict
  convexity (concavity) of the time map near `X₀ ∈ (a, b)` when `h' (φ_t X₀) > h' X₀` (`<`).

## Implementation notes

* The flow is an argument `φ` satisfying `IsFlowOn`; `exists_isFlowOn` and `IsFlowOn.unique`
  give its existence and uniqueness. Every result about the impulsive equation is stated for the
  explicit `impulsiveSolution`, which `IsImpulsiveSolution.eqOn_impulsiveSolution` identifies
  with every solution on `[0, ∞)`.
* `impulsiveSolution` uses the natural floor of `t / ω`, with Lean's `t / 0 = 0`.
* `IsImpulsiveSolution` asks for the derivative `g (X t)` at every `t > 0` that is not an impulse
  time, where Girel and Crauste ask for absolute continuity between the impulse times.
* Periodic means `X (t + P) = X t` for every `t ≥ 0`, for some `P > 0`.
* The statements use the sign of `(1 + α) φ_ω x - x`, the ATLAS roadmap page's `γ_{ω,α}(x)`;
  Girel and Crauste write `γ_{ω,α}(x) = φ_ω x - x / (1 + α)`.

## References

* [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
  differential equation and application to CD8 T-cell differentiation*][girel2018impulsive]
* The ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*
-/

public section

open Set Filter Topology
open scoped NNReal

namespace MathlibExt.Analysis.ODE.ImpulsivePeriodicSolutions

variable {g : ℝ → ℝ} {U : Set ℝ} {φ : ℝ → ℝ → ℝ} {K : ℝ≥0}

/-! ### Flows of the equation without impulses -/

/-- **Admissible state space of the scalar impulsive equation.** For $g : \mathbb{R} \to \mathbb{R}$
and $U \subseteq \mathbb{R}$: $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2,
p. 4)][girel2018impulsive]. -/
def IsAdmissibleDomain (g : ℝ → ℝ) (U : Set ℝ) : Prop :=
  U = univ ∨ (g 0 = 0 ∧ (U = Ici 0 ∨ U = Iic 0))

-- Unfolds `IsAdmissibleDomain`.
theorem isAdmissibleDomain_iff :
    IsAdmissibleDomain g U ↔ U = univ ∨ (g 0 = 0 ∧ (U = Ici 0 ∨ U = Iic 0)) := by
  unfold IsAdmissibleDomain
  exact Iff.rfl

/-- **Flow of a scalar autonomous equation on a set.** For $g : \mathbb{R} \to \mathbb{R}$,
$U \subseteq \mathbb{R}$ and $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, written
$\varphi_t(x) = \varphi(t, x)$: for every $x \in U$, $\varphi_0(x) = x$, $\varphi_t(x) \in U$ for
every real $t$, and $t \mapsto \varphi_t(x)$ has derivative $g(\varphi_t(x))$ at every real $t$.

Source: introduced here, for the time-$\omega$ map $\varphi_\omega$ of [S. Girel and F. Crauste,
*Existence and stability of periodic solutions of an impulsive differential equation and application
to CD8 T-cell differentiation* (Section 3, (6), p. 7)][girel2018impulsive], which is defined there,
for $\omega > 0$, as the map sending $X_0 \in U$ to the value at time $\omega$ of the solution of
$x' = g(x)$ starting at $X_0$. -/
structure IsFlowOn (g : ℝ → ℝ) (U : Set ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  /-- At time $0$ the flow is the identity on $U$. -/
  map_zero : ∀ x ∈ U, φ 0 x = x
  /-- Every time map sends $U$ into $U$. -/
  mapsTo : ∀ t, MapsTo (φ t) U U
  /-- The flow lines solve $x' = g(x)$. -/
  hasDerivAt : ∀ x ∈ U, ∀ t, HasDerivAt (fun s => φ s x) (g (φ t x)) t

namespace IsFlowOn

private theorem continuous_apply (hφ : IsFlowOn g U φ) {x : ℝ} (hx : x ∈ U) :
    Continuous fun s => φ s x :=
  continuous_iff_continuousAt.2 fun s => (hφ.hasDerivAt x hx s).continuousAt

private theorem eq_of_hasDerivAt (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    {y : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (g (y t)) t) (hyU : ∀ t, y t ∈ U) (t₀ t : ℝ) :
    y t = φ (t - t₀) (y t₀) := by
  have h1 : ∀ s, HasDerivAt (fun s => φ (s - t₀) (y t₀)) (g (φ (s - t₀) (y t₀))) s := by
    intro s
    exact (hφ.hasDerivAt (y t₀) (hyU t₀) (s - t₀)).comp_sub_const s t₀
  have := ODE_solution_unique_univ (v := fun _ => g) (s := fun _ => U) (K := K) (t₀ := t₀)
    (fun _ => hg) (fun s => ⟨hy s, hyU s⟩)
    (fun s => ⟨h1 s, hφ.mapsTo _ (hyU t₀)⟩) (by simp [hφ.map_zero _ (hyU t₀)])
  exact congrFun this t

private theorem add_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x : ℝ} (hx : x ∈ U)
    (s t : ℝ) : φ (s + t) x = φ s (φ t x) := by
  have h := hφ.eq_of_hasDerivAt hg (y := fun r => φ (r + t) x)
    (fun r => (hφ.hasDerivAt x hx (r + t)).comp_add_const r t)
    (fun r => hφ.mapsTo _ hx) 0 s
  simpa using h

private theorem neg_apply_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x : ℝ}
    (hx : x ∈ U)
    (t : ℝ) : φ (-t) (φ t x) = x := by
  rw [← hφ.add_apply hg hx, neg_add_cancel, hφ.map_zero x hx]

private theorem apply_neg_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x : ℝ}
    (hx : x ∈ U)
    (t : ℝ) : φ t (φ (-t) x) = x := by
  rw [← hφ.add_apply hg hx, add_neg_cancel, hφ.map_zero x hx]

/-- **Uniqueness of the flow.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$ and let $\varphi$, $\psi$ be flows of $x' = g(x)$ on $U$: for every
$x \in U$, $\varphi_0(x) = \psi_0(x) = x$, $\varphi_t(x), \psi_t(x) \in U$ and the derivatives in
$t$ are $g(\varphi_t(x))$ and $g(\psi_t(x))$, at every real $t$. Then $\varphi_t(x) = \psi_t(x)$
for every $x \in U$ and every real $t$.

Source: derived here. -/
theorem unique {ψ : ℝ → ℝ → ℝ} (hφ : IsFlowOn g U φ) (hψ : IsFlowOn g U ψ)
    (hg : LipschitzOnWith K g U) {x : ℝ} (hx : x ∈ U) (t : ℝ) : φ t x = ψ t x := by
  have := hφ.eq_of_hasDerivAt hg (y := fun s => ψ s x) (hψ.hasDerivAt x hx)
    (fun s => hψ.mapsTo s hx) 0 t
  simp only [sub_zero, hψ.map_zero x hx] at this
  exact this.symm

/-- **The time maps of the flow are increasing.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz
on $U \subseteq \mathbb{R}$ and let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$). Then for every real $t$ the map $x \mapsto \varphi_t(x)$ is strictly increasing on $U$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3,
p. 8)][girel2018impulsive], which states it for the time-$\omega$ map with $\omega > 0$. -/
theorem strictMonoOn (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) (t : ℝ) :
    StrictMonoOn (φ t) U := by
  intro x hx y hy hxy
  by_contra hle
  rw [not_lt] at hle
  have hcont : ContinuousOn (fun s => φ s y - φ s x) (uIcc 0 t) :=
    ((hφ.continuous_apply hy).sub (hφ.continuous_apply hx)).continuousOn
  have h0 : (0 : ℝ) ∈ uIcc ((fun s => φ s y - φ s x) 0) ((fun s => φ s y - φ s x) t) := by
    simp only [hφ.map_zero x hx, hφ.map_zero y hy]
    rw [mem_uIcc]
    right
    constructor <;> linarith
  obtain ⟨s, -, hs0⟩ := intermediate_value_uIcc hcont h0
  have hxs : φ s x = φ s y := by simp only at hs0; linarith
  have := congrArg (φ (-s)) hxs
  rw [hφ.neg_apply_apply hg hx, hφ.neg_apply_apply hg hy] at this
  exact (ne_of_lt hxy) this

private theorem injOn (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) (t : ℝ) :
    InjOn (φ t) U :=
  (hφ.strictMonoOn hg t).injOn

/-- **The time maps of the flow are bijections.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz
on $U \subseteq \mathbb{R}$ and let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$). Then for every real $t$ the map $x \mapsto \varphi_t(x)$ is a bijection from $U$ onto
$U$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3,
p. 8)][girel2018impulsive], which states it for the time-$\omega$ map with $\omega > 0$. -/
theorem bijOn (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) (t : ℝ) :
    BijOn (φ t) U U :=
  ⟨hφ.mapsTo t, hφ.injOn hg t, fun y hy =>
    ⟨φ (-t) y, hφ.mapsTo _ hy, hφ.apply_neg_apply hg hy t⟩⟩

private theorem dist_le (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x y : ℝ} (hx : x ∈ U)
    (hy : y ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ t x) (φ t y) ≤ dist x y * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => g) (s := fun _ => U) (K := K)
    (f := fun s => φ s x) (g := fun s => φ s y) (a := 0) (b := t) (δ := dist x y)
    (fun _ _ => hg) (hφ.continuous_apply hx).continuousOn
    (fun s _ => (hφ.hasDerivAt x hx s).hasDerivWithinAt) (fun s _ => hφ.mapsTo s hx)
    (hφ.continuous_apply hy).continuousOn
    (fun s _ => (hφ.hasDerivAt y hy s).hasDerivWithinAt) (fun s _ => hφ.mapsTo s hy)
    (by simp [hφ.map_zero x hx, hφ.map_zero y hy]) t ⟨ht, le_rfl⟩
  simpa using this

private theorem neg_time (hφ : IsFlowOn g U φ) : IsFlowOn (fun x => -g x) U (fun t => φ (-t)) where
  map_zero x hx := by simpa using hφ.map_zero x hx
  mapsTo t := hφ.mapsTo (-t)
  hasDerivAt x hx t := by
    have := (hφ.hasDerivAt x hx (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this

private theorem dist_le_neg (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x y : ℝ}
    (hx : x ∈ U)
    (hy : y ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ (-t) x) (φ (-t) y) ≤ dist x y * Real.exp (K * t) := by
  have hg' : LipschitzOnWith K (fun x => -g x) U :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      simpa [dist_neg_neg] using hg.dist_le_mul a ha b hb
  exact hφ.neg_time.dist_le hg' hx hy ht

private theorem dist_le_dist_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x y : ℝ}
    (hx : x ∈ U) (hy : y ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    dist x y ≤ dist (φ t x) (φ t y) * Real.exp (K * t) := by
  have := hφ.dist_le_neg hg (hφ.mapsTo t hx) (hφ.mapsTo t hy) ht
  rwa [hφ.neg_apply_apply hg hx, hφ.neg_apply_apply hg hy] at this

private theorem continuousOn_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {t : ℝ}
    (ht : 0 ≤ t) : ContinuousOn (φ t) U :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨Real.exp (K * t), (Real.exp_pos _).le⟩)
    fun x hx y hy => by
      change _ ≤ Real.exp (K * t) * dist x y
      rw [mul_comm]
      exact hφ.dist_le hg hx hy ht).continuousOn

private theorem apply_eq_self_of_eq_zero (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x : ℝ}
    (hx : x ∈ U) (h0 : g x = 0) (t : ℝ) : φ t x = x := by
  have := hφ.eq_of_hasDerivAt hg (y := fun _ => x)
    (fun s => by simpa [h0] using hasDerivAt_const s x)
    (fun _ => hx) 0 t
  rw [sub_zero] at this
  exact this.symm

private theorem apply_nat_mul_ne (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x h : ℝ}
    (hx : x ∈ U) (hne : φ h x ≠ x) {n : ℕ} (hn : 0 < n) : φ (n * h) x ≠ x := by
  have hstep : ∀ j : ℕ, φ ((j + 1 : ℕ) * h) x = φ (j * h) (φ h x) := fun j => by
    rw [← hφ.add_apply hg hx]; congr 1; push_cast; ring
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hanti : StrictAnti fun j : ℕ => φ (j * h) x := by
      apply strictAnti_nat_of_succ_lt
      intro j
      rw [hstep j]
      exact hφ.strictMonoOn hg _ (hφ.mapsTo _ hx) hx hlt
    have := hanti hn
    simp only [Nat.cast_zero, zero_mul, hφ.map_zero x hx] at this
    exact ne_of_lt this
  · have hmono : StrictMono fun j : ℕ => φ (j * h) x := by
      apply strictMono_nat_of_lt_succ
      intro j
      rw [hstep j]
      exact hφ.strictMonoOn hg _ hx (hφ.mapsTo _ hx) hlt
    have := hmono hn
    simp only [Nat.cast_zero, zero_mul, hφ.map_zero x hx] at this
    exact ne_of_gt this

private theorem apply_eq_zero_of_apply_eq (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    {x T : ℝ}
    (hx : x ∈ U) (hT : 0 < T) (hret : φ T x = x) : g x = 0 := by
  by_contra hne
  have hd := hφ.hasDerivAt x hx 0
  rw [hφ.map_zero x hx] at hd
  have hslope := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), φ h x ≠ x := by
    have := hslope.eventually (isOpen_ne.mem_nhds hne)
    filter_upwards [this] with h hh
    simp only [zero_add, smul_eq_mul, hφ.map_zero x hx] at hh
    intro heq
    rw [heq, sub_self, mul_zero] at hh
    exact hh rfl
  have htend : Tendsto (fun n : ℕ => T / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := tendsto_const_nhds (x := T).div_atTop (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using this
    · change 0 < T / ((n : ℝ) + 1)
      positivity
  obtain ⟨n, hn⟩ := (htend.eventually hev).exists
  have := hφ.apply_nat_mul_ne hg hx hn (Nat.succ_pos n)
  have heq : ((n + 1 : ℕ) : ℝ) * (T / ((n : ℝ) + 1)) = T := by
    push_cast; field_simp
  rw [heq] at this
  exact this hret

end IsFlowOn

private theorem isFlowOn_univ_of_lipschitzWith (hg : LipschitzWith K g) :
    ∃ φ : ℝ → ℝ → ℝ, IsFlowOn g univ φ := by
  have h := fun x₀ : ℝ =>
    (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => g) 0 x₀ K (hg.continuous.comp continuous_snd) (fun _ => hg)).exists
  choose y hy0 hy using h
  exact ⟨fun t x => y x t, fun x _ => hy0 x, fun t x _ => trivial, fun x _ t => hy x t⟩

private theorem IsAdmissibleDomain.isClosed (hU : IsAdmissibleDomain g U) : IsClosed U := by
  rcases hU with rfl | ⟨-, rfl | rfl⟩
  · exact isClosed_univ
  · exact isClosed_Ici
  · exact isClosed_Iic

/-- **Admissible state spaces are stable under nonnegative scaling.** Let
$g : \mathbb{R} \to \mathbb{R}$ and $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$
and $U$ is $[0, \infty)$ or $(-\infty, 0]$. Then $c\,x \in U$ for every real $c \ge 0$ and every
$x \in U$; in particular $(1 + \alpha)\,x \in U$ for every $\alpha > -1$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2,
p. 4)][girel2018impulsive], which states it for $c = 1 + \alpha$ with $\alpha > -1$. -/
theorem IsAdmissibleDomain.mul_mem (hU : IsAdmissibleDomain g U) {c x : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ U) : c * x ∈ U := by
  rcases hU with rfl | ⟨-, rfl | rfl⟩
  · trivial
  · exact mul_nonneg hc hx
  · exact mul_nonpos_of_nonneg_of_nonpos hc hx

/-- **The flow of the equation without impulses.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz
on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$. Then $x' = g(x)$ has a flow on $U$: a map
$\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, written $\varphi_t(x)$, with
$\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, p. 4;
Proposition 1, p. 5)][girel2018impulsive], which states that the solutions of $x' = g(x)$ starting
in $U$ exist for all $t \ge 0$ and stay in $U$; the ATLAS roadmap page *Periodic solutions of a
scalar impulsive differential equation* states that the flow is defined for all times. -/
theorem exists_isFlowOn (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U) :
    ∃ φ : ℝ → ℝ → ℝ, IsFlowOn g U φ := by
  -- Global existence for a globally Lipschitz field (`isFlowOn_univ_of_lipschitzWith`, from
  -- `MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`), applied on a half-line `U` to
  -- `g` extended by `g 0` outside `U`.
  rcases hU with rfl | ⟨hg0, rfl | rfl⟩
  · exact isFlowOn_univ_of_lipschitzWith (lipschitzOnWith_univ.1 hg)
  · -- extend `g` by `g 0` to the left of `0`
    have hext : LipschitzWith K fun x => g (max x 0) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      calc dist (g (max a 0)) (g (max b 0)) ≤ K * dist (max a 0) (max b 0) :=
            hg.dist_le_mul _ (le_max_right a 0) _ (le_max_right b 0)
        _ ≤ K * dist a b := by
            gcongr
            simpa [Real.dist_eq] using abs_max_sub_max_le_abs a b 0
    obtain ⟨φ, hφ⟩ := isFlowOn_univ_of_lipschitzWith hext
    have hlip := lipschitzOnWith_univ.2 hext
    have h0 : ∀ t, φ t 0 = 0 := hφ.apply_eq_self_of_eq_zero hlip trivial (by simpa using hg0)
    have hnn : ∀ x : ℝ, 0 ≤ x → ∀ t, 0 ≤ φ t x := by
      intro x hx t
      rcases hx.eq_or_lt with rfl | hx
      · rw [h0]
      · have := hφ.strictMonoOn hlip t trivial trivial hx
        rw [h0] at this
        exact this.le
    refine ⟨φ, fun x _ => hφ.map_zero x trivial, fun t x hx => hnn x hx t, fun x hx t => ?_⟩
    have := hφ.hasDerivAt x trivial t
    simpa [max_eq_left (hnn x hx t)] using this
  · -- extend `g` by `g 0` to the right of `0`
    have hext : LipschitzWith K fun x => g (min x 0) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      calc dist (g (min a 0)) (g (min b 0)) ≤ K * dist (min a 0) (min b 0) :=
            hg.dist_le_mul _ (min_le_right a 0) _ (min_le_right b 0)
        _ ≤ K * dist a b := by
            gcongr
            have := abs_min_sub_min_le_max a 0 b 0
            simpa [Real.dist_eq] using this
    obtain ⟨φ, hφ⟩ := isFlowOn_univ_of_lipschitzWith hext
    have hlip := lipschitzOnWith_univ.2 hext
    have h0 : ∀ t, φ t 0 = 0 := hφ.apply_eq_self_of_eq_zero hlip trivial (by simpa using hg0)
    have hnp : ∀ x : ℝ, x ≤ 0 → ∀ t, φ t x ≤ 0 := by
      intro x hx t
      rcases hx.eq_or_lt with rfl | hx
      · rw [h0]
      · have := hφ.strictMonoOn hlip t trivial trivial hx
        rw [h0] at this
        exact this.le
    refine ⟨φ, fun x _ => hφ.map_zero x trivial, fun t x hx => hnp x hx t, fun x hx t => ?_⟩
    have := hφ.hasDerivAt x trivial t
    simpa [min_eq_left (hnp x hx t)] using this

/-! ### The impulsive equation and its solution -/

/-- **Explicit solution of the scalar impulsive equation.** For
$\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, written $\varphi_t(x)$, and reals $\omega$,
$\alpha$, $X_0$: let $F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and for
real $t$ let $k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and
$k(t) = 0$ otherwise.
The value at $t$ is $\varphi_{t - k(t)\,\omega}\big(F^{k(t)}(X_0)\big)$.

Source: introduced here, for the solution $X(\cdot\,; X_0, \alpha)$ of [S. Girel and F. Crauste,
*Existence and stability of periodic solutions of an impulsive differential equation and application
to CD8 T-cell differentiation* (Section 2, Definition 1, pp. 4–5, with (H3) and (H4),
p. 6)][girel2018impulsive], which is defined there as a function on $[0, \infty)$ satisfying
Definition 1 for the impulse times $k\omega$, $k \ge 1$, and the impulse size $\alpha$. -/
noncomputable def impulsiveSolution (φ : ℝ → ℝ → ℝ) (ω α X₀ t : ℝ) : ℝ :=
  φ (t - ⌊t / ω⌋₊ * ω) ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] X₀)

-- Unfolds `impulsiveSolution`.
theorem impulsiveSolution_def (φ : ℝ → ℝ → ℝ) (ω α X₀ t : ℝ) :
    impulsiveSolution φ ω α X₀ t =
      φ (t - ⌊t / ω⌋₊ * ω) ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] X₀) := by
  unfold impulsiveSolution
  rfl

/-- **Solution of the scalar impulsive equation with periodic impulses.** For
$g : \mathbb{R} \to \mathbb{R}$, $U \subseteq \mathbb{R}$ and reals $\omega$, $\alpha$, $X_0$, a
function $X : \mathbb{R} \to \mathbb{R}$ satisfies the conditions below; for $\omega > 0$ they say
that $X$ solves $X' = g(X)$ off the times $k\omega$, $X(k\omega^+) = (1 + \alpha)\,X(k\omega^-)$ for
$k \ge 1$ and $X(0) = X_0$, on $[0, \infty)$ with values in $U$:

* $X(0) = X_0$, and $X(t) \in U$ for every $t \ge 0$;
* $X$ has derivative $g(X(t))$ at every $t > 0$ that is not of the form $k\omega$ with $k \ge 1$ an
  integer;
* $X$ is right-continuous at $k\omega$ for every integer $k \ge 0$;
* for every integer $k \ge 1$, $X$ has a left limit $L$ at $k\omega$ and
  $X(k\omega) = (1 + \alpha) L$.

Source: introduced here, for Definition 1 of [S. Girel and F. Crauste, *Existence and stability of
periodic solutions of an impulsive differential equation and application to CD8 T-cell
differentiation* (Section 2, pp. 4–5)][girel2018impulsive] with the impulse times $k\omega$ and the
impulse size $\alpha$ ((H3) and (H4), p. 6), which is stated there with absolute continuity of $X$
on $[0, \tau_1)$ and on each $(\tau_k, \tau_{k+1})$, right and left limits at each $\tau_k$ with
$X(\tau_k^+) = X(\tau_k)$, and $X$ satisfying the equation. -/
structure IsImpulsiveSolution (g : ℝ → ℝ) (U : Set ℝ) (ω α X₀ : ℝ) (X : ℝ → ℝ) : Prop where
  /-- The initial value. -/
  initial : X 0 = X₀
  /-- The values on $[0, \infty)$ lie in $U$. -/
  mem : ∀ t, 0 ≤ t → X t ∈ U
  /-- The equation $X' = g(X)$ off the impulse times. -/
  hasDerivAt : ∀ t, 0 < t → (∀ k : ℕ, t ≠ (k + 1) * ω) → HasDerivAt X (g (X t)) t
  /-- Right continuity at $0$ and at the impulse times. -/
  continuousWithinAt : ∀ k : ℕ, ContinuousWithinAt X (Ici (k * ω)) (k * ω)
  /-- The impulse: the left limit at $(k + 1)\omega$ is multiplied by $1 + \alpha$. -/
  jump : ∀ k : ℕ, ∃ L, Tendsto X (𝓝[<] ((k + 1) * ω)) (𝓝 L) ∧ X ((k + 1) * ω) = (1 + α) * L

section Solution

variable {ω α X₀ : ℝ}

private theorem floor_div_eq (hω : 0 < ω) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsω : s < ω) :
    ⌊(k * ω + s) / ω⌋₊ = k := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hω]; linarith
  · rw [div_lt_iff₀ hω]; linarith

private theorem mem_Ico_floor (hω : 0 < ω) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Ico (⌊t / ω⌋₊ * ω) ((⌊t / ω⌋₊ + 1) * ω) := by
  have e : t / ω * ω = t := div_mul_cancel₀ t hω.ne'
  have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hω.le)) hω.le
  have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / ω)) hω
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

private theorem floor_eq_of_mem_Ico (hω : 0 < ω) {k : ℕ} {t : ℝ} (ht : t ∈ Ico (k * ω)
    ((k + 1) * ω)) :
    ⌊t / ω⌋₊ = k := by
  have h := floor_div_eq (s := t - k * ω) hω k (by linarith [ht.1]) (by linarith [ht.2])
  rwa [add_sub_cancel] at h

private theorem impulsiveSolution_eq_of_mem_Ico (hω : 0 < ω) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico (k * ω) ((k + 1) * ω)) :
    impulsiveSolution φ ω α X₀ t = φ (t - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
  simp only [impulsiveSolution, floor_eq_of_mem_Ico hω ht]

private theorem impulsiveSolution_add (hω : 0 < ω) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsω : s < ω) :
    impulsiveSolution φ ω α X₀ (k * ω + s) = φ s ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
  rw [impulsiveSolution_eq_of_mem_Ico hω k ⟨by linarith, by linarith⟩, add_sub_cancel_left]

private theorem iterate_mem (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) (k : ℕ) : (fun x => (1 + α) * φ ω x)^[k] X₀ ∈ U := by
  induction k with
  | zero => simpa using hX₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hU.mul_mem (by linarith) (hφ.mapsTo ω ih)

/-- **Values at the impulse times.** Let $g : \mathbb{R} \to \mathbb{R}$ and
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then $X(k\omega) = F^k(X_0)$ for every $k \in \mathbb{N}$.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*; the
case $k = 1$ is (7) of [S. Girel and F. Crauste, *Existence and stability of periodic solutions of
an impulsive differential equation and application to CD8 T-cell differentiation* (Section 3,
p. 7)][girel2018impulsive]. -/
theorem impulsiveSolution_nat_mul (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) (k : ℕ) :
    impulsiveSolution φ ω α X₀ (k * ω) = (fun x => (1 + α) * φ ω x)^[k] X₀ := by
  have := impulsiveSolution_add (φ := φ) (α := α) (X₀ := X₀) hω k le_rfl hω
  rw [add_zero] at this
  rw [this, hφ.map_zero _ (iterate_mem (ω := ω) hU hφ hα hX₀ k)]

private theorem impulsiveSolution_mem (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    impulsiveSolution φ ω α X₀ t ∈ U := by
  rw [impulsiveSolution_eq_of_mem_Ico hω _ (mem_Ico_floor hω ht)]
  exact hφ.mapsTo _ (iterate_mem (ω := ω) hU hφ hα hX₀ _)

private theorem impulsiveSolution_eventuallyEq (hω : 0 < ω) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (k * ω) ((k + 1) * ω)) :
    impulsiveSolution φ ω α X₀ =ᶠ[𝓝 t]
      fun u => φ (u - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact impulsiveSolution_eq_of_mem_Ico hω k (Ioo_subset_Ico_self hu)

private theorem hasDerivAt_impulsiveSolution (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (k * ω) ((k + 1) * ω)) :
    HasDerivAt (impulsiveSolution φ ω α X₀) (g (impulsiveSolution φ ω α X₀ t)) t := by
  have heq := impulsiveSolution_eventuallyEq (φ := φ) (α := α) (X₀ := X₀) hω k ht
  have hd := (hφ.hasDerivAt _ (iterate_mem (ω := ω) hU hφ hα hX₀ k) (t - k * ω)).comp_sub_const
    t (k * ω)
  rw [heq.eq_of_nhds]
  exact hd.congr_of_eventuallyEq heq

/-- **The solution is right-continuous.** Let $g : \mathbb{R} \to \mathbb{R}$ and
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then $X$ is right-continuous at every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Definition 1 (ii),
p. 4, and Proposition 1, p. 5)][girel2018impulsive]. -/
theorem continuousWithinAt_impulsiveSolution (hU : IsAdmissibleDomain g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (impulsiveSolution φ ω α X₀) (Ici t) t := by
  have hmem := mem_Ico_floor hω ht
  set k := ⌊t / ω⌋₊
  have heq : impulsiveSolution φ ω α X₀ =ᶠ[𝓝[≥] t]
      fun u => φ (u - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
    filter_upwards [Ico_mem_nhdsGE hmem.2] with u hu
    exact impulsiveSolution_eq_of_mem_Ico hω k ⟨hmem.1.trans hu.1, hu.2⟩
  have hc : ContinuousAt (fun u => φ (u - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀)) t :=
    ((hφ.continuous_apply (iterate_mem (ω := ω) hU hφ hα hX₀ k)).comp
      (continuous_sub_right _)).continuousAt
  exact hc.continuousWithinAt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin (mem_Ici.2 le_rfl))

private theorem tendsto_impulsiveSolution_nhdsLT (hω : 0 < ω) (hφ : IsFlowOn g U φ)
    (hU : IsAdmissibleDomain g U) (hα : -1 < α) (hX₀ : X₀ ∈ U) (k : ℕ) :
    Tendsto (impulsiveSolution φ ω α X₀) (𝓝[<] ((k + 1) * ω))
      (𝓝 (φ ω ((fun x => (1 + α) * φ ω x)^[k] X₀))) := by
  have hlt : (k : ℝ) * ω < (k + 1) * ω := by nlinarith
  have heq : impulsiveSolution φ ω α X₀ =ᶠ[𝓝[<] ((k + 1) * ω)]
      fun u => φ (u - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
    exact impulsiveSolution_eq_of_mem_Ico hω k (Ioo_subset_Ico_self hu)
  have hc := ((hφ.continuous_apply (iterate_mem (ω := ω) hU hφ hα hX₀ k)).comp
    (continuous_sub_right ((k : ℝ) * ω))).tendsto ((k + 1) * ω)
  have hval : ((k : ℝ) + 1) * ω - k * ω = ω := by ring
  simp only [Function.comp_def, hval] at hc
  exact (hc.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- **Existence of the solution.** Let $g : \mathbb{R} \to \mathbb{R}$ and $U \subseteq \mathbb{R}$,
where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a
flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and
$\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every real $t$); let
$\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let $F(x) = (1 + \alpha)\,\varphi_\omega(x)$,
with $k$-th iterate $F^k$, and let $X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for
$k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. Then $X$ solves the impulsive equation on
$[0, \infty)$ with values in $U$: $X(0) = X_0$, $X(t) \in U$ for $t \ge 0$, $X$ has derivative
$g(X(t))$ at every $t > 0$ that is not of the form $k\omega$ with $k \ge 1$ an integer, $X$ is
right-continuous at every $k\omega$ with $k \ge 0$, and for every $k \ge 1$ the left limit $L$ of
$X$ at $k\omega$ exists and $X(k\omega) = (1 + \alpha) L$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Proposition 1,
p. 5)][girel2018impulsive], which states the existence of a solution in the sense of its
Definition 1. -/
theorem isImpulsiveSolution_impulsiveSolution (hU : IsAdmissibleDomain g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    IsImpulsiveSolution g U ω α X₀ (impulsiveSolution φ ω α X₀) where
  initial := by
    have := impulsiveSolution_nat_mul hU hφ hω hα hX₀ 0
    simpa using this
  mem t ht := impulsiveSolution_mem hU hφ hω hα hX₀ ht
  hasDerivAt t ht hne := by
    have hmem := mem_Ico_floor hω ht.le
    refine hasDerivAt_impulsiveSolution hU hφ hω hα hX₀ _ ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
    intro heq
    rcases Nat.eq_zero_or_eq_succ_pred ⌊t / ω⌋₊ with h0 | hs
    · rw [h0] at heq; simp at heq; linarith
    · rw [hs] at heq
      exact hne _ (by rw [← heq]; push_cast; ring)
  continuousWithinAt k := by
    exact continuousWithinAt_impulsiveSolution hU hφ hω hα hX₀ (by positivity)
  jump k := by
    refine ⟨_, tendsto_impulsiveSolution_nhdsLT hω hφ hU hα hX₀ k, ?_⟩
    have := impulsiveSolution_nat_mul hU hφ hω hα hX₀ (k + 1)
    push_cast at this
    rw [this, Function.iterate_succ_apply']

private theorem eq_flow_of_hasDerivAt_Ioo (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    {Y : ℝ → ℝ} {a b : ℝ} (hY : ∀ u ∈ Ioo a b, HasDerivAt Y (g (Y u)) u)
    (hYU : ∀ u ∈ Ico a b, Y u ∈ U) (hcont : ContinuousWithinAt Y (Ici a) a) :
    ∀ u ∈ Ico a b, Y u = φ (u - a) (Y a) := by
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hau
  · simp [hφ.map_zero _ (hYU _ hu)]
  · have huU := hYU u hu
    have hz : ∀ v ∈ Ioo a b, Y v = φ (v - u) (Y u) := by
      have := ODE_solution_unique_of_mem_Ioo (v := fun _ => g) (s := fun _ => U) (K := K)
        (t₀ := u) (f := Y) (g := fun v => φ (v - u) (Y u)) (fun _ _ => hg) ⟨hau, hu.2⟩
        (fun v hv => ⟨hY v hv, hYU v (Ioo_subset_Ico_self hv)⟩)
        (fun v hv => ⟨(hφ.hasDerivAt _ huU (v - u)).comp_sub_const v u, hφ.mapsTo _ huU⟩)
        (by simp [hφ.map_zero _ huU])
      exact this
    have h1 : Tendsto Y (𝓝[>] a) (𝓝 (Y a)) := (hcont.mono Ioi_subset_Ici_self).tendsto
    have h2 : Tendsto (fun v => φ (v - u) (Y u)) (𝓝[>] a) (𝓝 (φ (a - u) (Y u))) :=
      (((hφ.continuous_apply huU).comp (continuous_sub_right u)).tendsto a).mono_left
        nhdsWithin_le_nhds
    have h3 : Y =ᶠ[𝓝[>] a] fun v => φ (v - u) (Y u) := by
      filter_upwards [Ioo_mem_nhdsGT (hau.trans hu.2)] with v hv using hz v hv
    have hYa : Y a = φ (a - u) (Y u) := tendsto_nhds_unique (h1.congr' h3) h2
    rw [hYa, ← hφ.add_apply hg huU]
    simp [hφ.map_zero _ huU]

/-- **Uniqueness of the solution.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. If
$Y : \mathbb{R} \to \mathbb{R}$ satisfies $Y(0) = X_0$, $Y(t) \in U$ for $t \ge 0$, has derivative
$g(Y(t))$ at every $t > 0$ that is not of the form $k\omega$ with $k \ge 1$ an integer, is
right-continuous at every $k\omega$ with $k \ge 0$, and for every $k \ge 1$ has a left limit $L$ at
$k\omega$ with $Y(k\omega) = (1 + \alpha) L$, then $Y(t) = X(t)$ for every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Proposition 1,
p. 5)][girel2018impulsive], which states the uniqueness of the solution in the sense of its
Definition 1. -/
theorem IsImpulsiveSolution.eqOn_impulsiveSolution (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) {Y : ℝ → ℝ}
    (hY : IsImpulsiveSolution g U ω α X₀ Y) :
    EqOn Y (impulsiveSolution φ ω α X₀) (Ici 0) := by
  set x := fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀ with hx
  have hpiece : ∀ k : ℕ, Y (k * ω) = x k →
      ∀ u ∈ Ico ((k : ℝ) * ω) ((k + 1) * ω), Y u = φ (u - k * ω) (x k) := by
    intro k hk u hu
    have hk0 : (0 : ℝ) ≤ k * ω := by positivity
    have h := eq_flow_of_hasDerivAt_Ioo hφ hg (Y := Y) (a := k * ω) (b := (k + 1) * ω)
      (fun v hv => hY.hasDerivAt v (hk0.trans_lt hv.1) fun j hj => by
        have h1 : (k : ℝ) < j + 1 := by
          have := hv.1; rw [hj] at this; exact lt_of_mul_lt_mul_right this hω.le
        have h2 : (j : ℝ) + 1 < k + 1 := by
          have := hv.2; rw [hj] at this; exact lt_of_mul_lt_mul_right this hω.le
        have h1' : k < j + 1 := by exact_mod_cast h1
        have h2' : j + 1 < k + 1 := by exact_mod_cast h2
        omega)
      (fun v hv => hY.mem v (hk0.trans hv.1)) (hY.continuousWithinAt k) u hu
    rw [h, hk]
  have hval : ∀ k : ℕ, Y (k * ω) = x k := by
    intro k
    induction k with
    | zero => simpa [hx] using hY.initial
    | succ k ih =>
      obtain ⟨L, hL, hjump⟩ := hY.jump k
      have hlt : (k : ℝ) * ω < (k + 1) * ω := by nlinarith
      have heq : Y =ᶠ[𝓝[<] ((k + 1) * ω)] fun u => φ (u - k * ω) (x k) := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
        exact hpiece k ih u (Ioo_subset_Ico_self hu)
      have hc := ((hφ.continuous_apply (iterate_mem (ω := ω) hU hφ hα hX₀ k)).comp
        (continuous_sub_right ((k : ℝ) * ω))).tendsto ((k + 1) * ω)
      have hv : ((k : ℝ) + 1) * ω - k * ω = ω := by ring
      simp only [Function.comp_def, hv] at hc
      have hL' : L = φ ω (x k) :=
        tendsto_nhds_unique hL ((hc.mono_left nhdsWithin_le_nhds).congr' heq.symm)
      push_cast
      rw [hjump, hL', hx]
      simp only [Function.iterate_succ_apply']
  intro t ht
  have hmem := mem_Ico_floor hω ht
  rw [hpiece _ (hval _) t hmem, impulsiveSolution_eq_of_mem_Ico hω _ hmem]

/-- **The solution is absolutely continuous between the impulses.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then for every $k \in \mathbb{N}$ and every $t$ with $k\omega \le t < (k + 1)\omega$, $X$ is
absolutely continuous on $[k\omega, t]$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Definition 1 (i),
p. 4, and Proposition 1, p. 5)][girel2018impulsive]. -/
theorem absolutelyContinuousOnInterval_impulsiveSolution (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) (k : ℕ) {t : ℝ} (ht : t ∈ Ico (k * ω) ((k + 1) * ω)) :
    AbsolutelyContinuousOnInterval (impulsiveSolution φ ω α X₀) (k * ω) t := by
  have hxkU := iterate_mem (ω := ω) hU hφ hα hX₀ k
  set xk := (fun x => (1 + α) * φ ω x)^[k] X₀
  have hcont : ContinuousOn (fun u => g (φ (u - k * ω) xk)) (Icc (k * ω) t) :=
    hg.continuousOn.comp ((hφ.continuous_apply hxkU).comp (continuous_sub_right _)).continuousOn
      (fun u _ => hφ.mapsTo _ hxkU)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hlip : LipschitzOnWith (Real.toNNReal C) (fun u => φ (u - k * ω) xk) (Icc (k * ω) t) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun u _ => ((hφ.hasDerivAt xk hxkU (u - k * ω)).comp_sub_const u (k * ω)).hasDerivWithinAt)
      (fun u hu => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact le_max_of_le_left (hC u hu))
  have heq : EqOn (impulsiveSolution φ ω α X₀) (fun u => φ (u - k * ω) xk) (Icc (k * ω) t) :=
    fun u hu => impulsiveSolution_eq_of_mem_Ico hω k ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal C)
  rw [uIcc_of_le ht.1]
  intro u hu v hv
  rw [heq hu, heq hv]
  exact hlip hu hv

end Solution

/-! ### Periodic solutions -/

section Periodic

variable {ω α X₀ : ℝ}

private theorem strictMono_iterate_of_lt {F : ℝ → ℝ} (hF : StrictMonoOn F U)
    (hFU : MapsTo F U U) {x : ℝ} (hx : x ∈ U) (hlt : x < F x) :
    StrictMono fun k : ℕ => F^[k] x := by
  apply strictMono_nat_of_lt_succ
  intro k
  induction k with
  | zero => simpa using hlt
  | succ k ih =>
    rw [Function.iterate_succ_apply' F (k + 1), Function.iterate_succ_apply' F k]
    rw [Function.iterate_succ_apply' F k] at ih
    exact hF (hFU.iterate k hx) (hFU (hFU.iterate k hx)) ih

private theorem strictAnti_iterate_of_gt {F : ℝ → ℝ} (hF : StrictMonoOn F U)
    (hFU : MapsTo F U U) {x : ℝ} (hx : x ∈ U) (hlt : F x < x) :
    StrictAnti fun k : ℕ => F^[k] x := by
  apply strictAnti_nat_of_succ_lt
  intro k
  induction k with
  | zero => simpa using hlt
  | succ k ih =>
    rw [Function.iterate_succ_apply' F (k + 1), Function.iterate_succ_apply' F k]
    rw [Function.iterate_succ_apply' F k] at ih
    exact hF (hFU (hFU.iterate k hx)) (hFU.iterate k hx) ih

/-- **The map sending the value after an impulse to the value after the next one is increasing.**
Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, let $\varphi$ be a
flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and
$\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every real $t$), and let
$\omega$ and $\alpha > -1$ be reals. Then $x \mapsto (1 + \alpha)\,\varphi_\omega(x)$ is strictly
increasing on $U$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Remark 1, p. 5, and
Section 3, p. 8)][girel2018impulsive], which states it for $\omega > 0$. -/
theorem strictMonoOn_stroboscopic (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    (hα : -1 < α) : StrictMonoOn (fun x => (1 + α) * φ ω x) U :=
  fun x hx y hy hxy => mul_lt_mul_of_pos_left (hφ.strictMonoOn hg ω hx hy hxy) (by linarith)

private theorem mapsTo_stroboscopic (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hα : -1 < α) : MapsTo (fun x => (1 + α) * φ ω x) U U :=
  fun _ hx => hU.mul_mem (by linarith) (hφ.mapsTo ω hx)

private theorem continuousOn_stroboscopic (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    (hω : 0 ≤ ω) : ContinuousOn (fun x => (1 + α) * φ ω x) U :=
  continuousOn_const.mul (hφ.continuousOn_apply hg hω)

private theorem impulsiveSolution_add_period_of_fixed (hω : 0 < ω) (hfix : (1 + α) * φ ω X₀ = X₀)
    {t : ℝ} (ht : 0 ≤ t) :
    impulsiveSolution φ ω α X₀ (t + ω) = impulsiveSolution φ ω α X₀ t := by
  have hit : ∀ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ = X₀ :=
    fun k => Function.iterate_fixed hfix k
  have hmem := mem_Ico_floor hω ht
  have hmem' : t + ω ∈ Ico (((⌊t / ω⌋₊ + 1 : ℕ) : ℝ) * ω) ((((⌊t / ω⌋₊ + 1 : ℕ) : ℝ) + 1) * ω) := by
    push_cast; constructor <;> nlinarith [hmem.1, hmem.2]
  rw [impulsiveSolution_eq_of_mem_Ico hω _ hmem', impulsiveSolution_eq_of_mem_Ico hω _ hmem,
    hit, hit]
  congr 1
  push_cast
  ring

private theorem dist_impulsiveSolution_le (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {X₀ Y₀ : ℝ} (hX₀ : X₀ ∈ U) (hY₀ : Y₀ ∈ U)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (impulsiveSolution φ ω α X₀ t) (impulsiveSolution φ ω α Y₀ t) ≤
      dist ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] X₀)
        ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] Y₀) * Real.exp (K * ω) := by
  have hmem := mem_Ico_floor hω ht
  rw [impulsiveSolution_eq_of_mem_Ico hω _ hmem, impulsiveSolution_eq_of_mem_Ico hω _ hmem]
  calc _ ≤ _ * Real.exp (K * (t - ⌊t / ω⌋₊ * ω)) :=
        hφ.dist_le hg (iterate_mem (ω := ω) hU hφ hα hX₀ _) (iterate_mem (ω := ω) hU hφ hα hY₀ _)
          (by linarith [hmem.1])
    _ ≤ _ := by
        gcongr
        linarith [hmem.2]

private theorem exists_abs_le_impulsiveSolution (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) (T : ℝ) :
    ∃ B, ∀ t ∈ Icc 0 T, |impulsiveSolution φ ω α X₀ t| ≤ B := by
  set N := ⌊T / ω⌋₊
  set S := ⋃ k ∈ Finset.range (N + 1),
    (fun s => φ s ((fun x => (1 + α) * φ ω x)^[k] X₀)) '' Icc 0 ω
  have hS : IsCompact S := (Finset.range (N + 1)).isCompact_biUnion fun k _ =>
    isCompact_Icc.image (hφ.continuous_apply (iterate_mem (ω := ω) hU hφ hα hX₀ k))
  obtain ⟨B, hB⟩ := hS.isBounded.exists_norm_le
  refine ⟨B, fun t ht => ?_⟩
  have hmem := mem_Ico_floor hω ht.1
  rw [impulsiveSolution_eq_of_mem_Ico hω _ hmem, ← Real.norm_eq_abs]
  apply hB
  refine mem_iUnion₂.2 ⟨⌊t / ω⌋₊, Finset.mem_range.2 ?_,
    ⟨t - ⌊t / ω⌋₊ * ω, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, rfl⟩⟩
  exact Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right ht.2 hω.le))

private theorem mul_flow_eq_of_periodic (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) {P : ℝ} (hP : 0 < P)
    (hper : ∀ t, 0 ≤ t → impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t) :
    (1 + α) * φ ω X₀ = X₀ := by
  -- If `X(ω) ≠ X(0)`, the values `X(kω)` are strictly monotone and bounded, so they converge to a
  -- point `L ∈ U` fixed by `F`; comparing `X(nP) = X₀` with the flow from `L` gives `X₀ = L`.
  set X := impulsiveSolution φ ω α X₀ with hXdef
  set F := fun x => (1 + α) * φ ω x with hF
  set x : ℕ → ℝ := fun k => F^[k] X₀ with hxdef
  have hxU : ∀ k, x k ∈ U := fun k => iterate_mem (ω := ω) hU hφ hα hX₀ k
  have hXx : ∀ k : ℕ, X (k * ω) = x k := impulsiveSolution_nat_mul hU hφ hω hα hX₀
  have hperN : ∀ n : ℕ, ∀ t, 0 ≤ t → X (t + n * P) = X t := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      push_cast
      rw [show t + (n + 1) * P = (t + n * P) + P by ring, hper _ (by positivity), ih t ht]
  by_contra hne
  obtain ⟨B, hB⟩ := exists_abs_le_impulsiveSolution hU hφ hω hα hX₀ P
  have hxB : ∀ k, |x k| ≤ B := by
    intro k
    rw [← hXx k]
    have hmem := mem_Ico_floor hP (t := k * ω) (by positivity)
    have h1 := hperN ⌊(k * ω) / P⌋₊ (k * ω - ⌊(k * ω) / P⌋₊ * P) (by linarith [hmem.1])
    rw [sub_add_cancel] at h1
    rw [h1]
    exact hB _ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hbddA : BddAbove (range x) := ⟨B, by rintro _ ⟨k, rfl⟩; exact (abs_le.1 (hxB k)).2⟩
  have hbddB : BddBelow (range x) := ⟨-B, by rintro _ ⟨k, rfl⟩; exact (abs_le.1 (hxB k)).1⟩
  have hx0 : x 0 = X₀ := rfl
  have hx1 : x 1 = F X₀ := rfl
  obtain ⟨L, hL, hLne⟩ : ∃ L, Tendsto x atTop (𝓝 L) ∧ L ≠ X₀ := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hanti := strictAnti_iterate_of_gt (strictMonoOn_stroboscopic hφ hg hα)
        (mapsTo_stroboscopic hU hφ hα) hX₀ h
      refine ⟨⨅ k, x k, tendsto_atTop_ciInf hanti.antitone hbddB, fun heq => ?_⟩
      have h1 : ⨅ k, x k ≤ x 1 := ciInf_le hbddB 1
      have h2 : x 1 < x 0 := hanti zero_lt_one
      rw [heq, hx0] at *
      linarith
    · have hmono := strictMono_iterate_of_lt (strictMonoOn_stroboscopic hφ hg hα)
        (mapsTo_stroboscopic hU hφ hα) hX₀ h
      refine ⟨⨆ k, x k, tendsto_atTop_ciSup hmono.monotone hbddA, fun heq => ?_⟩
      have h1 : x 1 ≤ ⨆ k, x k := le_ciSup hbddA 1
      have h2 : x 0 < x 1 := hmono zero_lt_one
      rw [heq, hx0] at *
      linarith
  have hLU : L ∈ U := hU.isClosed.mem_of_tendsto hL (Eventually.of_forall hxU)
  set kn : ℕ → ℕ := fun n => ⌊((n : ℝ) * P) / ω⌋₊ with hkn
  set sn : ℕ → ℝ := fun n => n * P - kn n * ω with hsn
  have hsn_mem : ∀ n, 0 ≤ sn n ∧ sn n < ω := fun n => by
    have := mem_Ico_floor hω (t := n * P) (by positivity)
    constructor
    · change 0 ≤ (n : ℝ) * P - kn n * ω
      linarith [this.1]
    · change (n : ℝ) * P - kn n * ω < ω
      linarith [this.2]
  have hX1 : ∀ (n j : ℕ), x j = φ (sn n) (x (kn n + j)) := by
    intro n j
    have h1 : X (j * ω + n * P) = X (j * ω) := hperN n _ (by positivity)
    rw [hXx j] at h1
    rw [← h1, show (j : ℝ) * ω + n * P = ((kn n + j : ℕ) : ℝ) * ω + sn n by
      simp only [hsn]; push_cast; ring]
    exact impulsiveSolution_add hω _ (hsn_mem n).1 (hsn_mem n).2
  have hfix : ∀ n, φ (sn n) L = L := by
    intro n
    have h1 : Tendsto (fun j => x (kn n + j)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega)
        (fun b => ⟨b, by omega⟩))
    have h2 : Tendsto (fun j => φ (sn n) (x (kn n + j))) atTop (𝓝 (φ (sn n) L)) :=
      ((hφ.continuousOn_apply hg (hsn_mem n).1) L hLU).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun j => hxU _⟩)
    have h3 : (fun j => φ (sn n) (x (kn n + j))) = x := funext fun j => (hX1 n j).symm
    rw [h3] at h2
    exact tendsto_nhds_unique h2 hL
  have hdist : ∀ n, dist X₀ L ≤ dist (x (kn n)) L * Real.exp (K * ω) := by
    intro n
    have h0 := hX1 n 0
    simp only [add_zero] at h0
    calc dist X₀ L = dist (φ (sn n) (x (kn n))) (φ (sn n) L) := by rw [hfix n, ← h0]; rfl
      _ ≤ dist (x (kn n)) L * Real.exp (K * sn n) := hφ.dist_le hg (hxU _) hLU (hsn_mem n).1
      _ ≤ dist (x (kn n)) L * Real.exp (K * ω) := by
          gcongr
          exact (hsn_mem n).2.le
  have hknt : Tendsto kn atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hP).atTop_div_const hω)
  have hlim : Tendsto (fun n => dist (x (kn n)) L * Real.exp (K * ω)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => dist (x k) L) atTop (𝓝 0) := by
      have := hL.dist (tendsto_const_nhds (x := L))
      rwa [dist_self] at this
    have := (h1.comp hknt).mul_const (Real.exp (K * ω))
    rwa [zero_mul] at this
  have hle : dist X₀ L ≤ 0 := ge_of_tendsto' hlim hdist
  exact hLne (dist_le_zero.1 hle).symm

private theorem impulsiveSolution_zero (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) : impulsiveSolution φ ω α X₀ 0 = X₀ := by
  have := impulsiveSolution_nat_mul hU hφ hω hα hX₀ 0
  simpa using this

private theorem impulsiveSolution_period (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    impulsiveSolution φ ω α X₀ ω = (1 + α) * φ ω X₀ := by
  have := impulsiveSolution_nat_mul hU hφ hω hα hX₀ 1
  simpa using this

/-- **The values at the impulse times increase when $X(\omega) > X(0)$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. If
$X(0) < X(\omega)$, then $k \mapsto X(k\omega)$ is strictly increasing on $\mathbb{N}$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Lemma 2 (i),
p. 6)][girel2018impulsive], which states it for $k \ge 1$. -/
theorem strictMono_impulsiveSolution_nat_mul (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) (h : impulsiveSolution φ ω α X₀ 0 < impulsiveSolution φ ω α X₀ ω) :
    StrictMono fun k : ℕ => impulsiveSolution φ ω α X₀ (k * ω) := by
  rw [impulsiveSolution_zero hU hφ hω hα hX₀, impulsiveSolution_period hU hφ hω hα hX₀] at h
  have := strictMono_iterate_of_lt (strictMonoOn_stroboscopic hφ hg hα)
    (mapsTo_stroboscopic hU hφ hα) hX₀ h
  simpa only [impulsiveSolution_nat_mul hU hφ hω hα hX₀] using this

/-- **The values at the impulse times decrease when $X(\omega) < X(0)$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. If
$X(\omega) < X(0)$, then $k \mapsto X(k\omega)$ is strictly decreasing on $\mathbb{N}$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Lemma 2 (i),
p. 6)][girel2018impulsive], which states it for $k \ge 1$. -/
theorem strictAnti_impulsiveSolution_nat_mul (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) (h : impulsiveSolution φ ω α X₀ ω < impulsiveSolution φ ω α X₀ 0) :
    StrictAnti fun k : ℕ => impulsiveSolution φ ω α X₀ (k * ω) := by
  rw [impulsiveSolution_zero hU hφ hω hα hX₀, impulsiveSolution_period hU hφ hω hα hX₀] at h
  have := strictAnti_iterate_of_gt (strictMonoOn_stroboscopic hφ hg hα)
    (mapsTo_stroboscopic hU hφ hα) hX₀ h
  simpa only [impulsiveSolution_nat_mul hU hφ hω hα hX₀] using this

/-- **The solution is $\omega$-periodic iff $X(\omega) = X(0)$.** Let
$g : \mathbb{R} \to \mathbb{R}$ and $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$
and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then $X(t + \omega) = X(t)$ for every $t \ge 0$ if and only if $X(\omega) = X(0)$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Lemma 2 (ii),
p. 6)][girel2018impulsive]. -/
theorem periodic_iff_apply_period_eq (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    (∀ t, 0 ≤ t → impulsiveSolution φ ω α X₀ (t + ω) = impulsiveSolution φ ω α X₀ t) ↔
      impulsiveSolution φ ω α X₀ ω = impulsiveSolution φ ω α X₀ 0 := by
  constructor
  · intro h
    simpa using h 0 le_rfl
  · intro h t ht
    rw [impulsiveSolution_zero hU hφ hω hα hX₀, impulsiveSolution_period hU hφ hω hα hX₀] at h
    exact impulsiveSolution_add_period_of_fixed hω h ht

/-- **The solution is periodic iff the impulse undoes the flow over one period.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then $X$ is periodic (that is, $X(t + P) = X(t)$ for every $t \ge 0$, for some $P > 0$) if and only
if $(1 + \alpha)\,\varphi_\omega(X_0) = X_0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, proof of
Proposition 4, p. 8)][girel2018impulsive]. -/
theorem periodic_iff_mul_flow_eq (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    (∃ P > 0, ∀ t, 0 ≤ t →
        impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t) ↔
      (1 + α) * φ ω X₀ = X₀ :=
  ⟨fun ⟨_, hP, hper⟩ => mul_flow_eq_of_periodic hU hg hφ hω hα hX₀ hP hper,
    fun h => ⟨ω, hω, fun _ ht => impulsiveSolution_add_period_of_fixed hω h ht⟩⟩

/-- **Periodicity criterion.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.

* If $\varphi_\omega(X_0) \ne 0$, then $X$ is periodic (that is, $X(t + P) = X(t)$ for every
  $t \ge 0$, for some $P > 0$) if and only if $\alpha = X_0 / \varphi_\omega(X_0) - 1$.
* If $\varphi_\omega(X_0) = 0$ and $g(0) = 0$, then $X(t) = 0$ for every $t \ge 0$.
* If $\varphi_\omega(X_0) = 0$ and $g(0) \ne 0$, then $X$ is not periodic: there is no $P > 0$ with
  $X(t + P) = X(t)$ for every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Proposition 4,
p. 8)][girel2018impulsive], where $X_0 / \varphi_\omega(X_0) - 1$ is $\Gamma_\omega(X_0)$ ((8),
p. 8). -/
theorem periodic_iff_eq_div_sub_one (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    (φ ω X₀ ≠ 0 → ((∃ P > 0, ∀ t, 0 ≤ t →
        impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t) ↔
        α = X₀ / φ ω X₀ - 1)) ∧
    (φ ω X₀ = 0 → g 0 = 0 → ∀ t, 0 ≤ t → impulsiveSolution φ ω α X₀ t = 0) ∧
    (φ ω X₀ = 0 → g 0 ≠ 0 → ¬ ∃ P > 0, ∀ t, 0 ≤ t →
        impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t) := by
  refine ⟨fun hne => ?_, fun h0 hg0 => ?_, fun h0 hg0 => ?_⟩
  · rw [periodic_iff_mul_flow_eq hU hg hφ hω hα hX₀]
    constructor
    · intro h
      rw [eq_sub_iff_add_eq, eq_div_iff hne, add_comm]
      exact h
    · intro h
      rw [h]
      field_simp
      ring
  · have h0U : (0 : ℝ) ∈ U := h0 ▸ hφ.mapsTo ω hX₀
    have hφ0 : ∀ t, φ t 0 = 0 := hφ.apply_eq_self_of_eq_zero hg h0U hg0
    have hX0 : X₀ = 0 := hφ.injOn hg ω hX₀ h0U (by rw [h0, hφ0])
    subst hX0
    intro t ht
    have hit : ∀ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] 0 = 0 :=
      fun k => Function.iterate_fixed (by simp [hφ0]) k
    rw [impulsiveSolution_eq_of_mem_Ico hω _ (mem_Ico_floor hω ht), hit, hφ0]
  · rw [periodic_iff_mul_flow_eq hU hg hφ hω hα hX₀, h0, mul_zero]
    intro hX0
    have h0' : φ ω 0 = 0 := by rw [← hX0] at h0; exact h0
    exact hg0 (hφ.apply_eq_zero_of_apply_eq hg (by rw [hX0]; exact hX₀) hω h0')

/-- **A nonconstant periodic solution has least period $\omega$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. If
$X$ is periodic (that is, $X(t + P) = X(t)$ for every $t \ge 0$, for some $P > 0$), and
$X(t) \ne X(0)$ for some $t \ge 0$, then $\omega$ is the least $P > 0$ with $X(t + P) = X(t)$ for
every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Proposition 3,
p. 6)][girel2018impulsive]. -/
theorem isLeast_period_of_periodic (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U)
    (hper : ∃ P > 0, ∀ t, 0 ≤ t →
      impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t)
    (hnc : ∃ t, 0 ≤ t ∧ impulsiveSolution φ ω α X₀ t ≠ impulsiveSolution φ ω α X₀ 0) :
    IsLeast {P | 0 < P ∧ ∀ t, 0 ≤ t →
      impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t} ω := by
  obtain ⟨P, hP, hper⟩ := hper
  have hfix := mul_flow_eq_of_periodic hU hg hφ hω hα hX₀ hP hper
  refine ⟨⟨hω, fun t ht => impulsiveSolution_add_period_of_fixed hω hfix ht⟩,
    fun P' ⟨hP', hper'⟩ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 := hper' 0 le_rfl
  have hXP' : impulsiveSolution φ ω α X₀ P' = φ P' X₀ := by
    have := impulsiveSolution_add (φ := φ) (α := α) (X₀ := X₀) hω 0 hP'.le hlt
    simpa using this
  have hX0 := impulsiveSolution_zero hU hφ hω hα hX₀
  have hret : φ P' X₀ = X₀ := by rw [zero_add, hXP', hX0] at h1; exact h1
  have hg0 : g X₀ = 0 := hφ.apply_eq_zero_of_apply_eq hg hX₀ hP' hret
  obtain ⟨t, ht, hne⟩ := hnc
  apply hne
  rw [hX0, impulsiveSolution_eq_of_mem_Ico hω _ (mem_Ico_floor hω ht),
    Function.iterate_fixed hfix, hφ.apply_eq_self_of_eq_zero hg hX₀ hg0]

end Periodic

/-! ### Convergence to periodic solutions -/

section Convergence

variable {ω α X₀ : ℝ}

private theorem fixed_of_tendsto_iterate (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) {L : ℝ}
    (hL : Tendsto (fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) atTop (𝓝 L)) :
    L ∈ U ∧ (1 + α) * φ ω L = L := by
  have hxU := iterate_mem (ω := ω) hU hφ hα hX₀
  have hLU : L ∈ U := hU.isClosed.mem_of_tendsto hL (Eventually.of_forall hxU)
  refine ⟨hLU, ?_⟩
  have h1 := ((continuousOn_stroboscopic (α := α) hφ hg hω.le) L hLU).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall hxU⟩)
  have h2 : ((fun x => (1 + α) * φ ω x) ∘ fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) =
      fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k + 1] X₀ :=
    funext fun k => by
      simp only [Function.comp_apply]
      exact (Function.iterate_succ_apply' (fun x => (1 + α) * φ ω x) k X₀).symm
  rw [h2] at h1
  exact tendsto_nhds_unique h1 (hL.comp (tendsto_add_atTop_nat 1))

private theorem tendsto_sub_of_tendsto_iterate (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) {L : ℝ} (hLU : L ∈ U) (hfix : (1 + α) * φ ω L = L)
    (hL : Tendsto (fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) atTop (𝓝 L)) :
    Tendsto (fun t => impulsiveSolution φ ω α X₀ t - impulsiveSolution φ ω α L t) atTop
      (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun t : ℝ => ⌊t / ω⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hω)
  have h1 : Tendsto (fun k => dist ((fun x => (1 + α) * φ ω x)^[k] X₀) L) atTop (𝓝 0) := by
    have := hL.dist (tendsto_const_nhds (x := L))
    rwa [dist_self] at this
  have h3 := (h1.comp h2).mul_const (Real.exp (K * ω))
  rw [zero_mul] at h3
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h3
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [sub_zero, ← dist_eq_norm]
  have := dist_impulsiveSolution_le hU hg hφ hω hα hX₀ hLU ht
  rwa [Function.iterate_fixed (f := fun x => (1 + α) * φ ω x) hfix] at this

private theorem le_impulsiveSolution_of_monotone (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U)
    (hmono : Monotone fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) :
    ∃ m, ∀ t, 0 ≤ t → m + ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] X₀ - X₀) *
      Real.exp (-(K * ω)) ≤ impulsiveSolution φ ω α X₀ t := by
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ω)).bddBelow_image
    (f := fun s => φ s X₀) (hφ.continuous_apply hX₀).continuousOn
  refine ⟨m, fun t ht => ?_⟩
  have hmem := mem_Ico_floor hω ht
  set k := ⌊t / ω⌋₊
  set s := t - k * ω with hs
  have hs0 : 0 ≤ s := by linarith [hmem.1]
  have hsω : s ≤ ω := by linarith [hmem.2]
  set xk := (fun x => (1 + α) * φ ω x)^[k] X₀
  have hxkU : xk ∈ U := iterate_mem (ω := ω) hU hφ hα hX₀ k
  have hxk : X₀ ≤ xk := by
    have := hmono (Nat.zero_le k)
    simpa using this
  rw [impulsiveSolution_eq_of_mem_Ico hω _ hmem]
  have hmono' : φ s X₀ ≤ φ s xk := (hφ.strictMonoOn hg s).monotoneOn hX₀ hxkU hxk
  have hd := hφ.dist_le_dist_apply hg hxkU hX₀ hs0
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hd
  have hmX : m ≤ φ s X₀ := hm ⟨s, ⟨hs0, hsω⟩, rfl⟩
  have he : Real.exp (-(K * ω)) ≤ Real.exp (-(K * s)) := by
    gcongr
  have hkey : (xk - X₀) * Real.exp (-(K * s)) ≤ φ s xk - φ s X₀ := by
    have hpos := Real.exp_pos (K * s)
    calc (xk - X₀) * Real.exp (-(K * s)) ≤ (φ s xk - φ s X₀) * Real.exp (K * s) *
          Real.exp (-(K * s)) := by gcongr
      _ = φ s xk - φ s X₀ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]
  have : (xk - X₀) * Real.exp (-(K * ω)) ≤ (xk - X₀) * Real.exp (-(K * s)) := by
    gcongr
  linarith

private theorem impulsiveSolution_le_of_antitone (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U)
    (hanti : Antitone fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) :
    ∃ M, ∀ t, 0 ≤ t → impulsiveSolution φ ω α X₀ t ≤
      M - (X₀ - (fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] X₀) * Real.exp (-(K * ω)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ω)).bddAbove_image
    (f := fun s => φ s X₀) (hφ.continuous_apply hX₀).continuousOn
  refine ⟨M, fun t ht => ?_⟩
  have hmem := mem_Ico_floor hω ht
  set k := ⌊t / ω⌋₊
  set s := t - k * ω with hs
  have hs0 : 0 ≤ s := by linarith [hmem.1]
  have hsω : s ≤ ω := by linarith [hmem.2]
  set xk := (fun x => (1 + α) * φ ω x)^[k] X₀
  have hxkU : xk ∈ U := iterate_mem (ω := ω) hU hφ hα hX₀ k
  have hxk : xk ≤ X₀ := by
    have := hanti (Nat.zero_le k)
    simpa using this
  rw [impulsiveSolution_eq_of_mem_Ico hω _ hmem]
  have hmono' : φ s xk ≤ φ s X₀ := (hφ.strictMonoOn hg s).monotoneOn hxkU hX₀ hxk
  have hd := hφ.dist_le_dist_apply hg hX₀ hxkU hs0
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hd
  have hMX : φ s X₀ ≤ M := hM ⟨s, ⟨hs0, hsω⟩, rfl⟩
  have he : Real.exp (-(K * ω)) ≤ Real.exp (-(K * s)) := by
    gcongr
  have hkey : (X₀ - xk) * Real.exp (-(K * s)) ≤ φ s X₀ - φ s xk := by
    have hpos := Real.exp_pos (K * s)
    calc (X₀ - xk) * Real.exp (-(K * s)) ≤ (φ s X₀ - φ s xk) * Real.exp (K * s) *
          Real.exp (-(K * s)) := by gcongr
      _ = φ s X₀ - φ s xk := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]
  have : (X₀ - xk) * Real.exp (-(K * ω)) ≤ (X₀ - xk) * Real.exp (-(K * s)) := by
    gcongr
  linarith

/-- **Convergence of a solution moving up.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$,
and $X_{Y}$ the same function started at $Y$ in place of $X_0$. Suppose
$X_0 < (1 + \alpha)\,\varphi_\omega(X_0)$, and let $K^+$ be the set of $y \in U$ with $y > X_0$ and
$(1 + \alpha)\,\varphi_\omega(y) = y$.

* If $K^+$ is nonempty, it has a least element $Y$, the function $X_Y$ satisfies
  $X_Y(t + \omega) = X_Y(t)$ for every $t \ge 0$, and $X(t) - X_Y(t) \to 0$ as $t \to \infty$.
* If $K^+$ is empty, then $X(t) \to +\infty$ as $t \to \infty$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Lemma 3 (i),
pp. 8–9)][girel2018impulsive], where $(1 + \alpha)\,\varphi_\omega(y) - y$ is $1 + \alpha > 0$ times
$\gamma_{\omega,\alpha}(y)$ ((9), p. 8). -/
theorem tendsto_of_lt_mul_flow (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U)
    (hlt : X₀ < (1 + α) * φ ω X₀) :
    ((∃ y ∈ U, X₀ < y ∧ (1 + α) * φ ω y = y) →
      ∃ Y, IsLeast {y | y ∈ U ∧ X₀ < y ∧ (1 + α) * φ ω y = y} Y ∧
        (∀ t, 0 ≤ t →
          impulsiveSolution φ ω α Y (t + ω) = impulsiveSolution φ ω α Y t) ∧
        Tendsto (fun t => impulsiveSolution φ ω α X₀ t - impulsiveSolution φ ω α Y t) atTop
          (𝓝 0)) ∧
    ((¬ ∃ y ∈ U, X₀ < y ∧ (1 + α) * φ ω y = y) →
      Tendsto (impulsiveSolution φ ω α X₀) atTop atTop) := by
  set F := fun x => (1 + α) * φ ω x with hF
  set x : ℕ → ℝ := fun k => F^[k] X₀ with hx
  have hxU : ∀ k, x k ∈ U := fun k => iterate_mem (ω := ω) hU hφ hα hX₀ k
  have hFm : StrictMonoOn F U := strictMonoOn_stroboscopic hφ hg hα
  have hFc : ContinuousOn F U := continuousOn_stroboscopic hφ hg hω.le
  have hmono : StrictMono x := strictMono_iterate_of_lt hFm (mapsTo_stroboscopic hU hφ hα) hX₀ hlt
  refine ⟨fun ⟨y, hyU, hXy, hyfix⟩ => ?_, fun hnone => ?_⟩
  · set C := U ∩ (fun y => F y - y) ⁻¹' {0} ∩ Ici X₀ with hC
    have hCclosed : IsClosed C :=
      ((hFc.sub continuousOn_id).preimage_isClosed_of_isClosed hU.isClosed
        isClosed_singleton).inter isClosed_Ici
    have hCne : C.Nonempty := ⟨y, ⟨hyU, by simp [hF, hyfix]⟩, hXy.le⟩
    have hCbdd : BddBelow C := ⟨X₀, fun z hz => hz.2⟩
    have hYC : sInf C ∈ C := hCclosed.csInf_mem hCne hCbdd
    have hYU : sInf C ∈ U := hYC.1.1
    have hYfix : F (sInf C) = sInf C := by
      have := hYC.1.2
      simp only [mem_preimage, mem_singleton_iff, sub_eq_zero] at this
      exact this
    have hXY : X₀ < sInf C := by
      refine lt_of_le_of_ne hYC.2 fun h => ?_
      rw [← h] at hYfix
      exact (ne_of_gt hlt) hYfix
    have hleast : IsLeast {y | y ∈ U ∧ X₀ < y ∧ (1 + α) * φ ω y = y} (sInf C) :=
      ⟨⟨hYU, hXY, hYfix⟩, fun z hz =>
        csInf_le hCbdd ⟨⟨hz.1, by simp [hF, hz.2.2]⟩, hz.2.1.le⟩⟩
    have hxlt : ∀ k, x k < sInf C := by
      intro k
      induction k with
      | zero => exact hXY
      | succ k ih =>
        simp only [hx]
        rw [Function.iterate_succ_apply', ← hYfix]
        exact hFm (hxU k) hYU ih
    have hbdd : BddAbove (range x) := ⟨sInf C, by rintro _ ⟨k, rfl⟩; exact (hxlt k).le⟩
    have hL := tendsto_atTop_ciSup hmono.monotone hbdd
    obtain ⟨hLU, hLfix⟩ := fixed_of_tendsto_iterate hU hg hφ hω hα hX₀ hL
    have hLle : ⨆ k, x k ≤ sInf C := ciSup_le fun k => (hxlt k).le
    have hXL : X₀ < ⨆ k, x k := lt_of_lt_of_le (hmono zero_lt_one) (le_ciSup hbdd 1)
    have hLeq : ⨆ k, x k = sInf C := le_antisymm hLle (hleast.2 ⟨hLU, hXL, hLfix⟩)
    refine ⟨sInf C, hleast, fun t ht => impulsiveSolution_add_period_of_fixed hω hYfix ht, ?_⟩
    rw [hLeq] at hL
    exact tendsto_sub_of_tendsto_iterate hU hg hφ hω hα hX₀ hYU hYfix hL
  · have hnotbdd : ¬ BddAbove (range x) := by
      intro hbdd
      have hL := tendsto_atTop_ciSup hmono.monotone hbdd
      obtain ⟨hLU, hLfix⟩ := fixed_of_tendsto_iterate hU hg hφ hω hα hX₀ hL
      exact hnone ⟨_, hLU, lt_of_lt_of_le (hmono zero_lt_one) (le_ciSup hbdd 1), hLfix⟩
    have hxtop : Tendsto x atTop atTop := tendsto_atTop_atTop_of_monotone' hmono.monotone hnotbdd
    obtain ⟨m, hm⟩ := le_impulsiveSolution_of_monotone hU hg hφ hω hα hX₀ hmono.monotone
    refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t ht => hm t ht) ?_
    have h2 : Tendsto (fun t : ℝ => ⌊t / ω⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hω)
    have h3 : Tendsto (fun t : ℝ => x ⌊t / ω⌋₊ - X₀) atTop atTop :=
      tendsto_atTop_add_const_right _ (-X₀) (hxtop.comp h2)
    exact tendsto_atTop_add_const_left _ m (h3.atTop_mul_const (Real.exp_pos _))

/-- **Convergence of a solution moving down.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$,
and $X_{Y}$ the same function started at $Y$ in place of $X_0$. Suppose
$(1 + \alpha)\,\varphi_\omega(X_0) < X_0$, and let $K^-$ be the set of $y \in U$ with $y < X_0$ and
$(1 + \alpha)\,\varphi_\omega(y) = y$.

* If $K^-$ is nonempty, it has a greatest element $Y$, the function $X_Y$ satisfies
  $X_Y(t + \omega) = X_Y(t)$ for every $t \ge 0$, and $X(t) - X_Y(t) \to 0$ as $t \to \infty$.
* If $K^-$ is empty, then $X(t) \to -\infty$ as $t \to \infty$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Lemma 3 (ii),
pp. 8–9)][girel2018impulsive], where $(1 + \alpha)\,\varphi_\omega(y) - y$ is $1 + \alpha > 0$ times
$\gamma_{\omega,\alpha}(y)$ ((9), p. 8). -/
theorem tendsto_of_mul_flow_lt (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U)
    (hlt : (1 + α) * φ ω X₀ < X₀) :
    ((∃ y ∈ U, y < X₀ ∧ (1 + α) * φ ω y = y) →
      ∃ Y, IsGreatest {y | y ∈ U ∧ y < X₀ ∧ (1 + α) * φ ω y = y} Y ∧
        (∀ t, 0 ≤ t →
          impulsiveSolution φ ω α Y (t + ω) = impulsiveSolution φ ω α Y t) ∧
        Tendsto (fun t => impulsiveSolution φ ω α X₀ t - impulsiveSolution φ ω α Y t) atTop
          (𝓝 0)) ∧
    ((¬ ∃ y ∈ U, y < X₀ ∧ (1 + α) * φ ω y = y) →
      Tendsto (impulsiveSolution φ ω α X₀) atTop atBot) := by
  set F := fun x => (1 + α) * φ ω x with hF
  set x : ℕ → ℝ := fun k => F^[k] X₀ with hx
  have hxU : ∀ k, x k ∈ U := fun k => iterate_mem (ω := ω) hU hφ hα hX₀ k
  have hFm : StrictMonoOn F U := strictMonoOn_stroboscopic hφ hg hα
  have hFc : ContinuousOn F U := continuousOn_stroboscopic hφ hg hω.le
  have hanti : StrictAnti x :=
    strictAnti_iterate_of_gt hFm (mapsTo_stroboscopic hU hφ hα) hX₀ hlt
  refine ⟨fun ⟨y, hyU, hXy, hyfix⟩ => ?_, fun hnone => ?_⟩
  · set C := U ∩ (fun y => F y - y) ⁻¹' {0} ∩ Iic X₀ with hC
    have hCclosed : IsClosed C :=
      ((hFc.sub continuousOn_id).preimage_isClosed_of_isClosed hU.isClosed
        isClosed_singleton).inter isClosed_Iic
    have hCne : C.Nonempty := ⟨y, ⟨hyU, by simp [hF, hyfix]⟩, hXy.le⟩
    have hCbdd : BddAbove C := ⟨X₀, fun z hz => hz.2⟩
    have hYC : sSup C ∈ C := hCclosed.csSup_mem hCne hCbdd
    have hYU : sSup C ∈ U := hYC.1.1
    have hYfix : F (sSup C) = sSup C := by
      have := hYC.1.2
      simp only [mem_preimage, mem_singleton_iff, sub_eq_zero] at this
      exact this
    have hXY : sSup C < X₀ := by
      refine lt_of_le_of_ne hYC.2 fun h => ?_
      rw [h] at hYfix
      exact (ne_of_lt hlt) hYfix
    have hgreatest : IsGreatest {y | y ∈ U ∧ y < X₀ ∧ (1 + α) * φ ω y = y} (sSup C) :=
      ⟨⟨hYU, hXY, hYfix⟩, fun z hz =>
        le_csSup hCbdd ⟨⟨hz.1, by simp [hF, hz.2.2]⟩, hz.2.1.le⟩⟩
    have hxgt : ∀ k, sSup C < x k := by
      intro k
      induction k with
      | zero => exact hXY
      | succ k ih =>
        simp only [hx]
        rw [Function.iterate_succ_apply', ← hYfix]
        exact hFm hYU (hxU k) ih
    have hbdd : BddBelow (range x) := ⟨sSup C, by rintro _ ⟨k, rfl⟩; exact (hxgt k).le⟩
    have hL := tendsto_atTop_ciInf hanti.antitone hbdd
    obtain ⟨hLU, hLfix⟩ := fixed_of_tendsto_iterate hU hg hφ hω hα hX₀ hL
    have hLge : sSup C ≤ ⨅ k, x k := le_ciInf fun k => (hxgt k).le
    have hXL : ⨅ k, x k < X₀ := lt_of_le_of_lt (ciInf_le hbdd 1) (hanti zero_lt_one)
    have hLeq : ⨅ k, x k = sSup C := le_antisymm (hgreatest.2 ⟨hLU, hXL, hLfix⟩) hLge
    refine ⟨sSup C, hgreatest, fun t ht => impulsiveSolution_add_period_of_fixed hω hYfix ht,
      ?_⟩
    rw [hLeq] at hL
    exact tendsto_sub_of_tendsto_iterate hU hg hφ hω hα hX₀ hYU hYfix hL
  · have hnotbdd : ¬ BddBelow (range x) := by
      intro hbdd
      have hL := tendsto_atTop_ciInf hanti.antitone hbdd
      obtain ⟨hLU, hLfix⟩ := fixed_of_tendsto_iterate hU hg hφ hω hα hX₀ hL
      exact hnone ⟨_, hLU, lt_of_le_of_lt (ciInf_le hbdd 1) (hanti zero_lt_one), hLfix⟩
    have hnotbdd' : ¬ BddAbove (range fun k => -x k) := by
      rintro ⟨B, hB⟩
      exact hnotbdd ⟨-B, by
        rintro _ ⟨k, rfl⟩
        have := hB ⟨k, rfl⟩
        simp only at this
        linarith⟩
    have hxbot : Tendsto x atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp (tendsto_atTop_atTop_of_monotone'
        (fun a b hab => neg_le_neg (hanti.antitone hab)) hnotbdd')
      simpa [Function.comp_def] using this
    obtain ⟨M, hM⟩ := impulsiveSolution_le_of_antitone hU hg hφ hω hα hX₀ hanti.antitone
    refine tendsto_atBot_mono' _ ((eventually_ge_atTop 0).mono fun t ht => hM t ht) ?_
    have h2 : Tendsto (fun t : ℝ => ⌊t / ω⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hω)
    have h3 : Tendsto (fun t : ℝ => X₀ - x ⌊t / ω⌋₊) atTop atTop :=
      tendsto_atTop_add_const_left _ X₀ (tendsto_neg_atBot_atTop.comp (hxbot.comp h2))
    have h4 := (h3.atTop_mul_const (Real.exp_pos (-(K * ω))))
    exact tendsto_atBot_add_const_left _ M (tendsto_neg_atTop_atBot.comp h4)

/-- **Every bounded solution converges to a periodic solution.** Let $g : \mathbb{R} \to \mathbb{R}$
be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is
$[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$,
and $X_{Y}$ the same function started at $Y$ in place of $X_0$. If $B$ is a real with $|X(t)| \le B$
for every $t \ge 0$, then there is $Y \in U$ with $X_Y(t + \omega) = X_Y(t)$ for every $t \ge 0$ and
$X(t) - X_Y(t) \to 0$ as $t \to \infty$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Proposition 2,
p. 6)][girel2018impulsive], where convergence of one solution to another is Definition 2 (p. 6). -/
theorem exists_tendsto_periodic_of_bounded (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) {B : ℝ} (hB : ∀ t, 0 ≤ t → |impulsiveSolution φ ω α X₀ t| ≤ B) :
    ∃ Y₀ ∈ U, (∀ t, 0 ≤ t →
        impulsiveSolution φ ω α Y₀ (t + ω) = impulsiveSolution φ ω α Y₀ t) ∧
      Tendsto (fun t => impulsiveSolution φ ω α X₀ t - impulsiveSolution φ ω α Y₀ t) atTop
        (𝓝 0) := by
  have hxB : ∀ k, |(fun x => (1 + α) * φ ω x)^[k] X₀| ≤ B := fun k => by
    rw [← impulsiveSolution_nat_mul hU hφ hω hα hX₀]
    exact hB _ (by positivity)
  set F := fun x => (1 + α) * φ ω x with hF
  set x : ℕ → ℝ := fun k => F^[k] X₀ with hx
  have hbddA : BddAbove (range x) := ⟨B, by rintro _ ⟨k, rfl⟩; exact (abs_le.1 (hxB k)).2⟩
  have hbddB : BddBelow (range x) := ⟨-B, by rintro _ ⟨k, rfl⟩; exact (abs_le.1 (hxB k)).1⟩
  have hFm : StrictMonoOn F U := strictMonoOn_stroboscopic hφ hg hα
  rcases lt_trichotomy X₀ (F X₀) with h | h | h
  · have hmono := strictMono_iterate_of_lt hFm (mapsTo_stroboscopic hU hφ hα) hX₀ h
    have hL := tendsto_atTop_ciSup hmono.monotone hbddA
    obtain ⟨hLU, hLfix⟩ := fixed_of_tendsto_iterate hU hg hφ hω hα hX₀ hL
    exact ⟨_, hLU, fun t ht => impulsiveSolution_add_period_of_fixed hω hLfix ht,
      tendsto_sub_of_tendsto_iterate hU hg hφ hω hα hX₀ hLU hLfix hL⟩
  · refine ⟨X₀, hX₀, fun t ht => impulsiveSolution_add_period_of_fixed hω h.symm ht, ?_⟩
    simp only [sub_self]
    exact tendsto_const_nhds
  · have hanti := strictAnti_iterate_of_gt hFm (mapsTo_stroboscopic hU hφ hα) hX₀ h
    have hL := tendsto_atTop_ciInf hanti.antitone hbddB
    obtain ⟨hLU, hLfix⟩ := fixed_of_tendsto_iterate hU hg hφ hω hα hX₀ hL
    exact ⟨_, hLU, fun t ht => impulsiveSolution_add_period_of_fixed hω hLfix ht,
      tendsto_sub_of_tendsto_iterate hU hg hφ hω hα hX₀ hLU hLfix hL⟩

end Convergence

/-! ### Attraction and repulsion -/

section Stability

variable {ω α : ℝ}

/-- **Attraction at the impulse times.** For $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
written $\varphi_t(x)$, reals $\omega$, $\alpha$, $X_*$ and $I \subseteq \mathbb{R}$: for every
$X_0 \in I$, the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nonincreasing and tends
to $0$, where $X(\cdot\,; X_0)$ is the function
$t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with $F(x) = (1 + \alpha)\,\varphi_\omega(x)$,
$F^k$ its $k$-th iterate, and $k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and
$t / \omega \ge 0$, and $k(t) = 0$ otherwise.

Source: introduced here, for the attractive periodic solutions of [S. Girel and F. Crauste,
*Existence and stability of periodic solutions of an impulsive differential equation and application
to CD8 T-cell differentiation* (Section 3, Definition 3 (iv), p. 9)][girel2018impulsive], which are
defined there for an interval $I \subseteq U$ and a point $X_* \in U$ with
$\Gamma_\omega(X_*) = \alpha$, under (H3) and (H4). -/
def IsAttractiveOn (φ : ℝ → ℝ → ℝ) (ω α Xstar : ℝ) (I : Set ℝ) : Prop :=
  ∀ X₀ ∈ I, Antitone (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) ∧
    Tendsto (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) atTop (𝓝 0)

-- Unfolds `IsAttractiveOn`.
theorem isAttractiveOn_iff {Xstar : ℝ} {I : Set ℝ} :
    IsAttractiveOn φ ω α Xstar I ↔
      ∀ X₀ ∈ I, Antitone (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) ∧
        Tendsto (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) atTop (𝓝 0) := by
  unfold IsAttractiveOn
  exact Iff.rfl

/-- **Repulsion at the impulse times.** For $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
written $\varphi_t(x)$, reals $\omega$, $\alpha$, $X_*$ and $I \subseteq \mathbb{R}$: for every
$X_0 \in I$, the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nondecreasing, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise.

Source: introduced here, for the repulsive periodic solutions of [S. Girel and F. Crauste,
*Existence and stability of periodic solutions of an impulsive differential equation and application
to CD8 T-cell differentiation* (Section 3, Definition 3 (v), p. 9)][girel2018impulsive], which are
defined there for an interval $I \subseteq U$ and a point $X_* \in U$ with
$\Gamma_\omega(X_*) = \alpha$, under (H3) and (H4). -/
def IsRepulsiveOn (φ : ℝ → ℝ → ℝ) (ω α Xstar : ℝ) (I : Set ℝ) : Prop :=
  ∀ X₀ ∈ I, Monotone (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|)

-- Unfolds `IsRepulsiveOn`.
theorem isRepulsiveOn_iff {Xstar : ℝ} {I : Set ℝ} :
    IsRepulsiveOn φ ω α Xstar I ↔
      ∀ X₀ ∈ I, Monotone (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) := by
  unfold IsRepulsiveOn
  exact Iff.rfl

private theorem eq_zero_of_sign {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hf : ContinuousAt f c) (hl : ∀ x ∈ Ioo a c, 0 ≤ f x) (hr : ∀ x ∈ Ioo c b, f x ≤ 0) :
    f c = 0 := by
  have h1 : 0 ≤ f c := ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c)))
    (by filter_upwards [Ioo_mem_nhdsLT hc.1] with x hx using hl x hx)
  have h2 : f c ≤ 0 := le_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi c)))
    (by filter_upwards [Ioo_mem_nhdsGT hc.2] with x hx using hr x hx)
  linarith

private theorem mul_flow_eq_of_sign (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) {a b Xs : ℝ} (hI : Ioo a b ⊆ U) (hXs : Xs ∈ Ioo a b)
    (hl : ∀ x ∈ Ioo a Xs, 0 ≤ (1 + α) * φ ω x - x)
    (hr : ∀ x ∈ Ioo Xs b, (1 + α) * φ ω x - x ≤ 0) : (1 + α) * φ ω Xs = Xs := by
  have hc : ContinuousAt (fun x => (1 + α) * φ ω x - x) Xs :=
    (((continuousOn_stroboscopic (α := α) hφ hg hω.le).sub continuousOn_id) Xs
      (hI hXs)).continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hXs) hI)
  have := eq_zero_of_sign hXs hc hl hr
  linarith

/-- **Attraction from the sign of $(1 + \alpha)\varphi_\omega - \mathrm{id}$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with
$(a, b) \subseteq U$. If $x < (1 + \alpha)\,\varphi_\omega(x)$ for every $x \in (a, X_*)$ and
$(1 + \alpha)\,\varphi_\omega(x) < x$ for every $x \in (X_*, b)$, then for every $X_0 \in (a, b)$
the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nonincreasing and tends to $0$, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Lemma 3 and
Remark 3, pp. 8–9)][girel2018impulsive], which reads the stability of a periodic solution off the
sign of $\gamma_{\omega,\alpha}$ to the left and to the right of its initial value. -/
theorem isAttractiveOn_of_sign (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hleft : ∀ x ∈ Ioo a Xs, x < (1 + α) * φ ω x)
    (hright : ∀ x ∈ Ioo Xs b, (1 + α) * φ ω x < x) :
    IsAttractiveOn φ ω α Xs (Ioo a b) := by
  have hFm := strictMonoOn_stroboscopic (ω := ω) hφ hg hα
  have hFU := mapsTo_stroboscopic (ω := ω) hU hφ hα
  have hfix : (1 + α) * φ ω Xs = Xs := mul_flow_eq_of_sign hg hφ hω hI hXs
    (fun x hx => by have := hleft x hx; linarith)
    (fun x hx => by have := hright x hx; linarith)
  have hXsU := hI hXs
  intro X₀ hX₀
  have hX₀U := hI hX₀
  simp only [impulsiveSolution_nat_mul hU hφ hω hα hX₀U]
  have hxU : ∀ k, (fun x => (1 + α) * φ ω x)^[k] X₀ ∈ U :=
    fun k => iterate_mem (ω := ω) hU hφ hα hX₀U k
  rcases lt_trichotomy X₀ Xs with h | h | h
  · have hmono := strictMono_iterate_of_lt hFm hFU hX₀U (hleft X₀ ⟨hX₀.1, h⟩)
    have hxlt : ∀ k, (fun x => (1 + α) * φ ω x)^[k] X₀ < Xs := by
      intro k
      induction k with
      | zero => exact h
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← hfix]
        exact hFm (hxU k) hXsU ih
    have hbdd : BddAbove (range fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) :=
      ⟨Xs, by rintro _ ⟨k, rfl⟩; exact (hxlt k).le⟩
    have hL := tendsto_atTop_ciSup hmono.monotone hbdd
    obtain ⟨-, hLfix⟩ := fixed_of_tendsto_iterate hU hg hφ hω hα hX₀U hL
    have hLle : ⨆ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ ≤ Xs :=
      ciSup_le fun k => (hxlt k).le
    have hLeq : ⨆ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ = Xs := by
      by_contra hne
      have hgt : a < ⨆ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ :=
        lt_of_lt_of_le hX₀.1 (le_ciSup hbdd 0)
      have := hleft _ ⟨hgt, lt_of_le_of_ne hLle hne⟩
      rw [hLfix] at this
      exact lt_irrefl _ this
    have habs : ∀ k : ℕ, |(fun x => (1 + α) * φ ω x)^[k] X₀ - Xs| =
        Xs - (fun x => (1 + α) * φ ω x)^[k] X₀ := fun k => by
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hxlt k))]
    refine ⟨fun i j hij => ?_, ?_⟩
    · simp only [habs]
      linarith [hmono.monotone hij]
    · simp only [habs]
      have := (tendsto_const_nhds (x := Xs)).sub hL
      rwa [hLeq, sub_self] at this
  · subst h
    have hc : ∀ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ = X₀ :=
      fun k => Function.iterate_fixed (f := fun x => (1 + α) * φ ω x) hfix k
    simp only [hc, sub_self, abs_zero]
    exact ⟨fun _ _ _ => le_rfl, tendsto_const_nhds⟩
  · have hanti := strictAnti_iterate_of_gt hFm hFU hX₀U (hright X₀ ⟨h, hX₀.2⟩)
    have hxgt : ∀ k, Xs < (fun x => (1 + α) * φ ω x)^[k] X₀ := by
      intro k
      induction k with
      | zero => exact h
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← hfix]
        exact hFm hXsU (hxU k) ih
    have hbdd : BddBelow (range fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) :=
      ⟨Xs, by rintro _ ⟨k, rfl⟩; exact (hxgt k).le⟩
    have hL := tendsto_atTop_ciInf hanti.antitone hbdd
    obtain ⟨-, hLfix⟩ := fixed_of_tendsto_iterate hU hg hφ hω hα hX₀U hL
    have hLge : Xs ≤ ⨅ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ :=
      le_ciInf fun k => (hxgt k).le
    have hLeq : ⨅ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ = Xs := by
      by_contra hne
      have hlt : ⨅ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ < b :=
        lt_of_le_of_lt (ciInf_le hbdd 0) hX₀.2
      have := hright _ ⟨lt_of_le_of_ne hLge (Ne.symm hne), hlt⟩
      rw [hLfix] at this
      exact lt_irrefl _ this
    have habs : ∀ k : ℕ, |(fun x => (1 + α) * φ ω x)^[k] X₀ - Xs| =
        (fun x => (1 + α) * φ ω x)^[k] X₀ - Xs := fun k => abs_of_pos (sub_pos.2 (hxgt k))
    refine ⟨fun i j hij => ?_, ?_⟩
    · simp only [habs]
      linarith [hanti.antitone hij]
    · simp only [habs]
      have := hL.sub (tendsto_const_nhds (x := Xs))
      rwa [hLeq, sub_self] at this

/-- **Repulsion from the sign of $(1 + \alpha)\varphi_\omega - \mathrm{id}$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with
$(a, b) \subseteq U$. If $(1 + \alpha)\,\varphi_\omega(x) < x$ for every $x \in (a, X_*)$ and
$x < (1 + \alpha)\,\varphi_\omega(x)$ for every $x \in (X_*, b)$, then for every $X_0 \in (a, b)$
the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nondecreasing, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Lemma 3 and
Remark 3, pp. 8–9)][girel2018impulsive], which reads the stability of a periodic solution off the
sign of $\gamma_{\omega,\alpha}$ to the left and to the right of its initial value. -/
theorem isRepulsiveOn_of_sign (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hleft : ∀ x ∈ Ioo a Xs, (1 + α) * φ ω x < x)
    (hright : ∀ x ∈ Ioo Xs b, x < (1 + α) * φ ω x) :
    IsRepulsiveOn φ ω α Xs (Ioo a b) := by
  have hFm := strictMonoOn_stroboscopic (ω := ω) hφ hg hα
  have hFU := mapsTo_stroboscopic (ω := ω) hU hφ hα
  have hfix : (1 + α) * φ ω Xs = Xs := by
    have hc : ContinuousAt (fun x => x - (1 + α) * φ ω x) Xs :=
      ((continuousOn_id.sub (continuousOn_stroboscopic (α := α) hφ hg hω.le)) Xs
        (hI hXs)).continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hXs) hI)
    have := eq_zero_of_sign hXs hc (fun x hx => by have := hleft x hx; linarith)
      (fun x hx => by have := hright x hx; linarith)
    linarith
  intro X₀ hX₀
  have hX₀U := hI hX₀
  simp only [impulsiveSolution_nat_mul hU hφ hω hα hX₀U]
  rcases lt_trichotomy X₀ Xs with h | h | h
  · have hanti := strictAnti_iterate_of_gt hFm hFU hX₀U (hleft X₀ ⟨hX₀.1, h⟩)
    have hxlt : ∀ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ < Xs := fun k =>
      lt_of_le_of_lt (by simpa using hanti.antitone (Nat.zero_le k)) h
    intro i j hij
    simp only
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hxlt i)), abs_sub_comm,
      abs_of_pos (sub_pos.2 (hxlt j))]
    linarith [hanti.antitone hij]
  · subst h
    have hc : ∀ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ = X₀ :=
      fun k => Function.iterate_fixed (f := fun x => (1 + α) * φ ω x) hfix k
    intro i j _
    simp only [hc, sub_self, abs_zero, le_refl]
  · have hmono := strictMono_iterate_of_lt hFm hFU hX₀U (hright X₀ ⟨h, hX₀.2⟩)
    have hxgt : ∀ k : ℕ, Xs < (fun x => (1 + α) * φ ω x)^[k] X₀ := fun k =>
      lt_of_lt_of_le h (by simpa using hmono.monotone (Nat.zero_le k))
    intro i j hij
    simp only
    rw [abs_of_pos (sub_pos.2 (hxgt i)), abs_of_pos (sub_pos.2 (hxgt j))]
    linarith [hmono.monotone hij]

/-- **Attraction from the sign of $\Gamma_\omega - \alpha$.** Let $g : \mathbb{R} \to \mathbb{R}$ be
Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is
$[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with $(a, b) \subseteq U$ and
$\varphi_\omega(x) > 0$ for every $x \in (a, b)$. If $x / \varphi_\omega(x) - 1 < \alpha$ for every
$x \in (a, X_*)$ and $\alpha < x / \varphi_\omega(x) - 1$ for every $x \in (X_*, b)$, then for every
$X_0 \in (a, b)$ the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nonincreasing and
tends to $0$, where $X(\cdot\,; X_0)$ is the function
$t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with $F(x) = (1 + \alpha)\,\varphi_\omega(x)$,
$F^k$ its $k$-th iterate, and $k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and
$t / \omega \ge 0$, and $k(t) = 0$ otherwise. The sign condition on $\varphi_\omega$ is needed
because its sign decides which sign change of $\Gamma_\omega - \alpha$ attracts.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Remark 3,
pp. 9–10)][girel2018impulsive], which states that where $\varphi_\omega > 0$ the sign of
$\gamma_{\omega,\alpha}$ is that of $\alpha - \Gamma_\omega$, with
$\Gamma_\omega(x) = x / \varphi_\omega(x) - 1$ ((8), p. 8). -/
theorem isAttractiveOn_of_div (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hpos : ∀ x ∈ Ioo a b, 0 < φ ω x)
    (hleft : ∀ x ∈ Ioo a Xs, x / φ ω x - 1 < α) (hright : ∀ x ∈ Ioo Xs b, α < x / φ ω x - 1) :
    IsAttractiveOn φ ω α Xs (Ioo a b) :=
  isAttractiveOn_of_sign hU hg hφ hω hα hI hXs
    (fun x hx => by
      have hp := hpos x ⟨hx.1, hx.2.trans hXs.2⟩
      have := hleft x hx
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp] at this
      linarith)
    (fun x hx => by
      have hp := hpos x ⟨hXs.1.trans hx.1, hx.2⟩
      have := hright x hx
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hp] at this
      linarith)

/-- **Repulsion from the sign of $\Gamma_\omega - \alpha$.** Let $g : \mathbb{R} \to \mathbb{R}$ be
Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is
$[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with $(a, b) \subseteq U$ and
$\varphi_\omega(x) > 0$ for every $x \in (a, b)$. If $\alpha < x / \varphi_\omega(x) - 1$ for every
$x \in (a, X_*)$ and $x / \varphi_\omega(x) - 1 < \alpha$ for every $x \in (X_*, b)$, then for every
$X_0 \in (a, b)$ the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nondecreasing, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise. The sign condition on $\varphi_\omega$ is needed because its sign decides which sign
change of $\Gamma_\omega - \alpha$ attracts.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Remark 3,
pp. 9–10)][girel2018impulsive], which states that where $\varphi_\omega > 0$ the sign of
$\gamma_{\omega,\alpha}$ is that of $\alpha - \Gamma_\omega$, with
$\Gamma_\omega(x) = x / \varphi_\omega(x) - 1$ ((8), p. 8). -/
theorem isRepulsiveOn_of_div (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hpos : ∀ x ∈ Ioo a b, 0 < φ ω x)
    (hleft : ∀ x ∈ Ioo a Xs, α < x / φ ω x - 1) (hright : ∀ x ∈ Ioo Xs b, x / φ ω x - 1 < α) :
    IsRepulsiveOn φ ω α Xs (Ioo a b) :=
  isRepulsiveOn_of_sign hU hg hφ hω hα hI hXs
    (fun x hx => by
      have hp := hpos x ⟨hx.1, hx.2.trans hXs.2⟩
      have := hleft x hx
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hp] at this
      linarith)
    (fun x hx => by
      have hp := hpos x ⟨hXs.1.trans hx.1, hx.2⟩
      have := hright x hx
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp] at this
      linarith)

/-- **Attraction from the sign of $\Gamma_\omega - \alpha$ where $\varphi_\omega < 0$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with
$(a, b) \subseteq U$ and $\varphi_\omega(x) < 0$ for every $x \in (a, b)$. If
$\alpha < x / \varphi_\omega(x) - 1$ for every $x \in (a, X_*)$ and
$x / \varphi_\omega(x) - 1 < \alpha$ for every $x \in (X_*, b)$, then for every $X_0 \in (a, b)$ the
sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nonincreasing and tends to $0$, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise. The sign condition on $\varphi_\omega$ is needed because its sign decides which sign
change of $\Gamma_\omega - \alpha$ attracts.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states attraction or repulsion according to the sign changes of $\Gamma_\omega - \alpha$ with
no sign condition on $\varphi_\omega$, where $\Gamma_\omega(x) = x / \varphi_\omega(x) - 1$; [S.
Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive differential
equation and application to CD8 T-cell differentiation* (Section 3, Remark 3,
pp. 9–10)][girel2018impulsive] states the sign relation where $\varphi_\omega > 0$. -/
theorem isAttractiveOn_of_div_of_neg (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hneg : ∀ x ∈ Ioo a b, φ ω x < 0)
    (hleft : ∀ x ∈ Ioo a Xs, α < x / φ ω x - 1) (hright : ∀ x ∈ Ioo Xs b, x / φ ω x - 1 < α) :
    IsAttractiveOn φ ω α Xs (Ioo a b) :=
  isAttractiveOn_of_sign hU hg hφ hω hα hI hXs
    (fun x hx => by
      have hp := hneg x ⟨hx.1, hx.2.trans hXs.2⟩
      have := hleft x hx
      rw [lt_sub_iff_add_lt, lt_div_iff_of_neg hp] at this
      linarith)
    (fun x hx => by
      have hp := hneg x ⟨hXs.1.trans hx.1, hx.2⟩
      have := hright x hx
      rw [sub_lt_iff_lt_add, div_lt_iff_of_neg hp] at this
      linarith)

/-- **Repulsion from the sign of $\Gamma_\omega - \alpha$ where $\varphi_\omega < 0$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with
$(a, b) \subseteq U$ and $\varphi_\omega(x) < 0$ for every $x \in (a, b)$. If
$x / \varphi_\omega(x) - 1 < \alpha$ for every $x \in (a, X_*)$ and
$\alpha < x / \varphi_\omega(x) - 1$ for every $x \in (X_*, b)$, then for every $X_0 \in (a, b)$ the
sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nondecreasing, where $X(\cdot\,; X_0)$ is
the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise. The sign condition on $\varphi_\omega$ is needed because its sign decides which sign
change of $\Gamma_\omega - \alpha$ attracts.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states attraction or repulsion according to the sign changes of $\Gamma_\omega - \alpha$ with
no sign condition on $\varphi_\omega$, where $\Gamma_\omega(x) = x / \varphi_\omega(x) - 1$; [S.
Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive differential
equation and application to CD8 T-cell differentiation* (Section 3, Remark 3,
pp. 9–10)][girel2018impulsive] states the sign relation where $\varphi_\omega > 0$. -/
theorem isRepulsiveOn_of_div_of_neg (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hneg : ∀ x ∈ Ioo a b, φ ω x < 0)
    (hleft : ∀ x ∈ Ioo a Xs, x / φ ω x - 1 < α) (hright : ∀ x ∈ Ioo Xs b, α < x / φ ω x - 1) :
    IsRepulsiveOn φ ω α Xs (Ioo a b) :=
  isRepulsiveOn_of_sign hU hg hφ hω hα hI hXs
    (fun x hx => by
      have hp := hneg x ⟨hx.1, hx.2.trans hXs.2⟩
      have := hleft x hx
      rw [sub_lt_iff_lt_add, div_lt_iff_of_neg hp] at this
      linarith)
    (fun x hx => by
      have hp := hneg x ⟨hXs.1.trans hx.1, hx.2⟩
      have := hright x hx
      rw [lt_sub_iff_add_lt, lt_div_iff_of_neg hp] at this
      linarith)

end Stability

/-! ### Convexity of the flow -/

section Convexity

variable {h : ℝ → ℝ}

/-- **Forward flow of a scalar autonomous equation on a set.** For $h : \mathbb{R} \to \mathbb{R}$,
$S \subseteq \mathbb{R}$ and $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, written
$\varphi_t(x) = \varphi(t, x)$: for every $x \in S$, $\varphi_0(x) = x$, $\varphi_t(x) \in S$ for
every $t \ge 0$, and $t \mapsto \varphi_t(x)$ has derivative $h(\varphi_t(x))$ within $[0, \infty)$
at every $t \ge 0$.

Source: introduced here, for the flow $\varphi_\omega$ of the equation (21) of [S. Girel and F.
Crauste, *Existence and stability of periodic solutions of an impulsive differential equation and
application to CD8 T-cell differentiation* (Section 4.2, p. 14)][girel2018impulsive], which is
defined there, for $h$ continuously differentiable on $[a, b]$, positive on $(a, b)$ with
$h(b) = 0$, as the map sending $X_0 \in [a, b]$ to the value at time $\omega > 0$ of the solution of
$x' = h(x)$ starting at $X_0$. -/
structure IsSemiflowOn (h : ℝ → ℝ) (S : Set ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  /-- At time $0$ the flow is the identity on $S$. -/
  map_zero : ∀ x ∈ S, φ 0 x = x
  /-- The flow stays in $S$ for nonnegative times. -/
  mem : ∀ x ∈ S, ∀ t, 0 ≤ t → φ t x ∈ S
  /-- The flow lines solve $x' = h(x)$ for nonnegative times. -/
  isIntegralCurveOn : ∀ x ∈ S, IsIntegralCurveOn (fun s => φ s x) (fun _ => h) (Ici 0)

/-- **Derivative of the flow in the initial value.** Let $h : \mathbb{R} \to \mathbb{R}$ be
Lipschitz and let $\varphi$ be a flow of $x' = h(x)$ on $\mathbb{R}$: $\varphi_0(x) = x$ and
$\frac{d}{dt}\varphi_t(x) = h(\varphi_t(x))$ for all real $x$ and $t$. If $h(x) \ne 0$, then for
every real $t$ the map $y \mapsto \varphi_t(y)$ has derivative $h(\varphi_t(x)) / h(x)$ at $x$.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states it for the time-$\omega$ map of $x' = h(x)$ on $[a, b]$. -/
theorem IsFlowOn.hasDerivAt_apply_of_ne_zero (hφ : IsFlowOn h univ φ) (hh : LipschitzWith K h)
    {x : ℝ} (hx : h x ≠ 0) (t : ℝ) : HasDerivAt (φ t) (h (φ t x) / h x) x := by
  have hlip : LipschitzOnWith K h univ := hh.lipschitzOnWith
  have hγ : ∀ s, HasDerivAt (fun s => φ s x) (h (φ s x)) s := hφ.hasDerivAt x trivial
  have hγs : HasStrictDerivAt (fun s => φ s x) (h (φ 0 x)) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hγ)
      (hh.continuous.comp (hφ.continuous_apply (x := x) trivial)).continuousAt
  have hγ0 : φ 0 x = x := hφ.map_zero x trivial
  rw [hγ0] at hγs
  have hσ := hγs.to_localInverse hx
  have hright := hγs.eventually_right_inverse hx
  have hleft := hγs.eventually_left_inverse hx
  set σ := hγs.localInverse (fun s => φ s x) (h x) 0 hx
  simp only [hγ0] at hσ hright
  have hσx : σ x = 0 := by
    have := hleft.self_of_nhds
    simp only [hγ0] at this
    exact this
  have heq : φ t =ᶠ[𝓝 x] fun y => φ (σ y) (φ t x) := by
    filter_upwards [hright] with y hy
    calc φ t y = φ t (φ (σ y) x) := by rw [hy]
      _ = φ (t + σ y) x := (hφ.add_apply hlip trivial t (σ y)).symm
      _ = φ (σ y + t) x := by rw [add_comm]
      _ = φ (σ y) (φ t x) := hφ.add_apply hlip trivial (σ y) t
  have hd : HasDerivAt (fun y => φ (σ y) (φ t x)) (h (φ (σ x) (φ t x)) * (h x)⁻¹) x :=
    (hφ.hasDerivAt (φ t x) trivial (σ x)).comp x hσ.hasDerivAt
  rw [hσx, hφ.map_zero _ trivial] at hd
  rw [div_eq_mul_inv]
  exact hd.congr_of_eventuallyEq heq

private theorem mapsTo_Ioo_of_pos (hφ : IsFlowOn h univ φ) (hh : LipschitzWith K h) {a b t : ℝ}
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (ht : 0 ≤ t) :
    MapsTo (φ t) (Ioo a b) (Ioo a b) := by
  have hlip : LipschitzOnWith K h univ := hh.lipschitzOnWith
  intro y hy
  have hφb : φ t b = b := hφ.apply_eq_self_of_eq_zero hlip trivial hb t
  have h0 : φ 0 y = y := hφ.map_zero y trivial
  have hcurve : IsIntegralCurveOn (fun s => φ s y) (fun _ => h) (Ici 0) := fun s _ =>
    (hφ.hasDerivAt y trivial s).hasDerivWithinAt
  have hmem := (MathlibExt.Analysis.ODE.tendsto_of_forall_mem_Ico_pos hh.locallyLipschitz hcurve
    (a := b) (by rw [h0]; exact hy.2.le) hb
    (fun z hz => hpos z ⟨hy.1.trans_le (h0 ▸ hz.1), hz.2⟩)).2.1 t ht
  rw [h0] at hmem
  refine ⟨hy.1.trans_le hmem.1, ?_⟩
  have := hφ.strictMonoOn hlip t trivial trivial hy.2
  rwa [hφb] at this

private theorem iterate_deriv_flow (hφ : IsFlowOn h univ φ) (hh : LipschitzWith K h)
    {a b t : ℝ} (hd : ContDiffOn ℝ 1 h (Ioo a b)) (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0)
    (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ Ioo a b) :
    deriv^[2] (φ t) y = h (φ t y) * (deriv h (φ t y) - deriv h y) / h y ^ 2 := by
  have hdiff : ∀ z ∈ Ioo a b, HasDerivAt h (deriv h z) z := fun z hz =>
    ((hd.differentiableOn one_ne_zero) z hz).differentiableAt (isOpen_Ioo.mem_nhds hz) |>.hasDerivAt
  have hmaps := mapsTo_Ioo_of_pos hφ hh hpos hb ht
  have heq : deriv (φ t) =ᶠ[𝓝 y] fun z => h (φ t z) / h z := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (hφ.hasDerivAt_apply_of_ne_zero hh (hpos z hz).ne' t).deriv
  have hc : HasDerivAt (fun z => h (φ t z)) (deriv h (φ t y) * (h (φ t y) / h y)) y :=
    (hdiff _ (hmaps hy)).comp y (hφ.hasDerivAt_apply_of_ne_zero hh (hpos y hy).ne' t)
  have hq : HasDerivAt (fun z => h (φ t z) / h z) _ y := hc.div (hdiff y hy) (hpos y hy).ne'
  rw [show deriv^[2] (φ t) y = deriv (deriv (φ t)) y by simp [Function.iterate_succ],
    heq.deriv_eq, hq.deriv]
  have := (hpos y hy).ne'
  field_simp

private theorem strictConvexOn_flow_of_lipschitzWith (hh : LipschitzWith K h)
    (hφ : IsFlowOn h univ φ)
    {a b t X₀ : ℝ} (hd : ContDiffOn ℝ 1 h (Ioo a b)) (hpos : ∀ x ∈ Ioo a b, 0 < h x)
    (hb : h b = 0) (ht : 0 ≤ t) (hX₀ : X₀ ∈ Ioo a b) (hlt : deriv h X₀ < deriv h (φ t X₀)) :
    ∃ ε > 0, StrictConvexOn ℝ (Icc (X₀ - ε) (X₀ + ε)) (φ t) := by
  have hmaps := mapsTo_Ioo_of_pos hφ hh hpos hb ht
  have hcd : ContinuousOn (deriv h) (Ioo a b) := hd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hφc : ∀ z ∈ Ioo a b, ContinuousAt (φ t) z := fun z hz =>
    (hφ.hasDerivAt_apply_of_ne_zero hh (hpos z hz).ne' t).continuousAt
  have hq : ContinuousAt (fun z => deriv h (φ t z) - deriv h z) X₀ :=
    (((hcd _ (hmaps hX₀)).continuousAt (isOpen_Ioo.mem_nhds (hmaps hX₀))).comp (hφc X₀ hX₀)).sub
      ((hcd X₀ hX₀).continuousAt (isOpen_Ioo.mem_nhds hX₀))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1
    (hq.eventually (lt_mem_nhds (sub_pos.2 hlt)))
  set ε := min (ε₀ / 2) (min (X₀ - a) (b - X₀) / 2) with hε
  have hεpos : 0 < ε := by
    have := hX₀.1; have := hX₀.2
    positivity
  have hεa : X₀ - ε > a := by
    have : ε ≤ min (X₀ - a) (b - X₀) / 2 := min_le_right _ _
    have : min (X₀ - a) (b - X₀) ≤ X₀ - a := min_le_left _ _
    linarith [hX₀.1]
  have hεb : X₀ + ε < b := by
    have : ε ≤ min (X₀ - a) (b - X₀) / 2 := min_le_right _ _
    have : min (X₀ - a) (b - X₀) ≤ b - X₀ := min_le_right _ _
    linarith [hX₀.2]
  have hsub : Icc (X₀ - ε) (X₀ + ε) ⊆ Ioo a b := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨ε, hεpos, strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    (fun z hz => (hφc z (hsub hz)).continuousWithinAt) fun z hz => ?_⟩
  rw [interior_Icc] at hz
  have hzab : z ∈ Ioo a b := hsub (Ioo_subset_Icc_self hz)
  rw [iterate_deriv_flow hφ hh hd hpos hb ht hzab]
  have hdist : dist z X₀ < ε₀ := by
    rw [Real.dist_eq, abs_lt]
    have : ε ≤ ε₀ / 2 := min_le_left _ _
    constructor <;> linarith [hz.1, hz.2]
  have := hball hdist
  have h1 := hpos _ (hmaps hzab)
  have h2 := hpos z hzab
  have h3 : 0 < deriv h (φ t z) - deriv h z := this
  positivity

private theorem strictConcaveOn_flow_of_lipschitzWith (hh : LipschitzWith K h)
    (hφ : IsFlowOn h univ φ) {a b t X₀ : ℝ} (hd : ContDiffOn ℝ 1 h (Ioo a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (ht : 0 ≤ t) (hX₀ : X₀ ∈ Ioo a b)
    (hlt : deriv h (φ t X₀) < deriv h X₀) :
    ∃ ε > 0, StrictConcaveOn ℝ (Icc (X₀ - ε) (X₀ + ε)) (φ t) := by
  have hmaps := mapsTo_Ioo_of_pos hφ hh hpos hb ht
  have hcd : ContinuousOn (deriv h) (Ioo a b) := hd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hφc : ∀ z ∈ Ioo a b, ContinuousAt (φ t) z := fun z hz =>
    (hφ.hasDerivAt_apply_of_ne_zero hh (hpos z hz).ne' t).continuousAt
  have hq : ContinuousAt (fun z => deriv h z - deriv h (φ t z)) X₀ :=
    ((hcd X₀ hX₀).continuousAt (isOpen_Ioo.mem_nhds hX₀)).sub
      (((hcd _ (hmaps hX₀)).continuousAt (isOpen_Ioo.mem_nhds (hmaps hX₀))).comp (hφc X₀ hX₀))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1
    (hq.eventually (lt_mem_nhds (sub_pos.2 hlt)))
  set ε := min (ε₀ / 2) (min (X₀ - a) (b - X₀) / 2) with hε
  have hεpos : 0 < ε := by
    have := hX₀.1; have := hX₀.2
    positivity
  have hεa : X₀ - ε > a := by
    have : ε ≤ min (X₀ - a) (b - X₀) / 2 := min_le_right _ _
    have : min (X₀ - a) (b - X₀) ≤ X₀ - a := min_le_left _ _
    linarith [hX₀.1]
  have hεb : X₀ + ε < b := by
    have : ε ≤ min (X₀ - a) (b - X₀) / 2 := min_le_right _ _
    have : min (X₀ - a) (b - X₀) ≤ b - X₀ := min_le_right _ _
    linarith [hX₀.2]
  have hsub : Icc (X₀ - ε) (X₀ + ε) ⊆ Ioo a b := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨ε, hεpos, strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    (fun z hz => (hφc z (hsub hz)).continuousWithinAt) fun z hz => ?_⟩
  rw [interior_Icc] at hz
  have hzab : z ∈ Ioo a b := hsub (Ioo_subset_Icc_self hz)
  rw [iterate_deriv_flow hφ hh hd hpos hb ht hzab]
  have hdist : dist z X₀ < ε₀ := by
    rw [Real.dist_eq, abs_lt]
    have : ε ≤ ε₀ / 2 := min_le_left _ _
    constructor <;> linarith [hz.1, hz.2]
  have := hball hdist
  have h1 := hpos _ (hmaps hzab)
  have h2 := hpos z hzab
  have h3' : 0 < deriv h z - deriv h (φ t z) := this
  have h3 : deriv h (φ t z) - deriv h z < 0 := by linarith
  have h4 : h (φ t z) * (deriv h (φ t z) - deriv h z) < 0 := mul_neg_of_pos_of_neg h1 h3
  exact div_neg_of_neg_of_pos h4 (by positivity)

private theorem exists_extension {a b : ℝ} (hab : a < b) (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) :
    ∃ (h' : ℝ → ℝ) (K : ℝ≥0) (ψ : ℝ → ℝ → ℝ), LipschitzWith K h' ∧ IsFlowOn h' univ ψ ∧
      EqOn h' h (Icc a b) ∧ (∀ x ∈ Icc a b, ∀ t, 0 ≤ t → ψ t x ∈ Icc a b) ∧
      LipschitzOnWith K h (Icc a b) := by
  obtain ⟨K, hK⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  set c : ℝ → ℝ := fun y => (projIcc a b hab.le y : ℝ) with hc
  have hcmem : ∀ y, c y ∈ Icc a b := fun y => (projIcc a b hab.le y).2
  have hcid : ∀ y ∈ Icc a b, c y = y := fun y hy => by
    simp only [hc, projIcc_of_mem hab.le hy]
  have hclip : ∀ y z, dist (c y) (c z) ≤ dist y z := fun y z => by
    simpa [hc, Subtype.dist_eq] using (LipschitzWith.projIcc hab.le).dist_le_mul y z
  have hext : LipschitzWith K (h ∘ c) := LipschitzWith.of_dist_le_mul fun y z =>
    (hK.dist_le_mul _ (hcmem y) _ (hcmem z)).trans (by gcongr; exact hclip y z)
  obtain ⟨ψ, hψ⟩ := isFlowOn_univ_of_lipschitzWith hext
  have hlip : LipschitzOnWith K (h ∘ c) univ := hext.lipschitzOnWith
  have heq : EqOn (h ∘ c) h (Icc a b) := fun y hy => by simp only [Function.comp_apply, hcid y hy]
  have hnn : ∀ y ∈ Icc a b, 0 ≤ h y := by
    have hd' := hd.continuousOn
    rw [← closure_Ioo hab.ne] at hd' ⊢
    exact le_on_closure (fun x hx => (hpos x hx).le) continuousOn_const hd'
  have hext_nn : ∀ y, 0 ≤ (h ∘ c) y := fun y => hnn _ (hcmem y)
  have hψb : ∀ t, ψ t b = b := hψ.apply_eq_self_of_eq_zero hlip trivial
    (by rw [heq ⟨hab.le, le_rfl⟩, hb])
  refine ⟨h ∘ c, K, ψ, hext, hψ, heq, fun x hx t ht => ⟨?_, ?_⟩, hK⟩
  · have hmono : Monotone fun s => ψ s x := monotone_of_deriv_nonneg
      (fun s => (hψ.hasDerivAt x trivial s).differentiableAt)
      (fun s => by rw [(hψ.hasDerivAt x trivial s).deriv]; exact hext_nn _)
    have := hmono ht
    simp only [hψ.map_zero x trivial] at this
    exact hx.1.trans this
  · have := (hψ.strictMonoOn hlip t).monotoneOn trivial trivial hx.2
    rwa [hψb] at this

private theorem semiflow_eq_flow {a b : ℝ} {K : ℝ≥0} {h' : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsFlowOn h' univ ψ) (heq : EqOn h' h (Icc a b))
    (hψmem : ∀ x ∈ Icc a b, ∀ t, 0 ≤ t → ψ t x ∈ Icc a b) (hK : LipschitzOnWith K h (Icc a b))
    (hφ : IsSemiflowOn h (Icc a b) φ) {x : ℝ} (hx : x ∈ Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    φ t x = ψ t x := by
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => h) (s := fun _ => Icc a b)
    (K := K) (a := 0) (b := t) (f := fun s => φ s x) (g := fun s => ψ s x) (fun _ _ => hK)
    ((hφ.isIntegralCurveOn x hx).continuousOn.mono Icc_subset_Ici_self)
    (fun r hr => ((hφ.isIntegralCurveOn x hx) r hr.1).mono (Ici_subset_Ici.2 hr.1))
    (fun r hr => hφ.mem x hx r hr.1) (hψ.continuous_apply trivial).continuousOn
    (fun r hr => by
      have := (hψ.hasDerivAt x trivial r).hasDerivWithinAt (s := Ici r)
      rwa [heq (hψmem x hx r hr.1)] at this)
    (fun r hr => hψmem x hx r hr.1) (by simp [hφ.map_zero x hx, hψ.map_zero x trivial])
    ⟨ht, le_rfl⟩
  exact this

/-- **Existence of the forward flow on $[a, b]$.** Let $a$, $b$ be reals and let
$h : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $[a, b]$, positive on $(a, b)$,
with $h(b) = 0$, and $a < b$. Then $x' = h(x)$ has a forward flow on $[a, b]$: a map $\varphi$,
written $\varphi_t(x)$, such that for every $x \in [a, b]$, $\varphi_0(x) = x$,
$\varphi_t(x) \in [a, b]$ for every $t \ge 0$, and $t \mapsto \varphi_t(x)$ has derivative
$h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 4.2,
p. 14)][girel2018impulsive], which states that $h(b) = 0$ keeps the solutions of $x' = h(x)$
starting in $[a, b]$ in $[a, b]$. -/
theorem exists_isSemiflowOn {a b : ℝ} (hab : a < b) (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) : ∃ φ, IsSemiflowOn h (Icc a b) φ := by
  obtain ⟨h', K, ψ, -, hψ, heq, hψmem, -⟩ := exists_extension hab hd hpos hb
  refine ⟨ψ, fun x _ => hψ.map_zero x trivial, fun x hx t ht => hψmem x hx t ht,
    fun x hx t ht => ?_⟩
  have := (hψ.hasDerivAt x trivial t).hasDerivWithinAt (s := Ici 0)
  rwa [heq (hψmem x hx t ht)] at this

/-- **Derivative of the forward flow in the initial value.** Let $a$, $b$ be reals and let
$h : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $[a, b]$, positive on $(a, b)$,
with $h(b) = 0$; let $\varphi$ be a forward flow of $x' = h(x)$ on $[a, b]$: for every
$x \in [a, b]$, $\varphi_0(x) = x$, $\varphi_t(x) \in [a, b]$ for $t \ge 0$, and
$t \mapsto \varphi_t(x)$ has derivative $h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$;
and let $t \ge 0$ and $x \in (a, b)$. Then $y \mapsto \varphi_t(y)$ has derivative
$h(\varphi_t(x)) / h(x)$ at $x$.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states it for $t = \omega$. -/
theorem IsSemiflowOn.hasDerivAt_apply {a b t x : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hx : x ∈ Ioo a b) : HasDerivAt (φ t) (h (φ t x) / h x) x := by
  have hab : a < b := hx.1.trans hx.2
  obtain ⟨h', K, ψ, hh', hψ, heq, hψmem, hK⟩ := exists_extension hab hd hpos hb
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hφψ : ∀ y ∈ Icc a b, φ t y = ψ t y := fun y hy =>
    semiflow_eq_flow hψ heq hψmem hK hφ hy ht
  have hev : φ t =ᶠ[𝓝 x] ψ t := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    fun y hy => hφψ y (Ioo_subset_Icc_self hy)
  have hh'x : h' x ≠ 0 := by
    rw [heq hxI]
    exact (hpos x hx).ne'
  rw [hφψ x hxI, ← heq (hψmem x hxI t ht), ← heq hxI]
  exact (hψ.hasDerivAt_apply_of_ne_zero hh' hh'x t).congr_of_eventuallyEq hev

/-- **Second derivative of the forward flow in the initial value.** Let $a$, $b$ be reals and let
$h : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $[a, b]$, positive on $(a, b)$,
with $h(b) = 0$; let $\varphi$ be a forward flow of $x' = h(x)$ on $[a, b]$: for every
$x \in [a, b]$, $\varphi_0(x) = x$, $\varphi_t(x) \in [a, b]$ for $t \ge 0$, and
$t \mapsto \varphi_t(x)$ has derivative $h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$;
and let $t \ge 0$ and $x \in (a, b)$. Then the second derivative of $y \mapsto \varphi_t(y)$ at $x$
is $h(\varphi_t(x))\,\big(h'(\varphi_t(x)) - h'(x)\big) / h(x)^2$, where $h'$ is the derivative of
$h$.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states for $t = \omega$ that this second derivative has the sign of
$h'(\varphi_\omega(x)) - h'(x)$; the formula is derived here. -/
theorem IsSemiflowOn.deriv_deriv_apply {a b t x : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hx : x ∈ Ioo a b) :
    deriv (deriv (φ t)) x = h (φ t x) * (deriv h (φ t x) - deriv h x) / h x ^ 2 := by
  have hab : a < b := hx.1.trans hx.2
  obtain ⟨h', K, ψ, hh', hψ, heq, hψmem, hK⟩ := exists_extension hab hd hpos hb
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hφψ : ∀ y ∈ Icc a b, φ t y = ψ t y := fun y hy =>
    semiflow_eq_flow hψ heq hψmem hK hφ hy ht
  have hev : φ t =ᶠ[𝓝 x] ψ t := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    fun y hy => hφψ y (Ioo_subset_Icc_self hy)
  have hderiv : ∀ y ∈ Ioo a b, deriv h' y = deriv h y := fun y hy =>
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
      fun z hz => heq (Ioo_subset_Icc_self hz))
  have hpos' : ∀ y ∈ Ioo a b, 0 < h' y := fun y hy => by
    rw [heq (Ioo_subset_Icc_self hy)]
    exact hpos y hy
  have hb' : h' b = 0 := by rw [heq ⟨hab.le, le_rfl⟩, hb]
  have hmaps := mapsTo_Ioo_of_pos (h := h') hψ hh' hpos' hb' ht
  have h2 := iterate_deriv_flow hψ hh'
    ((hd.mono Ioo_subset_Icc_self).congr fun y hy => heq (Ioo_subset_Icc_self hy)) hpos' hb' ht hx
  rw [hev.deriv.deriv_eq, show deriv (deriv (ψ t)) x = deriv^[2] (ψ t) x by
      simp [Function.iterate_succ], h2, hderiv _ (hmaps hx), hderiv x hx,
    heq (hψmem x hxI t ht), heq hxI, hφψ x hxI]

/-- **Convexity of the flow.** Let $a$, $b$ be reals and let $h : \mathbb{R} \to \mathbb{R}$ be
continuously differentiable on $[a, b]$, positive on $(a, b)$, with $h(b) = 0$; let $\varphi$ be a
forward flow of $x' = h(x)$ on $[a, b]$: for every $x \in [a, b]$, $\varphi_0(x) = x$,
$\varphi_t(x) \in [a, b]$ for $t \ge 0$, and $t \mapsto \varphi_t(x)$ has derivative
$h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$; and let $t \ge 0$ and $X_0 \in (a, b)$.
If $h'(X_0) < h'(\varphi_t(X_0))$, where $h'$ is the derivative of $h$, then there is
$\varepsilon > 0$ such that $\varphi_t$ is strictly convex on
$[X_0 - \varepsilon, X_0 + \varepsilon]$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 4.2, Theorem 1,
p. 14)][girel2018impulsive], which states it for $t = \omega > 0$ with convexity on a neighbourhood
of $X_0$. -/
theorem strictConvexOn_of_deriv_lt_deriv_apply {a b t X₀ : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hX₀ : X₀ ∈ Ioo a b) (hlt : deriv h X₀ < deriv h (φ t X₀)) :
    ∃ ε > 0, StrictConvexOn ℝ (Icc (X₀ - ε) (X₀ + ε)) (φ t) := by
  -- `φ` agrees on `[a, b]` with the global flow `ψ` of `h` extended by constants outside `[a, b]`,
  -- whose time maps have second derivative `h(ψ_t x) (h'(ψ_t x) - h'(x)) / h(x)²` on `(a, b)`.
  have hab : a < b := hX₀.1.trans hX₀.2
  obtain ⟨h', K, ψ, hh', hψ, heq, hψmem, hK⟩ := exists_extension hab hd hpos hb
  have hφψ : ∀ x ∈ Icc a b, φ t x = ψ t x := fun x hx =>
    semiflow_eq_flow hψ heq hψmem hK hφ hx ht
  have hderiv : ∀ y ∈ Ioo a b, deriv h' y = deriv h y := fun y hy =>
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
      fun z hz => heq (Ioo_subset_Icc_self hz))
  have hmaps := mapsTo_Ioo_of_pos (h := h') hψ hh'
    (fun x hx => by rw [heq (Ioo_subset_Icc_self hx)]; exact hpos x hx)
    (by rw [heq ⟨hab.le, le_rfl⟩, hb]) ht
  have hψX : ψ t X₀ ∈ Ioo a b := hmaps hX₀
  obtain ⟨ε₀, hε₀, hconv⟩ := strictConvexOn_flow_of_lipschitzWith hh' hψ
    ((hd.mono Ioo_subset_Icc_self).congr fun y hy => heq (Ioo_subset_Icc_self hy))
    (fun x hx => by rw [heq (Ioo_subset_Icc_self hx)]; exact hpos x hx)
    (by rw [heq ⟨hab.le, le_rfl⟩, hb]) ht hX₀
    (by rw [hderiv X₀ hX₀, hderiv _ hψX, ← hφψ X₀ (Ioo_subset_Icc_self hX₀)]; exact hlt)
  set ε := min ε₀ (min (X₀ - a) (b - X₀)) with hε
  have hεpos : 0 < ε := by
    have := hX₀.1; have := hX₀.2
    positivity
  have hsub1 : Icc (X₀ - ε) (X₀ + ε) ⊆ Icc (X₀ - ε₀) (X₀ + ε₀) := Icc_subset_Icc
    (by linarith [min_le_left ε₀ (min (X₀ - a) (b - X₀))])
    (by linarith [min_le_left ε₀ (min (X₀ - a) (b - X₀))])
  have hsub2 : Icc (X₀ - ε) (X₀ + ε) ⊆ Icc a b := Icc_subset_Icc
    (by linarith [min_le_right ε₀ (min (X₀ - a) (b - X₀)), min_le_left (X₀ - a) (b - X₀)])
    (by linarith [min_le_right ε₀ (min (X₀ - a) (b - X₀)), min_le_right (X₀ - a) (b - X₀)])
  exact ⟨ε, hεpos, (hconv.subset hsub1 (convex_Icc _ _)).congr fun y hy =>
    (hφψ y (hsub2 hy)).symm⟩

/-- **Concavity of the flow.** Let $a$, $b$ be reals and let $h : \mathbb{R} \to \mathbb{R}$ be
continuously differentiable on $[a, b]$, positive on $(a, b)$, with $h(b) = 0$; let $\varphi$ be a
forward flow of $x' = h(x)$ on $[a, b]$: for every $x \in [a, b]$, $\varphi_0(x) = x$,
$\varphi_t(x) \in [a, b]$ for $t \ge 0$, and $t \mapsto \varphi_t(x)$ has derivative
$h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$; and let $t \ge 0$ and $X_0 \in (a, b)$.
If $h'(\varphi_t(X_0)) < h'(X_0)$, where $h'$ is the derivative of $h$, then there is
$\varepsilon > 0$ such that $\varphi_t$ is strictly concave on
$[X_0 - \varepsilon, X_0 + \varepsilon]$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 4.2, Theorem 1,
p. 14)][girel2018impulsive], which states it for $t = \omega > 0$ with concavity on a neighbourhood
of $X_0$. -/
theorem strictConcaveOn_of_deriv_apply_lt_deriv {a b t X₀ : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hX₀ : X₀ ∈ Ioo a b) (hlt : deriv h (φ t X₀) < deriv h X₀) :
    ∃ ε > 0, StrictConcaveOn ℝ (Icc (X₀ - ε) (X₀ + ε)) (φ t) := by
  have hab : a < b := hX₀.1.trans hX₀.2
  obtain ⟨h', K, ψ, hh', hψ, heq, hψmem, hK⟩ := exists_extension hab hd hpos hb
  have hφψ : ∀ x ∈ Icc a b, φ t x = ψ t x := fun x hx =>
    semiflow_eq_flow hψ heq hψmem hK hφ hx ht
  have hderiv : ∀ y ∈ Ioo a b, deriv h' y = deriv h y := fun y hy =>
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
      fun z hz => heq (Ioo_subset_Icc_self hz))
  have hmaps := mapsTo_Ioo_of_pos (h := h') hψ hh'
    (fun x hx => by rw [heq (Ioo_subset_Icc_self hx)]; exact hpos x hx)
    (by rw [heq ⟨hab.le, le_rfl⟩, hb]) ht
  have hψX : ψ t X₀ ∈ Ioo a b := hmaps hX₀
  obtain ⟨ε₀, hε₀, hconc⟩ := strictConcaveOn_flow_of_lipschitzWith hh' hψ
    ((hd.mono Ioo_subset_Icc_self).congr fun y hy => heq (Ioo_subset_Icc_self hy))
    (fun x hx => by rw [heq (Ioo_subset_Icc_self hx)]; exact hpos x hx)
    (by rw [heq ⟨hab.le, le_rfl⟩, hb]) ht hX₀
    (by rw [hderiv X₀ hX₀, hderiv _ hψX, ← hφψ X₀ (Ioo_subset_Icc_self hX₀)]; exact hlt)
  set ε := min ε₀ (min (X₀ - a) (b - X₀)) with hε
  have hεpos : 0 < ε := by
    have := hX₀.1; have := hX₀.2
    positivity
  have hsub1 : Icc (X₀ - ε) (X₀ + ε) ⊆ Icc (X₀ - ε₀) (X₀ + ε₀) := Icc_subset_Icc
    (by linarith [min_le_left ε₀ (min (X₀ - a) (b - X₀))])
    (by linarith [min_le_left ε₀ (min (X₀ - a) (b - X₀))])
  have hsub2 : Icc (X₀ - ε) (X₀ + ε) ⊆ Icc a b := Icc_subset_Icc
    (by linarith [min_le_right ε₀ (min (X₀ - a) (b - X₀)), min_le_left (X₀ - a) (b - X₀)])
    (by linarith [min_le_right ε₀ (min (X₀ - a) (b - X₀)), min_le_right (X₀ - a) (b - X₀)])
  exact ⟨ε, hεpos, (hconc.subset hsub1 (convex_Icc _ _)).congr fun y hy =>
    (hφψ y (hsub2 hy)).symm⟩

end Convexity

end MathlibExt.Analysis.ODE.ImpulsivePeriodicSolutions
