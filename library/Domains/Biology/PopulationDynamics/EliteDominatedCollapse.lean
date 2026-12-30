/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Population collapse in Elite-dominated HANDY-type models

A population of Commoners $C$ and Elites $E$ lives on food resources $B$. The generic system
$B' = B R_B$, $C' = C R_C$, $E' = E R_E$ is studied through qualitative hypotheses on a trajectory
instead of explicit equations.

* `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.field`: the vector field
  $(B R_B, C R_C, E R_E)$ of the generic system.
* `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.IsHTrajectory` and
  `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.IsHStarTrajectory`: the hypotheses
  $H_1$–$H_3$, $H_B$, $H_Z$ on a solution, and their trajectory-level version $H^*$.
* `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.field_ne_zero`: if $R_E > 0$ at every
  state with nonnegative coordinates where $R_C = 0$, the field has no zero with $B \ge 0$,
  $C > 0$ and $E > 0$.
* `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.IsHTrajectory.isHStarTrajectory`:
  every H trajectory (with $B, C, E > 0$ and $H_1$–$H_3$, $H_B$, $H_Z$) satisfies $H^*$.
* `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.IsHStarTrajectory.tendsto_zero`:
  along every trajectory satisfying $H^*$, $C(t) \to 0$ and $E(t) \to 0$.
* `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.mem_trappingBox`: a positive
  differentiable trajectory with $B' < 0$ whenever $B \ge B_4$, and $C', E' \le 0$ whenever
  $B \le B_4$ and $C + E \ge C_5$, stays in the box $[0, B_4] \times [0, C_5]^2$ once it starts
  there.
* `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.HandyParams` and
  `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.handyField`: the Elite-dominated
  HANDY model with time-dependent parameters. That its trajectories with nonnegative food stocks
  at time $0$ and $B(0), C(0), E(0) > 0$ satisfy $H^*$ is the statement
  `WantedExt.Biology.EliteDominatedCollapseWanted.handy_isHStarTrajectory`.
* `Domains.Biology.PopulationDynamics.EliteDominatedCollapse.handy_elite_shortage`: along a
  trajectory of the HANDY model, $H_3$ and $H^*_2$ hold, with constants depending only on the
  parameters, at every time $t \ge 0$ with nonnegative stored food and $C, E > 0$.
-/

public section

namespace Domains.Biology.PopulationDynamics.EliteDominatedCollapse

open Set Filter
open scoped Topology
open MathlibExt.Analysis.ODE

/-- **The generic Elite-dominated HANDY-type system.** A state $y = (B, C, E) \in \mathbb{R}^3$
lists the total food resources $B$, the Commoners $C$ and the Elites $E$, and $R_B, R_C, R_E$ are
real functions of the state, the per capita rates. The system is

$$B' = B\,R_B(B, C, E), \qquad C' = C\,R_C(B, C, E), \qquad E' = E\,R_E(B, C, E),$$

and this is its vector field $y \mapsto (B R_B(y), C R_C(y), E R_E(y))$.

Conventions: the rates are written together as $R = (R_B, R_C, R_E)$.

Source: as defined on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$))][akhavan2019population]
(not read; unverified). -/
noncomputable def field (R : Fin 3 → (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => y i * R i y

theorem field_apply (R : Fin 3 → (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    field R y i = y i * R i y := by
  unfold field
  rfl

/-- **H trajectory.** Let $R_B, R_C, R_E$ be the per capita rates of the generic system
$B' = B R_B$, $C' = C R_C$, $E' = E R_E$ and let $x(t) = (B(t), C(t), E(t))$, $t \ge 0$, be a
trajectory with $B, C, E > 0$. It is an H trajectory if:

* $H_1$: $R_B, R_C, R_E$ are $C^1$ on $\mathbb{R}^3$ and $x$ is a solution of the system for
  $t \ge 0$;
* $H_2$ (mild shortage): $R_E > 0$ at every state with nonnegative coordinates where $R_C = 0$;
* $H_3$ (Elite domination): $E'/E \ge C'/C$ for all $t \ge 0$;
* $H_B$: the trajectory is bounded;
* $H_Z$ (dependence): if $C(t) \to 0$ as $t \to \infty$, then $E(t) \to 0$.

Conventions: the rates are written together as $R = (R_B, R_C, R_E)$, and a solution has a
derivative at every time $t \ge 0$.

Requiring $H_2$ at every state with nonnegative coordinates, boundary included, is our reading.

Source: as defined on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$))][akhavan2019population]
(not read; unverified). -/
structure IsHTrajectory (R : Fin 3 → (Fin 3 → ℝ) → ℝ) (x : ℝ → Fin 3 → ℝ) : Prop where
  /-- The coordinates $B, C, E$ are positive for $t \ge 0$. -/
  pos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i
  /-- $H_1$: the rates are $C^1$ on $\mathbb{R}^3$. -/
  contDiff : ∀ i, ContDiff ℝ 1 (R i)
  /-- $H_1$: the trajectory solves the system for $t \ge 0$. -/
  isForwardSolution : IsForwardSolution (field R) x
  /-- $H_2$: $R_E > 0$ at every state with nonnegative coordinates where $R_C = 0$. -/
  shortage : ∀ y : Fin 3 → ℝ, (∀ i, 0 ≤ y i) → R 1 y = 0 → 0 < R 2 y
  /-- $H_3$: $C'/C \le E'/E$ for $t \ge 0$. -/
  elite : ∀ t, 0 ≤ t → deriv (fun s => x s 1) t / x t 1 ≤ deriv (fun s => x s 2) t / x t 2
  /-- $H_B$: the trajectory is bounded. -/
  bounded : ∃ K, ∀ t, 0 ≤ t → ∀ i, x t i ≤ K
  /-- $H_Z$: if $C(t) \to 0$, then $E(t) \to 0$. -/
  dependence : Tendsto (fun t => x t 1) atTop (𝓝 0) → Tendsto (fun t => x t 2) atTop (𝓝 0)

/-- **H$^*$ trajectory.** The trajectory-level version of an H trajectory, with no differential
equation. A trajectory $x(t) = (B(t), C(t), E(t))$, $t \ge 0$, with $B, C, E > 0$ is an H$^*$
trajectory if:

* $H^*_1$ (regularity): $B, C, E$ are differentiable with bounded derivatives, and their per capita
  rates $B'/B$, $C'/C$, $E'/E$ are uniformly continuous on $[0, \infty)$;
* $H^*_2$: there are $\varepsilon, \delta > 0$ such that $|C'/C| \le \delta$ implies
  $E'/E - C'/C > \varepsilon$;
* $H_3$ (Elite domination): $E'/E \ge C'/C$ for all $t \ge 0$;
* $H_B$: the trajectory is bounded;
* $H_Z$ (dependence): if $C(t) \to 0$ as $t \to \infty$, then $E(t) \to 0$.

Conventions: every condition is required at the times $t \ge 0$.

Source: as defined on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$))][akhavan2019population]
(not read; unverified). -/
structure IsHStarTrajectory (x : ℝ → Fin 3 → ℝ) : Prop where
  /-- The coordinates $B, C, E$ are positive for $t \ge 0$. -/
  pos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i
  /-- $H^*_1$: the coordinates are differentiable. -/
  differentiableAt : ∀ t, 0 ≤ t → ∀ i, DifferentiableAt ℝ (fun s => x s i) t
  /-- $H^*_1$: the derivatives are bounded. -/
  deriv_bounded : ∃ M, ∀ t, 0 ≤ t → ∀ i, |deriv (fun s => x s i) t| ≤ M
  /-- $H^*_1$: the per capita rates are uniformly continuous on $[0, \infty)$. -/
  rate_uniformContinuousOn :
    ∀ i, UniformContinuousOn (fun t => deriv (fun s => x s i) t / x t i) (Ici 0)
  /-- $H^*_2$: $|C'/C| \le \delta$ implies $E'/E - C'/C > \varepsilon$. -/
  shortage : ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t, 0 ≤ t →
    |deriv (fun s => x s 1) t / x t 1| ≤ δ →
      ε < deriv (fun s => x s 2) t / x t 2 - deriv (fun s => x s 1) t / x t 1
  /-- $H_3$: $C'/C \le E'/E$ for $t \ge 0$. -/
  elite : ∀ t, 0 ≤ t → deriv (fun s => x s 1) t / x t 1 ≤ deriv (fun s => x s 2) t / x t 2
  /-- $H_B$: the trajectory is bounded. -/
  bounded : ∃ K, ∀ t, 0 ≤ t → ∀ i, x t i ≤ K
  /-- $H_Z$: if $C(t) \to 0$, then $E(t) \to 0$. -/
  dependence : Tendsto (fun t => x t 1) atTop (𝓝 0) → Tendsto (fun t => x t 2) atTop (𝓝 0)

-- Below a level, from above: a function whose derivative is `≤ 0` wherever it exceeds `c`
-- stays `≤ c` once it starts there.
private lemma le_of_deriv_nonpos_of_lt {f : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t, 0 ≤ t → DifferentiableAt ℝ f t) (h0 : f 0 ≤ c)
    (hder : ∀ t, 0 ≤ t → c < f t → deriv f t ≤ 0) : ∀ t, 0 ≤ t → f t ≤ c := by
  intro t ht
  refine le_of_forall_pos_le_add fun η hη => ?_
  have key := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (f' := deriv f)
    (B := fun s => c + η / (t + 1) * (s + 1)) (B' := fun _ => η / (t + 1))
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivAt.hasDerivWithinAt)
    (by have : 0 < η / (t + 1) := by positivity
        nlinarith)
    (fun s => by simpa using ((hasDerivAt_id s).add_const 1).const_mul (η / (t + 1)) |>.const_add c)
    (fun s hs hfs => by
      have : 0 < η / (t + 1) * (s + 1) := by
        have := hs.1
        positivity
      have := hder s hs.1 (by rw [hfs]; linarith)
      have : 0 < η / (t + 1) := by positivity
      linarith)
    ⟨ht, le_rfl⟩
  have : η / (t + 1) * (t + 1) = η := div_mul_cancel₀ _ (by positivity)
  linarith

/-- **No coexistence equilibrium.** Let $R_B, R_C, R_E$ be the per capita rates of the generic
system $B' = B R_B$, $C' = C R_C$, $E' = E R_E$, and assume $H_2$: $R_E > 0$ at every state with
nonnegative coordinates where $R_C = 0$. Then the system has no equilibrium $(B, C, E)$ with
$B \ge 0$, $C > 0$ and $E > 0$: its vector field does not vanish there.

Conventions: the rates are written together as $R = (R_B, R_C, R_E)$.

Source: as stated, under $H_1$–$H_2$, on the repository page [Population collapse in
Elite-dominated HANDY-type models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3,
Propositions 4–5, Theorem 6 and Proposition 8)][akhavan2019population] (not read; unverified). -/
theorem field_ne_zero {R : Fin 3 → (Fin 3 → ℝ) → ℝ}
    (hshort : ∀ y : Fin 3 → ℝ, (∀ i, 0 ≤ y i) → R 1 y = 0 → 0 < R 2 y) {y : Fin 3 → ℝ}
    (hB : 0 ≤ y 0) (hC : 0 < y 1) (hE : 0 < y 2) : field R y ≠ 0 := by
  intro h
  have h1 : y 1 * R 1 y = 0 := by simpa [field_apply] using congrFun h 1
  have h2 : y 2 * R 2 y = 0 := by simpa [field_apply] using congrFun h 2
  have hR1 : R 1 y = 0 := (mul_eq_zero.1 h1).resolve_left hC.ne'
  have hR2 := hshort y (fun i => by fin_cases i <;> simp [hB, hC.le, hE.le]) hR1
  have := mul_pos hE hR2
  linarith

/-- **Every H trajectory is an H$^*$ trajectory.** Let $R_B, R_C, R_E$ be the per capita rates of
the generic system $B' = B R_B$, $C' = C R_C$, $E' = E R_E$, and let $x(t) = (B(t), C(t), E(t))$,
$t \ge 0$, be an H trajectory: $B, C, E > 0$, and $H_1$ (rates $C^1$ on $\mathbb{R}^3$, $x$ a
solution), $H_2$ ($R_E > 0$ at every state with nonnegative coordinates where $R_C = 0$), $H_3$
($E'/E \ge C'/C$), $H_B$ (boundedness) and $H_Z$ ($C \to 0$ implies $E \to 0$) hold. Then $x$ is
an H$^*$ trajectory: $B, C, E$ have bounded derivatives and uniformly continuous per capita rates
on $[0, \infty)$, there are $\varepsilon, \delta > 0$ such that $|C'/C| \le \delta$ implies
$E'/E - C'/C > \varepsilon$, and $H_3$, $H_B$, $H_Z$ hold.

Conventions: the rates are written together as $R = (R_B, R_C, R_E)$.

Source: as stated on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3,
Propositions 4–5, Theorem 6 and Proposition 8)][akhavan2019population] (not read; unverified). -/
theorem IsHTrajectory.isHStarTrajectory {R : Fin 3 → (Fin 3 → ℝ) → ℝ} {x : ℝ → Fin 3 → ℝ}
    (h : IsHTrajectory R x) : IsHStarTrajectory x := by
  obtain ⟨K, hK⟩ := h.bounded
  have hRc : ∀ i, Continuous (R i) := fun i => (h.contDiff i).continuous
  -- the trajectory stays in the compact box `[0, K]³`
  have hbox : IsCompact (Icc (0 : Fin 3 → ℝ) (fun _ => K)) := isCompact_Icc
  have hxbox : ∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) (fun _ => K) := fun t ht =>
    ⟨fun i => (h.pos t ht i).le, fun i => hK t ht i⟩
  have hder : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (x t i * R i (x t)) t := by
    intro t ht i
    simpa [field_apply] using hasDerivAt_pi.1 (h.isForwardSolution t ht) i
  have hrate : ∀ t, 0 ≤ t → ∀ i, deriv (fun s => x s i) t / x t i = R i (x t) := by
    intro t ht i
    rw [(hder t ht i).deriv, mul_div_cancel_left₀ _ (h.pos t ht i).ne']
  have hfc : Continuous (field R) := by
    refine continuous_pi fun i => ?_
    simp only [field_apply]
    exact (continuous_apply i).mul (hRc i)
  obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hfc.continuousOn
  refine
    { pos := h.pos
      differentiableAt := fun t ht i => (hder t ht i).differentiableAt
      deriv_bounded := ⟨M, fun t ht i => ?_⟩
      rate_uniformContinuousOn := fun i => ?_
      shortage := ?_
      elite := h.elite
      bounded := ⟨K, hK⟩
      dependence := h.dependence }
  · rw [(hder t ht i).deriv, ← field_apply, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (field R (x t)) i).trans (hM _ (hxbox t ht))
  · -- the trajectory is Lipschitz and the rate is uniformly continuous on the box
    have hxlip : LipschitzOnWith (Real.toNNReal M) x (Ici 0) := by
      refine (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t => field R (x t)) (fun t ht => (h.isForwardSolution t ht).hasDerivWithinAt)
        fun t ht => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact (hM _ (hxbox t ht)).trans (le_max_left _ _)
    have hcomp : UniformContinuousOn (fun t => R i (x t)) (Ici 0) :=
      (hbox.uniformContinuousOn_of_continuous (hRc i).continuousOn).comp
        hxlip.uniformContinuousOn fun t ht => hxbox t ht
    rw [Metric.uniformContinuousOn_iff] at hcomp ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hcomp ε hε
    refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
    rw [hrate a ha i, hrate b hb i]
    exact hδ' a ha b hb hab
  · -- compactness: `R_E - R_C` is bounded below near the zeros of `R_C` in the box
    have hK1 : IsCompact (Icc (0 : Fin 3 → ℝ) (fun _ => K) ∩ {y | R 1 y = 0}) :=
      hbox.inter_right (isClosed_eq (hRc 1) continuous_const)
    obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧
        ∀ y ∈ Icc (0 : Fin 3 → ℝ) (fun _ => K) ∩ {y | R 1 y = 0}, ε < R 2 y := by
      rcases (Icc (0 : Fin 3 → ℝ) (fun _ => K) ∩ {y | R 1 y = 0}).eq_empty_or_nonempty with
        he | hne
      · exact ⟨1, one_pos, fun y hy => by simp [he] at hy⟩
      · obtain ⟨y₀, hy₀, hmin⟩ := hK1.exists_isMinOn hne (hRc 2).continuousOn
        have h0 : 0 < R 2 y₀ := h.shortage y₀ (fun i => hy₀.1.1 i) hy₀.2
        exact ⟨R 2 y₀ / 2, by positivity, fun y hy => by
          have := isMinOn_iff.1 hmin y hy
          linarith⟩
    have hU : IsOpen {y : Fin 3 → ℝ | ε < R 2 y - R 1 y} :=
      isOpen_lt continuous_const ((hRc 2).sub (hRc 1))
    have hK2 : IsCompact (Icc (0 : Fin 3 → ℝ) (fun _ => K) ∩ {y | ε < R 2 y - R 1 y}ᶜ) :=
      hbox.inter_right hU.isClosed_compl
    obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ Icc (0 : Fin 3 → ℝ) (fun _ => K) ∩ {y | ε < R 2 y - R 1 y}ᶜ, δ < |R 1 y| := by
      rcases (Icc (0 : Fin 3 → ℝ) (fun _ => K) ∩ {y | ε < R 2 y - R 1 y}ᶜ).eq_empty_or_nonempty
        with he | hne
      · exact ⟨1, one_pos, fun y hy => by simp [he] at hy⟩
      · obtain ⟨y₀, hy₀, hmin⟩ := hK2.exists_isMinOn hne (hRc 1).abs.continuousOn
        have hne0 : R 1 y₀ ≠ 0 := by
          intro h0
          apply hy₀.2
          have := hεK y₀ ⟨hy₀.1, h0⟩
          change ε < R 2 y₀ - R 1 y₀
          rw [h0, sub_zero]
          exact this
        exact ⟨|R 1 y₀| / 2, by positivity, fun y hy => by
          have := isMinOn_iff.1 hmin y hy
          have := abs_pos.2 hne0
          linarith⟩
    refine ⟨ε, δ, hε, hδ, fun t ht hct => ?_⟩
    rw [hrate t ht 1] at hct
    rw [hrate t ht 1, hrate t ht 2]
    by_contra hcon
    have := hδK _ ⟨hxbox t ht, hcon⟩
    linarith

/-- **Population collapse.** Let $x(t) = (B(t), C(t), E(t))$, $t \ge 0$, be an H$^*$ trajectory:
$B, C, E > 0$ are differentiable with bounded derivatives and uniformly continuous per capita
rates on $[0, \infty)$, there are $\varepsilon, \delta > 0$ such that $|C'/C| \le \delta$ implies
$E'/E - C'/C > \varepsilon$ ($H^*_2$), $E'/E \ge C'/C$ ($H_3$), the trajectory is bounded ($H_B$),
and $C(t) \to 0$ implies $E(t) \to 0$ ($H_Z$). Then $C(t) \to 0$ and $E(t) \to 0$ as
$t \to \infty$.

Source: as stated on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3,
Propositions 4–5, Theorem 6 and Proposition 8)][akhavan2019population] (not read; unverified). -/
theorem IsHStarTrajectory.tendsto_zero {x : ℝ → Fin 3 → ℝ} (h : IsHStarTrajectory x) :
    Tendsto (fun t => x t 1) atTop (𝓝 0) ∧ Tendsto (fun t => x t 2) atTop (𝓝 0) := by
  suffices hC : Tendsto (fun t => x t 1) atTop (𝓝 0) from ⟨hC, h.dependence hC⟩
  obtain ⟨ε, δ, hε, hδ, hshort⟩ := h.shortage
  obtain ⟨K, hK⟩ := h.bounded
  -- the per capita rates are the derivatives of the logarithms
  have hlog : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => Real.log (x s i))
      (deriv (fun s => x s i) t / x t i) t :=
    fun t ht i => (h.differentiableAt t ht i).hasDerivAt.log (h.pos t ht i).ne'
  have hcu := h.rate_uniformContinuousOn 1
  by_cases hfreq : ∃ᶠ t in atTop, |deriv (fun s => x s 1) t / x t 1| ≤ δ / 2
  · -- the ratio `E / C` grows without bound
    have hρd : ∀ t, 0 ≤ t → HasDerivAt (fun s => Real.log (x s 2) - Real.log (x s 1))
        (deriv (fun s => x s 2) t / x t 2 - deriv (fun s => x s 1) t / x t 1) t :=
      fun t ht => (hlog t ht 2).sub (hlog t ht 1)
    have hρmono : MonotoneOn (fun s => Real.log (x s 2) - Real.log (x s 1)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t ht => (hρd t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        exact (hρd t ht.le).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hρd t ht.le).deriv]
        exact sub_nonneg.2 (h.elite t ht.le)
    obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1 hcu (δ / 2) (by positivity)
    -- a time with `|C'/C| ≤ δ/2` starts a gain of `ε η / 2` in `log (E / C)`
    have hgain : ∀ t, 0 ≤ t → |deriv (fun s => x s 1) t / x t 1| ≤ δ / 2 →
        Real.log (x t 2) - Real.log (x t 1) + ε * (η / 2) ≤
          Real.log (x (t + η / 2) 2) - Real.log (x (t + η / 2) 1) := by
      intro t ht hct
      have hd : ∀ s, t ≤ s → HasDerivAt
          (fun s => Real.log (x s 2) - Real.log (x s 1) - ε * s)
          (deriv (fun s => x s 2) s / x s 2 - deriv (fun s => x s 1) s / x s 1 - ε * 1) s :=
        fun s hs => (hρd s (ht.trans hs)).sub ((hasDerivAt_id s).const_mul ε)
      have hmono : MonotoneOn (fun s => Real.log (x s 2) - Real.log (x s 1) - ε * s)
          (Icc t (t + η / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun s hs => (hd s hs.1).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          exact (hd s hs.1.le).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs0 : 0 ≤ s := ht.trans hs.1.le
          rw [(hd s hs.1.le).deriv]
          have hdist : dist s t < η := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
            linarith [hs.2]
          have hclose := hηu s hs0 t ht hdist
          rw [Real.dist_eq] at hclose
          have hcs : |deriv (fun s => x s 1) s / x s 1| ≤ δ := by
            have := abs_sub_abs_le_abs_sub (deriv (fun s => x s 1) s / x s 1)
              (deriv (fun s => x s 1) t / x t 1)
            linarith
          have := hshort s hs0 hcs
          linarith
      have := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      simp only at this
      linarith
    -- so `log (E / C)` is unbounded
    have hunb : ∀ n : ℕ, ∃ t, 0 ≤ t ∧ Real.log (x 0 2) - Real.log (x 0 1) + n * (ε * (η / 2)) ≤
        Real.log (x t 2) - Real.log (x t 1) := by
      intro n
      induction n with
      | zero => exact ⟨0, le_rfl, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht, hρt⟩ := ih
        obtain ⟨b, hb, hcb⟩ := Filter.frequently_atTop.1 hfreq t
        have hb0 : 0 ≤ b := ht.trans hb
        refine ⟨b + η / 2, by positivity, ?_⟩
        have h1 := hgain b hb0 hcb
        have h2 := hρmono ht hb0 hb
        simp only at h2
        push_cast
        linarith
    have hρtop : Tendsto (fun s => Real.log (x s 2) - Real.log (x s 1)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro L
      obtain ⟨n, hn⟩ := exists_nat_ge ((L - (Real.log (x 0 2) - Real.log (x 0 1))) /
        (ε * (η / 2)))
      obtain ⟨t, ht, hρt⟩ := hunb n
      refine ⟨t, fun a ha => ?_⟩
      have h1 := hρmono ht (ht.trans ha) ha
      have h2 : L - (Real.log (x 0 2) - Real.log (x 0 1)) ≤ n * (ε * (η / 2)) := by
        rwa [div_le_iff₀ (by positivity)] at hn
      simp only at h1
      linarith
    -- `C = E e^{-log (E / C)} ≤ K e^{-log (E / C)}`
    have hlim : Tendsto (fun t => K * Real.exp (-(Real.log (x t 2) - Real.log (x t 1))))
        atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hρtop)).const_mul K
      simpa using this
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 0] with t ht using (h.pos t ht 1).le
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have hC := h.pos t ht 1
      have hE := h.pos t ht 2
      have hx : x t 1 = x t 2 * Real.exp (-(Real.log (x t 2) - Real.log (x t 1))) := by
        rw [neg_sub, Real.exp_sub, Real.exp_log hC, Real.exp_log hE]
        field_simp
      calc x t 1 = x t 2 * Real.exp (-(Real.log (x t 2) - Real.log (x t 1))) := hx
        _ ≤ K * Real.exp (-(Real.log (x t 2) - Real.log (x t 1))) :=
          mul_le_mul_of_nonneg_right (hK t ht 2) (Real.exp_pos _).le
  · -- eventually `|C'/C| > δ/2`, so `C'/C` keeps one sign
    rw [Filter.not_frequently] at hfreq
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hfreq
    have hT0 : 0 ≤ max T₀ 0 := le_max_right _ _
    have hT : ∀ t, max T₀ 0 ≤ t → δ / 2 < |deriv (fun s => x s 1) t / x t 1| :=
      fun t ht => lt_of_not_ge (hT₀ t ((le_max_left _ _).trans ht))
    have hcc : ContinuousOn (fun t => deriv (fun s => x s 1) t / x t 1) (Icc (max T₀ 0) 0 ∪
        Ici (max T₀ 0)) :=
      hcu.continuousOn.mono fun t ht => by
        rcases ht with ht | ht
        · exact le_trans hT0 ht.1
        · exact le_trans hT0 ht
    -- no zero of the rate after `T`
    have hne : ∀ t, max T₀ 0 ≤ t → deriv (fun s => x s 1) t / x t 1 ≠ 0 := fun t ht h0 => by
      have := hT t ht
      rw [h0, abs_zero] at this
      linarith
    have hsign : (∀ t, max T₀ 0 ≤ t → deriv (fun s => x s 1) t / x t 1 < -(δ / 2)) ∨
        (∀ t, max T₀ 0 ≤ t → δ / 2 < deriv (fun s => x s 1) t / x t 1) := by
      have hconst : ∀ t, max T₀ 0 ≤ t → (0 < deriv (fun s => x s 1) t / x t 1 ↔
          0 < deriv (fun s => x s 1) (max T₀ 0) / x (max T₀ 0) 1) := by
        intro t ht
        have hc : ContinuousOn (fun t => deriv (fun s => x s 1) t / x t 1) (Icc (max T₀ 0) t) :=
          hcc.mono fun s hs => Or.inr hs.1
        constructor
        · intro hpos
          by_contra hnp
          push Not at hnp
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht hc ⟨hnp, hpos.le⟩
          exact hne s hs.1 hs0
        · intro hpos
          by_contra hnp
          push Not at hnp
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hc ⟨hnp, hpos.le⟩
          exact hne s hs.1 hs0
      rcases lt_or_gt_of_ne (hne _ le_rfl) with hneg | hpos
      · left
        intro t ht
        have h1 := hT t ht
        have h2 : ¬ 0 < deriv (fun s => x s 1) t / x t 1 := fun hp =>
          absurd ((hconst t ht).1 hp) (not_lt.2 hneg.le)
        push Not at h2
        rw [abs_of_nonpos h2] at h1
        linarith
      · right
        intro t ht
        have h1 := hT t ht
        have h2 := (hconst t ht).2 hpos
        rw [abs_of_pos h2] at h1
        exact h1
    have hlogC : ∀ t, 0 ≤ t → HasDerivAt (fun s => Real.log (x s 1))
        (deriv (fun s => x s 1) t / x t 1) t := fun t ht => hlog t ht 1
    rcases hsign with hneg | hpos
    · -- `log C` decreases at rate at least `δ / 2`, so `C → 0`
      have hanti : AntitoneOn (fun s => Real.log (x s 1) + δ / 2 * s) (Ici (max T₀ 0)) := by
        have hd : ∀ s, max T₀ 0 ≤ s → HasDerivAt (fun s => Real.log (x s 1) + δ / 2 * s)
            (deriv (fun s => x s 1) s / x s 1 + δ / 2 * 1) s :=
          fun s hs => (hlogC s (hT0.trans hs)).add ((hasDerivAt_id s).const_mul (δ / 2))
        apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          exact (hd s hs.le).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          rw [(hd s hs.le).deriv]
          linarith [hneg s hs.le]
      have hlogtend : Tendsto (fun t => Real.log (x t 1)) atTop atBot := by
        rw [tendsto_atTop_atBot]
        intro L
        refine ⟨max (max T₀ 0) ((Real.log (x (max T₀ 0) 1) + δ / 2 * max T₀ 0 - L) / (δ / 2)),
          fun a ha => ?_⟩
        have ha1 : max T₀ 0 ≤ a := (le_max_left _ _).trans ha
        have ha2 : (Real.log (x (max T₀ 0) 1) + δ / 2 * max T₀ 0 - L) / (δ / 2) ≤ a :=
          (le_max_right _ _).trans ha
        have h1 := hanti le_rfl ha1 ha1
        rw [div_le_iff₀ (by positivity)] at ha2
        simp only at h1
        linarith
      refine (Real.tendsto_exp_atBot.comp hlogtend).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [Real.exp_log (h.pos t ht 1)]
    · -- `log C` increases at rate at least `δ / 2`, contradicting boundedness
      exfalso
      have hmono : MonotoneOn (fun s => Real.log (x s 1) - δ / 2 * s) (Ici (max T₀ 0)) := by
        have hd : ∀ s, max T₀ 0 ≤ s → HasDerivAt (fun s => Real.log (x s 1) - δ / 2 * s)
            (deriv (fun s => x s 1) s / x s 1 - δ / 2 * 1) s :=
          fun s hs => (hlogC s (hT0.trans hs)).sub ((hasDerivAt_id s).const_mul (δ / 2))
        apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          exact (hd s hs.le).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          rw [(hd s hs.le).deriv]
          linarith [hpos s hs.le]
      have hK0 : 0 < K := (h.pos 0 le_rfl 1).trans_le (hK 0 le_rfl 1)
      set a := max (max T₀ 0) ((Real.log K - Real.log (x (max T₀ 0) 1) + δ / 2 * max T₀ 0) /
        (δ / 2) + 1)
      have ha1 : max T₀ 0 ≤ a := le_max_left _ _
      have ha2 : (Real.log K - Real.log (x (max T₀ 0) 1) + δ / 2 * max T₀ 0) / (δ / 2) + 1 ≤ a :=
        le_max_right _ _
      have h1 := hmono le_rfl ha1 ha1
      have h2 : Real.log (x a 1) ≤ Real.log K :=
        Real.log_le_log (h.pos a (hT0.trans ha1) 1) (hK a (hT0.trans ha1) 1)
      have h3 : Real.log K - Real.log (x (max T₀ 0) 1) + δ / 2 * max T₀ 0 + δ / 2 ≤
          δ / 2 * a := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 2)).1 (by linarith : (Real.log K -
          Real.log (x (max T₀ 0) 1) + δ / 2 * max T₀ 0) / (δ / 2) ≤ a - 1)
        nlinarith
      simp only at h1
      nlinarith

/-- **A trapping box.** Let $x(t) = (B(t), C(t), E(t))$, $t \ge 0$, have positive differentiable
coordinates, and let $B_4, C_5$ be real numbers such that $B' < 0$ whenever $B \ge B_4$ ($H_4$),
and $C' \le 0$ and $E' \le 0$ whenever $B \le B_4$ and $C + E \ge C_5$ ($H_5$). If $x(0)$ lies in
the box $[0, B_4] \times [0, C_5]^2$, then $x(t)$ lies in that box for every $t \ge 0$; in
particular the trajectory is bounded.

Conventions: the conditions on the derivatives are required at the times $t \ge 0$.

Source: as stated on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$))][akhavan2019population]
(not read; unverified). -/
theorem mem_trappingBox {x : ℝ → Fin 3 → ℝ} {B₄ C₅ : ℝ} (hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i)
    (hdiff : ∀ t, 0 ≤ t → ∀ i, DifferentiableAt ℝ (fun s => x s i) t)
    (h4 : ∀ t, 0 ≤ t → B₄ ≤ x t 0 → deriv (fun s => x s 0) t < 0)
    (h5 : ∀ t, 0 ≤ t → x t 0 ≤ B₄ → C₅ ≤ x t 1 + x t 2 →
      deriv (fun s => x s 1) t ≤ 0 ∧ deriv (fun s => x s 2) t ≤ 0)
    (h0 : x 0 ∈ Icc (0 : Fin 3 → ℝ) ![B₄, C₅, C₅]) :
    ∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) ![B₄, C₅, C₅] := by
  have hB : ∀ t, 0 ≤ t → x t 0 ≤ B₄ :=
    le_of_deriv_nonpos_of_lt (fun t ht => hdiff t ht 0) (h0.2 0)
      fun t ht hlt => (h4 t ht hlt.le).le
  have hC : ∀ t, 0 ≤ t → x t 1 ≤ C₅ :=
    le_of_deriv_nonpos_of_lt (fun t ht => hdiff t ht 1) (h0.2 1)
      fun t ht hlt => (h5 t ht (hB t ht) (by linarith [hpos t ht 2])).1
  have hE : ∀ t, 0 ≤ t → x t 2 ≤ C₅ :=
    le_of_deriv_nonpos_of_lt (fun t ht => hdiff t ht 2) (h0.2 2)
      fun t ht hlt => (h5 t ht (hB t ht) (by linarith [hpos t ht 1])).2
  intro t ht
  refine ⟨fun i => (hpos t ht i).le, fun i => ?_⟩
  fin_cases i
  · exact hB t ht
  · exact hC t ht
  · exact hE t ht

/-- **Parameters of the Elite-dominated HANDY model.** Constants $\sigma > 0$ and
$\xi_1 < 0 < \xi_2$, and functions $\lambda, \gamma, \varepsilon, \rho, \nu, \kappa$ of the time
$t$ that are bounded and $C^1$ with bounded derivatives, with
$\inf\lambda, \inf\gamma, \inf\varepsilon, \inf\rho, \inf\nu > 0$ and $\inf\kappa > 1$. Constant
parameters with $\lambda, \gamma, \varepsilon, \rho, \nu > 0$ and $\kappa > 1$ are the special
case of constant functions.

Source: as defined on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3,
Propositions 4–5, Theorem 6 and Proposition 8)][akhavan2019population] (not read; unverified). -/
structure HandyParams where
  /-- The function $\lambda$ in the growth term of wild food. -/
  lam : ℝ → ℝ
  /-- The function $\gamma$ in the growth term of wild food. -/
  γ : ℝ → ℝ
  /-- The function $\varepsilon$, the decay rate of stored food. -/
  ε : ℝ → ℝ
  /-- The function $\rho$ in the food ratio $Z$. -/
  ρ : ℝ → ℝ
  /-- The function $\nu$ in the transfer term $\nu B_{\mathrm{Env}} C$. -/
  ν : ℝ → ℝ
  /-- The function $\kappa$ weighting the Elites in $C + \kappa E$. -/
  κ : ℝ → ℝ
  /-- The constant $\sigma$ in the consumption term. -/
  σ : ℝ
  /-- The constant $\xi_1$, the minimum per capita change rate. -/
  ξ₁ : ℝ
  /-- The constant $\xi_2$, the maximum per capita change rate. -/
  ξ₂ : ℝ
  σ_pos : 0 < σ
  ξ₁_neg : ξ₁ < 0
  ξ₂_pos : 0 < ξ₂
  regular : ∀ f ∈ ({lam, γ, ε, ρ, ν, κ} : Set (ℝ → ℝ)), ContDiff ℝ 1 f ∧
    (∃ M, ∀ t, |f t| ≤ M) ∧ (∃ M, ∀ t, |deriv f t| ≤ M) ∧ ∃ m, 0 < m ∧ ∀ t, m ≤ f t
  one_lt_inf_κ : ∃ m, 1 < m ∧ ∀ t, m ≤ κ t

/-- **The Elite-dominated HANDY model.** A state
$(B_{\mathrm{Env}}, B_{\mathrm{Stor}}, C, E) \in \mathbb{R}^4$ lists wild food, stored food,
Commoners and Elites, and with parameters as above the model at time $t$ is

$$
\begin{aligned}
B_{\mathrm{Env}}' &= \gamma B_{\mathrm{Env}}\Big(1 - \frac{B_{\mathrm{Env}}}{\lambda}\Big)
  - \nu B_{\mathrm{Env}} C, \\
B_{\mathrm{Stor}}' &= \nu B_{\mathrm{Env}} C - \sigma (C + \kappa E)\min\{1, Z\}
  - \varepsilon B_{\mathrm{Stor}}, \\
C' &= G(Z)\,C, \qquad E' = G(\kappa Z)\,E,
\end{aligned}
$$

with $Z = (B_{\mathrm{Stor}}/\rho)/(C + \kappa E)$, $G(z) = \xi_1 + (\xi_2 - \xi_1)\min\{1, z\}$,
and $\lambda, \gamma, \varepsilon, \rho, \nu, \kappa$ evaluated at $t$; this is the right-hand
side at time $t$.

Conventions: a quotient with denominator $0$ is read as $0$.

Source: as defined on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3,
Propositions 4–5, Theorem 6 and Proposition 8)][akhavan2019population] (not read; unverified). -/
noncomputable def handyField (P : HandyParams) (t : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![P.γ t * y 0 * (1 - y 0 / P.lam t) - P.ν t * y 0 * y 2,
    P.ν t * y 0 * y 2 - P.σ * (y 2 + P.κ t * y 3) * min 1 (y 1 / P.ρ t / (y 2 + P.κ t * y 3)) -
      P.ε t * y 1,
    (P.ξ₁ + (P.ξ₂ - P.ξ₁) * min 1 (y 1 / P.ρ t / (y 2 + P.κ t * y 3))) * y 2,
    (P.ξ₁ + (P.ξ₂ - P.ξ₁) * min 1 (P.κ t * (y 1 / P.ρ t / (y 2 + P.κ t * y 3)))) * y 3]

theorem handyField_eq (P : HandyParams) (t : ℝ) (y : Fin 4 → ℝ) :
    handyField P t y =
      ![P.γ t * y 0 * (1 - y 0 / P.lam t) - P.ν t * y 0 * y 2,
        P.ν t * y 0 * y 2 - P.σ * (y 2 + P.κ t * y 3) * min 1 (y 1 / P.ρ t / (y 2 + P.κ t * y 3)) -
          P.ε t * y 1,
        (P.ξ₁ + (P.ξ₂ - P.ξ₁) * min 1 (y 1 / P.ρ t / (y 2 + P.κ t * y 3))) * y 2,
        (P.ξ₁ + (P.ξ₂ - P.ξ₁) * min 1 (P.κ t * (y 1 / P.ρ t / (y 2 + P.κ t * y 3)))) * y 3] := by
  unfold handyField
  rfl

/-- **Elite domination and $H^*_2$ in the HANDY model.** Let
$x(t) = (B_{\mathrm{Env}}(t), B_{\mathrm{Stor}}(t), C(t), E(t))$ be a trajectory of the
Elite-dominated HANDY model with parameters as above: its derivative at every time $t \ge 0$ is
the right-hand side of the model. There are $\varepsilon, \delta > 0$, depending only on the
parameters, such that at every time $t \ge 0$ with $B_{\mathrm{Stor}}(t) \ge 0$, $C(t) > 0$ and
$E(t) > 0$: $E'/E \ge C'/C$ (the hypothesis $H_3$), and $|C'/C| \le \delta$ implies
$E'/E - C'/C > \varepsilon$ (the hypothesis $H^*_2$).

Source: derived here from the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3,
Propositions 4–5, Theorem 6 and Proposition 8)][akhavan2019population] (not read; unverified). -/
theorem handy_elite_shortage (P : HandyParams) {x : ℝ → Fin 4 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (handyField P t (x t)) t) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t, 0 ≤ t → 0 ≤ x t 1 → 0 < x t 2 → 0 < x t 3 →
      deriv (fun s => x s 2) t / x t 2 ≤ deriv (fun s => x s 3) t / x t 3 ∧
      (|deriv (fun s => x s 2) t / x t 2| ≤ δ →
        ε < deriv (fun s => x s 3) t / x t 3 - deriv (fun s => x s 2) t / x t 2) := by
  obtain ⟨mρ, hmρ, hρ⟩ := ((P.regular P.ρ (by simp)).2.2.2)
  obtain ⟨mκ, hmκ, hκ⟩ := P.one_lt_inf_κ
  have ha : 0 < P.ξ₂ - P.ξ₁ := by linarith [P.ξ₁_neg, P.ξ₂_pos]
  set z₀ := -P.ξ₁ / (P.ξ₂ - P.ξ₁) with hz₀
  have hz₀pos : 0 < z₀ := div_pos (by linarith [P.ξ₁_neg]) ha
  have hz₀lt : z₀ < 1 := by
    rw [hz₀, div_lt_one ha]
    linarith [P.ξ₂_pos]
  refine ⟨(P.ξ₂ - P.ξ₁) * min ((1 - z₀) / 2) ((mκ - 1) * z₀ / 2) / 2,
    (P.ξ₂ - P.ξ₁) * min z₀ (1 - z₀) / 2, ?_, ?_, fun t ht hS hC hE => ?_⟩
  · have : 0 < min ((1 - z₀) / 2) ((mκ - 1) * z₀ / 2) :=
      lt_min (by linarith) (by have : 0 < mκ - 1 := by linarith
                               positivity)
    positivity
  · have : 0 < min z₀ (1 - z₀) := lt_min hz₀pos (by linarith)
    positivity
  -- the per capita rates of `C` and `E` are `G(Z)` and `G(κ Z)`
  set Z := x t 1 / P.ρ t / (x t 2 + P.κ t * x t 3) with hZ
  have hκt : 1 < P.κ t := hmκ.trans_le (hκ t)
  have hZ0 : 0 ≤ Z := by
    have : 0 < x t 2 + P.κ t * x t 3 := by nlinarith
    have : 0 < P.ρ t := hmρ.trans_le (hρ t)
    positivity
  have hdC : deriv (fun s => x s 2) t / x t 2 = P.ξ₁ + (P.ξ₂ - P.ξ₁) * min 1 Z := by
    rw [(hasDerivAt_pi.1 (hx t ht) 2).deriv, handyField_eq]
    simp only [Matrix.cons_val]
    exact mul_div_cancel_right₀ _ hC.ne'
  have hdE : deriv (fun s => x s 3) t / x t 3 = P.ξ₁ + (P.ξ₂ - P.ξ₁) * min 1 (P.κ t * Z) := by
    rw [(hasDerivAt_pi.1 (hx t ht) 3).deriv, handyField_eq]
    simp only [Matrix.cons_val]
    exact mul_div_cancel_right₀ _ hE.ne'
  rw [hdC, hdE]
  have hZκ : Z ≤ P.κ t * Z := le_mul_of_one_le_left hZ0 hκt.le
  refine ⟨by nlinarith [min_le_min_left 1 hZκ], fun hδ => ?_⟩
  -- near the root `z₀` of `G`, the rate `G` jumps by a fixed amount from `Z` to `κ Z`
  have hw : |min 1 Z - z₀| ≤ min z₀ (1 - z₀) / 2 := by
    have h1 : P.ξ₁ + (P.ξ₂ - P.ξ₁) * min 1 Z = (P.ξ₂ - P.ξ₁) * (min 1 Z - z₀) := by
      rw [hz₀]
      field_simp
      ring
    rw [h1, abs_mul, abs_of_pos ha] at hδ
    nlinarith
  have hlow : z₀ / 2 ≤ min 1 Z := by
    have := (abs_le.1 hw).1
    have := min_le_left z₀ (1 - z₀)
    linarith
  have hup : min 1 Z < 1 := by
    have := (abs_le.1 hw).2
    have := min_le_right z₀ (1 - z₀)
    linarith
  have hZeq : min 1 Z = Z := min_eq_right (le_of_lt (by
    by_contra hge
    push Not at hge
    rw [min_eq_left hge] at hup
    exact lt_irrefl _ hup))
  rw [hZeq] at hlow hup ⊢
  have hjump : min ((1 - z₀) / 2) ((mκ - 1) * z₀ / 2) ≤ min 1 (P.κ t * Z) - Z := by
    rcases le_total 1 (P.κ t * Z) with h1 | h1
    · rw [min_eq_left h1]
      have : Z ≤ (1 + z₀) / 2 := by
        have h2 := (abs_le.1 hw).2
        rw [hZeq] at h2
        have h3 := min_le_right z₀ (1 - z₀)
        linarith
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h1]
      refine (min_le_right _ _).trans ?_
      have : (mκ - 1) * z₀ / 2 ≤ (P.κ t - 1) * Z := by
        have hκm : mκ - 1 ≤ P.κ t - 1 := by linarith [hκ t]
        nlinarith
      linarith
  have hpos : 0 < min ((1 - z₀) / 2) ((mκ - 1) * z₀ / 2) :=
    lt_min (by linarith) (by have : 0 < mκ - 1 := by linarith
                             positivity)
  nlinarith

end Domains.Biology.PopulationDynamics.EliteDominatedCollapse
