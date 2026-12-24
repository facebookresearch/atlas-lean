/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorVolumeConservation.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Domains.Biology.Dynamics.ReplicatorVolumeConservation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.SmoothDependence
import MathlibExt.Dynamics.Ergodic.PoincareRecurrence

/-!
# Poincaré recurrence of zero-sum polymatrix replicator dynamics

Replicator dynamics of a graphical polymatrix game with self-loops whose payoff block matrix is
antisymmetric (zero-sum). When the game has a Nash equilibrium `p` with positive coordinates, the
sum over players of the relative entropies `KL(p_i ‖ x_i)` is a constant of motion, every
interior solution stays a positive distance from the boundary, and the dynamics are Poincaré
recurrent: in cumulative-payoff space the flow preserves Lebesgue measure and has invariant
sublevel sets of finite measure.

## Main definitions

* `Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.IsZeroSum`: zero-sum polymatrix games.
* `Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.IsPolymatrixSolution`: solutions of the
  replicator equation of a polymatrix game.
* `Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.IsPolymatrixNash`: Nash equilibria of a
  polymatrix game.
* `Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.IsPoincareRecurrent`: Poincaré recurrence
  of polymatrix replicator dynamics.

## References

* [V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and cycles in
  evolutionary and algorithmic game theory* (§5, Theorem 5, Lemmas 1 and 2; Appendices B
  and C)][boone2019darwin]
-/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped NNReal Topology

namespace Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence

/-! ### Flows of globally Lipschitz fields

The flow of a globally Lipschitz `C¹` field on a finite-dimensional space, Liouville's formula and
Poincaré recurrence on invariant sets of finite measure, as private helpers. -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : E → E} {L : ℝ≥0}

-- Global existence and uniqueness of the solution of `y' = F y` through `x` at time `0`, for a
-- globally Lipschitz field `F`.
private theorem existsUnique_solution (hF : LipschitzWith L F) (x : E) :
    ∃! y : ℝ → E, y 0 = x ∧ ∀ t, HasDerivAt y (F (y t)) t :=
  MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ => F) 0 x L (hF.continuous.comp continuous_snd) fun _ => hF

-- For a globally Lipschitz field `F` on a finite-dimensional real normed space, `flow hF t x` is
-- the value at time `t` of the unique solution `y : ℝ → E` of `y' = F y` with `y 0 = x`.
private noncomputable def flow (hF : LipschitzWith L F) (t : ℝ) (x : E) : E :=
  (existsUnique_solution hF x).exists.choose t

private theorem flow_zero (hF : LipschitzWith L F) (x : E) : flow hF 0 x = x :=
  (existsUnique_solution hF x).exists.choose_spec.1

private theorem hasDerivAt_flow (hF : LipschitzWith L F) (x : E) (t : ℝ) :
    HasDerivAt (fun s => flow hF s x) (F (flow hF t x)) t :=
  (existsUnique_solution hF x).exists.choose_spec.2 t

-- Every solution of `y' = F y` with `y 0 = x` is the orbit of `x` under the flow.
private theorem eq_flow (hF : LipschitzWith L F) {x : E} {y : ℝ → E} (h0 : y 0 = x)
    (hy : ∀ t, HasDerivAt y (F (y t)) t) (t : ℝ) : y t = flow hF t x := by
  have := (existsUnique_solution hF x).unique ⟨h0, hy⟩
    (existsUnique_solution hF x).exists.choose_spec
  exact congrFun this t

-- The flow is a group action of `ℝ`: `flow (s + t) = flow t ∘ flow s`.
private theorem flow_add (hF : LipschitzWith L F) (s t : ℝ) (x : E) :
    flow hF (s + t) x = flow hF t (flow hF s x) :=
  eq_flow hF (y := fun u => flow hF (s + u) x) (x := flow hF s x) (by simp)
    (fun u => HasDerivAt.comp_const_add s u (hasDerivAt_flow hF x (s + u))) t

private theorem flow_neg_flow (hF : LipschitzWith L F) (t : ℝ) (x : E) :
    flow hF (-t) (flow hF t x) = x := by
  rw [← flow_add, add_neg_cancel, flow_zero]

private theorem flow_flow_neg (hF : LipschitzWith L F) (t : ℝ) (x : E) :
    flow hF t (flow hF (-t) x) = x := by
  rw [← flow_add, neg_add_cancel, flow_zero]

-- The iterates of the time-`1` map are the flow at integer times.
private theorem iterate_flow_one (hF : LipschitzWith L F) (n : ℕ) (x : E) :
    (flow hF 1)^[n] x = flow hF n x := by
  induction n with
  | zero => simp [flow_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← flow_add]
    push_cast
    rfl

private theorem continuous_flow_time (hF : LipschitzWith L F) (x : E) :
    Continuous fun t => flow hF t x :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_flow hF x t).continuousAt

-- The coefficient `s ↦ DF (φ_s x)` of the variational equation along the orbit of `x`.
private noncomputable def coeff (hF : LipschitzWith L F) (q : ℝ × E) : E →L[ℝ] E :=
  fderiv ℝ F (flow hF q.1 q.2)

-- For a `C¹` globally Lipschitz field, the time-`t` map of the flow has derivative at `x` the
-- solution operator of the variational equation `w' = DF (φ_s x) w`, `w 0 = id`, at time `t`.
private theorem hasFDerivAt_flow (hF : LipschitzWith L F) (hC : ContDiff ℝ 1 F) (t : ℝ) (x : E) :
    HasFDerivAt (flow hF t) (ODE.linearSolutionOperator (coeff hF) 0 (t, x)) x :=
  ODE.hasFDerivAt_solutions_initial (θ := fun q => flow hF q.1 q.2) (U := univ) (U₀ := univ)
    (J := univ) isOpen_univ isOpen_univ isOpen_univ ordConnected_univ hC.contDiffOn
    (fun _ _ => mem_univ _) (fun x _ => flow_zero hF x)
    (fun x _ s _ => (hasDerivAt_flow hF x s).hasDerivWithinAt) (mem_univ _) (mem_univ t)
    (mem_univ x)

private theorem continuous_coeff_time (hF : LipschitzWith L F) (hC : ContDiff ℝ 1 F) (x : E) :
    Continuous fun s => coeff hF (s, x) :=
  (hC.continuous_fderiv (by norm_num)).comp (continuous_flow_time hF x)

-- The solution operator of the variational equation solves it on all of `ℝ`.
private theorem hasDerivAt_linearSolutionOperator_coeff (hF : LipschitzWith L F)
    (hC : ContDiff ℝ 1 F)
    (x : E) (t : ℝ) :
    HasDerivAt (fun s => ODE.linearSolutionOperator (coeff hF) 0 (s, x))
      ((coeff hF (t, x)).comp (ODE.linearSolutionOperator (coeff hF) 0 (t, x))) t := by
  have ha : min 0 t - 1 < max 0 t + 1 := by
    linarith [min_le_max (a := (0 : ℝ)) (b := t)]
  refine ODE.hasDerivAt_linearSolutionOperator (a := min 0 t - 1) (b := max 0 t + 1)
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
    (continuous_coeff_time hF hC x).continuousOn

-- For a `C¹` globally Lipschitz field `F`, the determinant of the derivative of the time-`t` map at
-- `x` is `exp ∫₀ᵗ tr DF (φ_s x) ds`.
private theorem det_fderiv_flow (hF : LipschitzWith L F) (hC : ContDiff ℝ 1 F) (t : ℝ) (x : E) :
    (ODE.linearSolutionOperator (coeff hF) 0 (t, x) : E →ₗ[ℝ] E).det =
      Real.exp (∫ s in (0 : ℝ)..t, LinearMap.trace ℝ E (coeff hF (s, x) : E →ₗ[ℝ] E)) := by
  classical
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  let Tc := LinearMap.toContinuousLinearMap T
  have hT : ∀ M : E →L[ℝ] E, Tc M = LinearMap.toMatrix b b M := fun _ => rfl
  let Φ := fun s => Tc (ODE.linearSolutionOperator (coeff hF) 0 (s, x))
  let A := fun s => Tc (coeff hF (s, x))
  have hA : Continuous A := Tc.continuous.comp (continuous_coeff_time hF hC x)
  have hΦ0 : Φ 0 = 1 := by
    simp only [Φ, ODE.linearSolutionOperator_self, hT]
    exact LinearMap.toMatrix_id b
  have hΦ : ∀ s, HasDerivAt Φ (A s * Φ s) s := fun s => by
    have h1 := (hasDerivAt_linearSolutionOperator_coeff hF hC x s).hasFDerivAt
    have h2 := (Tc.hasFDerivAt (x := ODE.linearSolutionOperator (coeff hF) 0 (s, x))).comp s h1
    have h3 : Tc.comp (ContinuousLinearMap.toSpanSingleton ℝ ((coeff hF (s, x)).comp
        (ODE.linearSolutionOperator (coeff hF) 0 (s, x)))) =
        ContinuousLinearMap.toSpanSingleton ℝ (A s * Φ s) := by
      refine ContinuousLinearMap.ext fun r => ?_
      simp [Φ, A, hT, LinearMap.toMatrix_comp b b b]
    exact h2.congr_fderiv h3
  have h :=
    MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_liouville_det
    A 0 hA Φ hΦ0 hΦ t
  rw [hΦ0, Matrix.det_one, one_mul] at h
  simp only [Φ, A, hT, LinearMap.det_toMatrix] at h
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [LinearMap.trace_eq_matrix_trace ℝ b]

-- Let `F` be a `C¹` globally Lipschitz vector field on a finite-dimensional real normed space whose
-- derivative has trace zero at every point. Then for every time `t` the time-`t` map of its flow
-- preserves every additive Haar measure `μ`.
private theorem measurePreserving_flow [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hF : LipschitzWith L F) (hC : ContDiff ℝ 1 F)
    (hdiv : ∀ y, LinearMap.trace ℝ E (fderiv ℝ F y : E →ₗ[ℝ] E) = 0) (t : ℝ) :
    MeasurePreserving (flow hF t) μ μ := by
  have hdet : ∀ s x, (ODE.linearSolutionOperator (coeff hF) 0 (s, x) : E →ₗ[ℝ] E).det = 1 :=
    fun s x => by simp [det_fderiv_flow hF hC, coeff, hdiv]
  have himage : ∀ s, ∀ S : Set E, MeasurableSet S → μ (flow hF s '' S) = μ S := fun s S hS => by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hS
      (fun x _ => (hasFDerivAt_flow hF hC s x).hasFDerivWithinAt)
      (fun x _ y _ hxy => by simpa [flow_neg_flow] using congrArg (flow hF (-s)) hxy)]
    simp [ContinuousLinearMap.det, hdet]
  have hmeas : ∀ s, Measurable (flow hF s) := fun s =>
    (continuous_iff_continuousAt.2 fun x => (hasFDerivAt_flow hF hC s x).continuousAt).measurable
  refine ⟨hmeas t, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (hmeas t) hS]
  have hpre : flow hF t ⁻¹' S = flow hF (-t) '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨flow hF t x, hx, flow_neg_flow hF t x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [Set.mem_preimage, flow_flow_neg] using hy
  rw [hpre, himage (-t) S hS]


end Flow

section Recurrence

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

-- Let `T` preserve the measure `μ`, and let `K 0, K 1, …` be measurable sets covering the space
-- with `T⁻¹ (K k) = K k` and `μ (K k) < ∞` for every `k`. Then for every measurable set `U`, almost
-- every point of `U` returns to `U` under `T` infinitely often.
private theorem ae_frequently_mem_of_mem_of_invariant (hT : MeasurePreserving T μ μ) {K : ℕ → Set α}
    (hKm : ∀ k, MeasurableSet (K k)) (hKinv : ∀ k, T ⁻¹' K k = K k) (hKfin : ∀ k, μ (K k) < ⊤)
    (hcover : ⋃ k, K k = univ) {U : Set α} (hU : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, T^[n] x ∈ U := by
  have hk : ∀ k, ∀ᵐ x ∂μ, x ∈ K k → x ∈ U → ∃ᶠ n in atTop, T^[n] x ∈ U := fun k => by
    have hTk : MeasurePreserving T (μ.restrict (K k)) (μ.restrict (K k)) := by
      simpa [hKinv k] using hT.restrict_preimage (hKm k)
    have : IsFiniteMeasure (μ.restrict (K k)) := isFiniteMeasure_restrict.2 (hKfin k).ne
    have h := MathlibExt.Dynamics.Ergodic.PoincareRecurrence.ae_frequently_mem_of_mem hTk hU
    exact (ae_restrict_iff' (hKm k)).1 h
  filter_upwards [ae_all_iff.2 hk] with x hx hxU
  obtain ⟨k, hxk⟩ := mem_iUnion.1 (hcover ▸ mem_univ x : x ∈ ⋃ k, K k)
  exact hx k hxk hxU


end Recurrence

open Domains.Biology.Dynamics.ReplicatorVolumeConservation

section Polymatrix

variable {V : Type*} [Fintype V] {m : V → ℕ}

/-- **Zero-sum polymatrix game.** Let $G$ be a polymatrix game with self-loops: finitely many
players (possibly none), player $i$ with the $m_i + 1$ actions $0, 1, \dots, m_i$, and a payoff
matrix $A^{i,j}$ for every pair of players $i, j$, whose rows are the actions of $i$ and whose
columns are the actions of $j$. It is zero-sum when its payoff block matrix is antisymmetric:
$A^{i,j}_{a,b} = -A^{j,i}_{b,a}$ for all players $i, j$, actions $a$ of $i$ and actions $b$ of
$j$. In particular every self-loop game $A^{i,i}$ is antisymmetric.

Source: [V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and
cycles in evolutionary and algorithmic game theory* (§3.1)][boone2019darwin]. -/
def IsZeroSum (G : PolymatrixGame V m) : Prop :=
  ∀ i j a b, G.payoffs i j a b = -G.payoffs j i b a

/-- **Solution of polymatrix replicator dynamics.** Let $G$ be a polymatrix game with finitely
many players (possibly none), player $i$ with $m_i + 1$ actions, and payoff matrices $A^{i,j}$. A
profile $x$ gives player $i$ a vector $x_i$ of weights on its actions, and
$u_{i,a}(x) = \sum_j (A^{i,j} x_j)_a$ is the payoff of action $a$ of player $i$ at $x$. A curve
$x$ of profiles solves the replicator equation
$x_{i,a}' = x_{i,a} \bigl(u_{i,a}(x) - \sum_b x_{i,b} \, u_{i,b}(x)\bigr)$ of $G$ at all times
$t \ge 0$.

Source: [V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and
cycles in evolutionary and algorithmic game theory* (§3.2, (3))][boone2019darwin]. -/
structure IsPolymatrixSolution (G : PolymatrixGame V m) (x : ℝ → ∀ i, Fin (m i + 1) → ℝ) :
    Prop where
  /-- Each frequency grows at the rate of its excess payoff. -/
  hasDerivAt : ∀ i a t, 0 ≤ t → HasDerivAt (fun s => x s i a)
    (x t i a * (actionPayoff G (x t) i a - ∑ b, x t i b * actionPayoff G (x t) i b)) t

/-- **Nash equilibrium of a polymatrix game.** Let $G$ be a polymatrix game with finitely many
players (possibly none), player $i$ with $m_i + 1$ actions, and payoff matrices $A^{i,j}$, and
write $u_{i,a}(p) = \sum_j (A^{i,j} p_j)_a$ for the payoff of action $a$ of player $i$ at the
profile $p$. A profile $p$ of mixed strategies, one for each player, is a Nash equilibrium if no
player $i$ earns more by switching to another mixed strategy $q$ while the others keep playing
$p$: $\sum_a q_a \, u_{i,a}(p) \le \sum_a p_{i,a} \, u_{i,a}(p)$.

Source: [V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and
cycles in evolutionary and algorithmic game theory* (§3.1, (2))][boone2019darwin], which states
it against pure deviations, an equivalent condition. -/
def IsPolymatrixNash (G : PolymatrixGame V m) (p : ∀ i, Fin (m i + 1) → ℝ) : Prop :=
  (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧
    ∀ i (q : Fin (m i + 1) → ℝ), (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      ∑ a, q a * actionPayoff G p i a ≤ ∑ a, p i a * actionPayoff G p i a

/-- **Poincaré recurrence of polymatrix replicator dynamics.** Let $G$ be a polymatrix game with
finitely many players (possibly none), in which player $i$ has the $m_i + 1$ actions
$0, 1, \dots, m_i$. Its cumulative-payoff space is the space of
real vectors $y = (y_{i,k})$, one coordinate for each player $i$ and each $k < m_i$. Write
$f^{-1}(y)$ for the profile with $f^{-1}(y)_{i,0} = 1/S_i(y)$ and
$f^{-1}(y)_{i,k+1} = e^{y_{i,k}}/S_i(y)$, where $S_i(y) = 1 + \sum_k e^{y_{i,k}}$. The replicator
dynamics of $G$ are Poincaré recurrent if, for every open set $U$ of profiles and
Lebesgue-almost every $y$ with $f^{-1}(y) \in U$, every solution of the replicator equation of $G$
from $f^{-1}(y)$ returns to $U$ at arbitrarily large times.

Source: [V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and
cycles in evolutionary and algorithmic game theory* (§3.3)][boone2019darwin]. The source
measures volume in cumulative-payoff space (§3.2, and the proof of Theorem 5 in §5.1, p. 11). -/
def IsPoincareRecurrent (G : PolymatrixGame V m) : Prop :=
  ∀ U : Set (∀ i, Fin (m i + 1) → ℝ), IsOpen U →
    ∀ᵐ y ∂(volume (α := CumulativePayoff V m)), fromCumulative y ∈ U →
      ∀ x, IsPolymatrixSolution G x → x 0 = fromCumulative y → ∃ᶠ t : ℝ in atTop, x t ∈ U

/-! ### The softmax map from cumulative-payoff space -/

-- The log-coordinates of player `i`'s strategy relative to the reference action `0`.
private noncomputable def ell (y : CumulativePayoff V m) (i : V) (a : Fin (m i + 1)) : ℝ :=
  if h : a.val = 0 then 0 else y ⟨i, ⟨a.val - 1, by have := a.isLt; omega⟩⟩

omit [Fintype V] in
private theorem ell_zero (y : CumulativePayoff V m) (i : V) : ell y i 0 = 0 := by
  simp [ell]

omit [Fintype V] in
private theorem ell_succ (y : CumulativePayoff V m) (i : V) (k : Fin (m i)) :
    ell y i k.succ = y ⟨i, k⟩ := by
  simp [ell, Fin.succ]

omit [Fintype V] in
private theorem sum_exp_ell (y : CumulativePayoff V m) (i : V) :
    ∑ b, Real.exp (ell y i b) = normFactor y i := by
  rw [Fin.sum_univ_succ, ell_zero, Real.exp_zero, normFactor]
  simp only [ell_succ]

omit [Fintype V] in
private theorem fromCumulative_eq_exp (y : CumulativePayoff V m) (i : V) (a : Fin (m i + 1)) :
    fromCumulative y i a = Real.exp (ell y i a) / ∑ b, Real.exp (ell y i b) := by
  rw [sum_exp_ell]
  refine Fin.cases ?_ (fun k => ?_) a
  · rw [fromCumulative_zero, ell_zero, Real.exp_zero]
  · rw [fromCumulative_succ, ell_succ]

private theorem abs_ell_le (d : CumulativePayoff V m) (i : V) (a : Fin (m i + 1)) :
    |ell d i a| ≤ ‖d‖ := by
  unfold ell
  split_ifs
  · simp
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm d _

omit [Fintype V] in
private theorem hasDerivAt_ell {γ : ℝ → CumulativePayoff V m} {γ' : CumulativePayoff V m}
    {t : ℝ} (h : HasDerivAt γ γ' t) (i : V) (a : Fin (m i + 1)) :
    HasDerivAt (fun s => ell (γ s) i a) (ell γ' i a) t := by
  unfold ell
  split_ifs
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_pi.1 h _

-- The chain rule for `f⁻¹` along a curve.
omit [Fintype V] in
private theorem hasDerivAt_fromCumulative_comp {γ : ℝ → CumulativePayoff V m}
    {γ' : CumulativePayoff V m} {t : ℝ} (h : HasDerivAt γ γ' t) (i : V) (a : Fin (m i + 1)) :
    HasDerivAt (fun s => fromCumulative (γ s) i a)
      (fromCumulative (γ t) i a * (ell γ' i a - ∑ b, fromCumulative (γ t) i b * ell γ' i b))
      t := by
  have hN := (hasDerivAt_ell h i a).exp
  have hD := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hasDerivAt_ell h i b).exp
  have hpos : 0 < ∑ b, Real.exp (ell (γ t) i b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hq := hN.div hD hpos.ne'
  have hfun : (fun s => fromCumulative (γ s) i a) =
      fun s => Real.exp (ell (γ s) i a) / ∑ b, Real.exp (ell (γ s) i b) :=
    funext fun s => fromCumulative_eq_exp (γ s) i a
  rw [hfun]
  refine hq.congr_deriv ?_
  simp only [fromCumulative_eq_exp, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp

omit [Fintype V] in
private theorem continuous_fromCumulative [Finite V] :
    Continuous (fromCumulative : CumulativePayoff V m → ∀ i, Fin (m i + 1) → ℝ) :=
  continuous_pi fun i => continuous_pi fun a => (differentiable_fromCumulative i a).continuous

private theorem contDiff_fromCumulative (i : V) (a : Fin (m i + 1)) :
    ContDiff ℝ 1 fun y : CumulativePayoff V m => fromCumulative y i a := by
  have hell : ∀ b, ContDiff ℝ 1 fun y : CumulativePayoff V m => ell y i b := fun b => by
    unfold ell
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℝ (fun _ => ℝ) _
  have hfun : (fun y : CumulativePayoff V m => fromCumulative y i a) =
      fun y => Real.exp (ell y i a) / ∑ b, Real.exp (ell y i b) :=
    funext fun y => fromCumulative_eq_exp y i a
  rw [hfun]
  exact ((hell a).exp).div (ContDiff.sum fun b _ => (hell b).exp) fun y =>
    (Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty).ne'

private theorem contDiff_cumulativeVectorField (G : PolymatrixGame V m) :
    ContDiff ℝ 1 (cumulativeVectorField G) := by
  refine contDiff_pi.2 fun c => ?_
  obtain ⟨i, k⟩ := c
  simp only [cumulativeVectorField, actionPayoff]
  exact (ContDiff.sum fun j _ => ContDiff.sum fun b _ =>
      contDiff_const.mul (contDiff_fromCumulative j b)).sub
    (ContDiff.sum fun j _ => ContDiff.sum fun b _ =>
      contDiff_const.mul (contDiff_fromCumulative j b))

-- Each coordinate of `f⁻¹` is `2`-Lipschitz.
private theorem abs_fromCumulative_sub_le (y y' : CumulativePayoff V m) (i : V)
    (a : Fin (m i + 1)) : |fromCumulative y' i a - fromCumulative y i a| ≤ 2 * ‖y' - y‖ := by
  set γ : ℝ → CumulativePayoff V m := fun s => y + s • (y' - y)
  have hγ : ∀ s, HasDerivAt γ (y' - y) s := fun s =>
    (((hasDerivAt_id' s).smul_const (y' - y)).const_add y).congr_deriv (one_smul ℝ _)
  set g : ℝ → ℝ := fun s => fromCumulative (γ s) i a
  have hg : ∀ s, HasDerivAt g (fromCumulative (γ s) i a * (ell (y' - y) i a -
      ∑ b, fromCumulative (γ s) i b * ell (y' - y) i b)) s := fun s =>
    hasDerivAt_fromCumulative_comp (hγ s) i a
  have hbound : ∀ s, ‖fromCumulative (γ s) i a * (ell (y' - y) i a -
      ∑ b, fromCumulative (γ s) i b * ell (y' - y) i b)‖ ≤ 2 * ‖y' - y‖ := fun s => by
    have hx0 := fromCumulative_pos (γ s) i a
    have hx1 : fromCumulative (γ s) i a ≤ 1 := by
      rw [← sum_fromCumulative (γ s) i]
      exact Finset.single_le_sum (fun b _ => (fromCumulative_pos (γ s) i b).le)
        (Finset.mem_univ a)
    have hsum : |∑ b, fromCumulative (γ s) i b * ell (y' - y) i b| ≤ ‖y' - y‖ := by
      calc |∑ b, fromCumulative (γ s) i b * ell (y' - y) i b|
          ≤ ∑ b, fromCumulative (γ s) i b * ‖y' - y‖ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul, abs_of_pos (fromCumulative_pos (γ s) i b)]
            exact mul_le_mul_of_nonneg_left (abs_ell_le _ i b) (fromCumulative_pos _ i b).le
        _ = ‖y' - y‖ := by rw [← Finset.sum_mul, sum_fromCumulative, one_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx0]
    have h1 : |ell (y' - y) i a - ∑ b, fromCumulative (γ s) i b * ell (y' - y) i b| ≤
        2 * ‖y' - y‖ := by
      calc _ ≤ |ell (y' - y) i a| + |∑ b, fromCumulative (γ s) i b * ell (y' - y) i b| :=
            abs_sub _ _
        _ ≤ ‖y' - y‖ + ‖y' - y‖ := add_le_add (abs_ell_le _ i a) hsum
        _ = 2 * ‖y' - y‖ := by ring
    calc _ ≤ 1 * (2 * ‖y' - y‖) := mul_le_mul hx1 h1 (abs_nonneg _) zero_le_one
      _ = 2 * ‖y' - y‖ := one_mul _
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hg s).hasDerivWithinAt) (fun s _ => hbound s)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [g, γ, Real.norm_eq_abs] using h

-- The cumulative vector field is globally Lipschitz.
private theorem exists_lipschitzWith_cumulativeVectorField (G : PolymatrixGame V m) :
    ∃ L, LipschitzWith L (cumulativeVectorField G) := by
  set C : ℝ := ∑ i, ∑ j, ∑ a, ∑ b, |G.payoffs i j a b|
  have hC0 : 0 ≤ C := by positivity
  have h4C : 0 ≤ 4 * C := mul_nonneg (by norm_num) hC0
  refine ⟨Real.toNNReal (4 * C), LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  rw [Real.coe_toNNReal _ h4C, dist_pi_le_iff (mul_nonneg h4C dist_nonneg)]
  rintro ⟨i, k⟩
  have hrow1 : ∀ a, ∑ j, ∑ b, |G.payoffs i j a b| ≤ C := fun a => by
    calc ∑ j, ∑ b, |G.payoffs i j a b| ≤ ∑ j, ∑ a', ∑ b, |G.payoffs i j a' b| :=
          Finset.sum_le_sum fun j _ => Finset.single_le_sum
            (f := fun a' => ∑ b, |G.payoffs i j a' b|) (fun _ _ => by positivity)
            (Finset.mem_univ a)
      _ ≤ C := Finset.single_le_sum (f := fun i' => ∑ j, ∑ a', ∑ b, |G.payoffs i' j a' b|)
            (fun _ _ => by positivity) (Finset.mem_univ i)
  have hrow : ∑ j, ∑ b, (|G.payoffs i j k.succ b| + |G.payoffs i j 0 b|) ≤ 2 * C := by
    simp only [Finset.sum_add_distrib]
    linarith [hrow1 k.succ, hrow1 0]
  rw [Real.dist_eq, dist_eq_norm]
  simp only [cumulativeVectorField, actionPayoff]
  rw [show (∑ j, ∑ b, G.payoffs i j k.succ b * fromCumulative y j b -
      ∑ j, ∑ b, G.payoffs i j 0 b * fromCumulative y j b) -
      (∑ j, ∑ b, G.payoffs i j k.succ b * fromCumulative y' j b -
      ∑ j, ∑ b, G.payoffs i j 0 b * fromCumulative y' j b) =
      ∑ j, ∑ b, (G.payoffs i j k.succ b - G.payoffs i j 0 b) *
        (fromCumulative y j b - fromCumulative y' j b) by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    ring]
  calc |∑ j, ∑ b, (G.payoffs i j k.succ b - G.payoffs i j 0 b) *
        (fromCumulative y j b - fromCumulative y' j b)|
      ≤ ∑ j, ∑ b, (|G.payoffs i j k.succ b| + |G.payoffs i j 0 b|) * (2 * ‖y - y'‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_sub _ _) (abs_fromCumulative_sub_le y' y j b) (abs_nonneg _)
          (by positivity)
    _ = (∑ j, ∑ b, (|G.payoffs i j k.succ b| + |G.payoffs i j 0 b|)) * (2 * ‖y - y'‖) := by
        simp only [Finset.sum_mul]
    _ ≤ (2 * C) * (2 * ‖y - y'‖) := mul_le_mul_of_nonneg_right hrow (by positivity)
    _ = 4 * C * ‖y - y'‖ := by ring


/-! ### Solutions, uniqueness and the flow in cumulative-payoff space -/

-- The replicator vector field of a polymatrix game.
private noncomputable def replicatorField (G : PolymatrixGame V m)
    (z : ∀ i, Fin (m i + 1) → ℝ) : ∀ i, Fin (m i + 1) → ℝ :=
  fun i a => z i a * (actionPayoff G z i a - ∑ b, z i b * actionPayoff G z i b)

private theorem contDiff_actionPayoff (G : PolymatrixGame V m) (i : V) (a : Fin (m i + 1)) :
    ContDiff ℝ 1 fun z : ∀ i, Fin (m i + 1) → ℝ => actionPayoff G z i a := by
  simp only [actionPayoff]
  exact ContDiff.sum fun j _ => ContDiff.sum fun b _ => contDiff_const.mul
    ((contDiff_apply ℝ (fun _ => ℝ) b).comp (contDiff_apply ℝ (fun j => Fin (m j + 1) → ℝ) j))

private theorem contDiff_replicatorField (G : PolymatrixGame V m) :
    ContDiff ℝ 1 (replicatorField G) := by
  have hz : ∀ i (a : Fin (m i + 1)), ContDiff ℝ 1 fun z : ∀ i, Fin (m i + 1) → ℝ => z i a :=
    fun i a => (contDiff_apply ℝ (fun _ => ℝ) a).comp
      (contDiff_apply ℝ (fun j => Fin (m j + 1) → ℝ) i)
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun a => ?_
  simp only [replicatorField]
  exact (hz i a).mul ((contDiff_actionPayoff G i a).sub
    (ContDiff.sum fun b _ => (hz i b).mul (contDiff_actionPayoff G i b)))

-- Forward uniqueness of polymatrix replicator solutions.
private theorem eq_of_isPolymatrixSolution {G : PolymatrixGame V m}
    {x y : ℝ → ∀ i, Fin (m i + 1) → ℝ} (hx : IsPolymatrixSolution G x)
    (hy : IsPolymatrixSolution G y) (h0 : x 0 = y 0) {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  have hcurve : ∀ {u : ℝ → ∀ i, Fin (m i + 1) → ℝ}, IsPolymatrixSolution G u →
      IsIntegralCurveOn u (fun _ => replicatorField G) (Ici 0) := fun hu s hs =>
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun a => hu.hasDerivAt i a s hs).hasDerivWithinAt
  exact MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn
    (contDiff_replicatorField G).locallyLipschitz (hcurve hx) (hcurve hy) h0 ht

-- The flow of the cumulative vector field.
private noncomputable def cumFlow (G : PolymatrixGame V m) :
    ℝ → CumulativePayoff V m → CumulativePayoff V m :=
  flow (exists_lipschitzWith_cumulativeVectorField G).choose_spec

private theorem ell_cumulativeVectorField (G : PolymatrixGame V m) (y : CumulativePayoff V m)
    (i : V) (a : Fin (m i + 1)) : ell (cumulativeVectorField G y) i a =
      actionPayoff G (fromCumulative y) i a - actionPayoff G (fromCumulative y) i 0 := by
  refine Fin.cases ?_ (fun k => ?_) a
  · rw [ell_zero, sub_self]
  · rw [ell_succ]
    rfl

private theorem excess_eq (G : PolymatrixGame V m) (y : CumulativePayoff V m) (i : V)
    (a : Fin (m i + 1)) : ell (cumulativeVectorField G y) i a -
      ∑ b, fromCumulative y i b * ell (cumulativeVectorField G y) i b =
      actionPayoff G (fromCumulative y) i a -
        ∑ b, fromCumulative y i b * actionPayoff G (fromCumulative y) i b := by
  simp only [ell_cumulativeVectorField, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_fromCumulative, one_mul]
  ring

private theorem hasDerivAt_cumFlow (G : PolymatrixGame V m) (y : CumulativePayoff V m) (t : ℝ) :
    HasDerivAt (fun s => cumFlow G s y) (cumulativeVectorField G (cumFlow G t y)) t :=
  hasDerivAt_flow _ y t

-- The image of the flow under `f⁻¹` solves the replicator equation.
private theorem isPolymatrixSolution_cumFlow (G : PolymatrixGame V m) (y : CumulativePayoff V m) :
    IsPolymatrixSolution G fun t => fromCumulative (cumFlow G t y) := by
  refine ⟨fun i a t _ => ?_⟩
  have h := hasDerivAt_fromCumulative_comp (hasDerivAt_cumFlow G y t) i a
  rwa [excess_eq] at h

-- Every solution from `f⁻¹(y)` is the image of the orbit of `y`.
private theorem eq_fromCumulative_cumFlow {G : PolymatrixGame V m} {y : CumulativePayoff V m}
    {x : ℝ → ∀ i, Fin (m i + 1) → ℝ} (hx : IsPolymatrixSolution G x)
    (h0 : x 0 = fromCumulative y) {t : ℝ} (ht : 0 ≤ t) : x t = fromCumulative (cumFlow G t y) :=
  eq_of_isPolymatrixSolution hx (isPolymatrixSolution_cumFlow G y)
    (by rw [h0, cumFlow, flow_zero]) ht

/-! ### The relative entropy of an interior equilibrium is a constant of motion -/

-- The sum over players of the relative entropies `KL(p_i ‖ f⁻¹(y)_i)`.
private noncomputable def klSum (p : ∀ i, Fin (m i + 1) → ℝ) (y : CumulativePayoff V m) : ℝ :=
  ∑ i, ∑ a, p i a * (Real.log (p i a) - Real.log (fromCumulative y i a))

-- Payoff sums as double sums over action pairs `(i, a)`, `(j, b)`.
private theorem sum_mul_actionPayoff_eq (G : PolymatrixGame V m) (p x : ∀ i, Fin (m i + 1) → ℝ) :
    ∑ i, ∑ a, p i a * actionPayoff G x i a = ∑ s : (Σ i, Fin (m i + 1)),
      ∑ t : (Σ i, Fin (m i + 1)), p s.1 s.2 * (G.payoffs s.1 t.1 s.2 t.2 * x t.1 t.2) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma, actionPayoff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

-- In a zero-sum game, `∑ᵢ pᵢ · uᵢ(x) = -∑ⱼ xⱼ · uⱼ(p)`.
private theorem sum_mul_actionPayoff_swap {G : PolymatrixGame V m} (hG : IsZeroSum G)
    (p x : ∀ i, Fin (m i + 1) → ℝ) :
    ∑ i, ∑ a, p i a * actionPayoff G x i a = -∑ j, ∑ b, x j b * actionPayoff G p j b := by
  rw [sum_mul_actionPayoff_eq, sum_mul_actionPayoff_eq, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hG s.1 t.1 s.2 t.2]
  ring

-- In a zero-sum game, `∑ᵢ xᵢ · uᵢ(x) = 0` for every profile `x`.
private theorem sum_mul_actionPayoff_self {G : PolymatrixGame V m} (hG : IsZeroSum G)
    (x : ∀ i, Fin (m i + 1) → ℝ) : ∑ i, ∑ a, x i a * actionPayoff G x i a = 0 := by
  have h := sum_mul_actionPayoff_swap hG x x
  linarith

-- At a Nash equilibrium with positive coordinates every action earns the mean payoff.
private theorem actionPayoff_eq_of_isPolymatrixNash {G : PolymatrixGame V m}
    {p : ∀ i, Fin (m i + 1) → ℝ} (hp : IsPolymatrixNash G p) (hpos : ∀ i a, 0 < p i a) (j : V)
    (b : Fin (m j + 1)) : actionPayoff G p j b = ∑ c, p j c * actionPayoff G p j c := by
  classical
  have hle : ∀ c, actionPayoff G p j c ≤ ∑ c, p j c * actionPayoff G p j c := fun c => by
    have h := hp.2.2 j (Pi.single c 1) (fun d => by
      by_cases hd : d = c <;> simp [hd]) (by simp)
    simpa [Pi.single_apply] using h
  by_contra hne
  have hlt := lt_of_le_of_ne (hle b) hne
  set w := ∑ c, p j c * actionPayoff G p j c
  have hsum : w < ∑ c, p j c * w :=
    Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle c) (hpos j c).le)
      ⟨b, Finset.mem_univ b, mul_lt_mul_of_pos_left hlt (hpos j b)⟩
  rw [← Finset.sum_mul, hp.2.1 j, one_mul] at hsum
  exact lt_irrefl _ hsum

-- The key identity behind Lemma 1.
private theorem sum_excess_eq_zero {G : PolymatrixGame V m} (hG : IsZeroSum G)
    {p : ∀ i, Fin (m i + 1) → ℝ} (hp : IsPolymatrixNash G p) (hpos : ∀ i a, 0 < p i a)
    {x : ∀ i, Fin (m i + 1) → ℝ} (hx : ∀ i, ∑ a, x i a = 1) :
    ∑ i, ∑ a, p i a * (actionPayoff G x i a - ∑ b, x i b * actionPayoff G x i b) = 0 := by
  have e1 : ∀ i, ∑ a, p i a * (actionPayoff G x i a - ∑ b, x i b * actionPayoff G x i b) =
      ∑ a, p i a * actionPayoff G x i a - ∑ b, x i b * actionPayoff G x i b := fun i => by
    rw [Finset.sum_congr rfl (fun a _ => mul_sub _ _ _), Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp.2.1 i, one_mul]
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_sub_distrib,
    sum_mul_actionPayoff_self hG x, sum_mul_actionPayoff_swap hG p x]
  have h : ∀ j, ∑ b, x j b * actionPayoff G p j b = ∑ c, p j c * actionPayoff G p j c :=
    fun j => by
      have hb : ∀ b, x j b * actionPayoff G p j b =
          x j b * ∑ c, p j c * actionPayoff G p j c := fun b => by
        rw [actionPayoff_eq_of_isPolymatrixNash hp hpos j b]
      rw [Finset.sum_congr rfl fun b _ => hb b, ← Finset.sum_mul, hx j, one_mul]
  rw [Finset.sum_congr rfl fun j _ => h j, sum_mul_actionPayoff_self hG p]
  ring

private theorem hasDerivAt_klSum (G : PolymatrixGame V m) (p : ∀ i, Fin (m i + 1) → ℝ)
    (y : CumulativePayoff V m) (t : ℝ) :
    HasDerivAt (fun s => klSum p (cumFlow G s y))
      (-∑ i, ∑ a, p i a * (actionPayoff G (fromCumulative (cumFlow G t y)) i a -
        ∑ b, fromCumulative (cumFlow G t y) i b *
          actionPayoff G (fromCumulative (cumFlow G t y)) i b)) t := by
  have h : ∀ i a, HasDerivAt (fun s => p i a * (Real.log (p i a) -
      Real.log (fromCumulative (cumFlow G s y) i a)))
      (-(p i a * (actionPayoff G (fromCumulative (cumFlow G t y)) i a -
        ∑ b, fromCumulative (cumFlow G t y) i b *
          actionPayoff G (fromCumulative (cumFlow G t y)) i b))) t := fun i a => by
    have hx := hasDerivAt_fromCumulative_comp (hasDerivAt_cumFlow G y t) i a
    rw [excess_eq] at hx
    have hl := (hx.log (fromCumulative_pos _ i a).ne').const_sub (Real.log (p i a))
    refine (hl.const_mul (p i a)).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ (fromCumulative_pos _ i a).ne']
    ring
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun a _ => h i a
  simp only [Finset.sum_neg_distrib] at hs
  exact hs

-- Lemma 1 in cumulative-payoff space: `klSum p` is constant along the flow.
private theorem klSum_cumFlow {G : PolymatrixGame V m} (hG : IsZeroSum G)
    {p : ∀ i, Fin (m i + 1) → ℝ} (hp : IsPolymatrixNash G p) (hpos : ∀ i a, 0 < p i a)
    (y : CumulativePayoff V m) (t : ℝ) : klSum p (cumFlow G t y) = klSum p y := by
  have hd : ∀ s, HasDerivAt (fun r => klSum p (cumFlow G r y)) 0 s := fun s => by
    refine (hasDerivAt_klSum G p y s).congr_deriv ?_
    rw [sum_excess_eq_zero hG hp hpos fun i => sum_fromCumulative _ i, neg_zero]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [cumFlow, flow_zero] using h


/-! ### Lemmas 1 and 2 and Theorem 5 -/

-- The log-ratio coordinates of an interior profile.
omit [Fintype V] in
private theorem fromCumulative_logRatio {x : ∀ i, Fin (m i + 1) → ℝ} (hx0 : ∀ i a, 0 < x i a)
    (hx1 : ∀ i, ∑ a, x i a = 1) :
    fromCumulative (fun c : (Σ i, Fin (m i)) => Real.log (x c.1 c.2.succ / x c.1 0)) = x :=
  funext fun i => fromCumulative_eq_of_log (hx0 i) (hx1 i) fun _ => rfl

-- Lemma 1: along a solution from an interior profile, the sum of the relative entropies of an
-- interior Nash equilibrium is constant.
theorem klSum_eq_of_isPolymatrixSolution {G : PolymatrixGame V m} (hG : IsZeroSum G)
    {p : ∀ i, Fin (m i + 1) → ℝ} (hp : IsPolymatrixNash G p) (hpos : ∀ i a, 0 < p i a)
    {x : ℝ → ∀ i, Fin (m i + 1) → ℝ} (hx : IsPolymatrixSolution G x)
    (hx0 : ∀ i a, 0 < x 0 i a) (hx1 : ∀ i, ∑ a, x 0 i a = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, ∑ a, p i a * (Real.log (p i a) - Real.log (x t i a)) =
      ∑ i, ∑ a, p i a * (Real.log (p i a) - Real.log (x 0 i a)) := by
  set y0 : CumulativePayoff V m := fun c => Real.log (x 0 c.1 c.2.succ / x 0 c.1 0)
  have hy0 : fromCumulative y0 = x 0 := fromCumulative_logRatio hx0 hx1
  have hxt := eq_fromCumulative_cumFlow hx hy0.symm ht
  have h := klSum_cumFlow hG hp hpos y0 t
  simp only [klSum, hy0] at h
  rw [hxt]
  exact h

omit [Fintype V] in
private theorem exists_pos_le_coord [Finite V] {p : ∀ i, Fin (m i + 1) → ℝ}
    (hpos : ∀ i a, 0 < p i a) :
    ∃ c, 0 < c ∧ ∀ i a, c ≤ p i a := by
  by_cases hne : Nonempty (Σ i, Fin (m i + 1))
  · obtain ⟨s₀, hs₀⟩ := Finite.exists_min fun s : (Σ i, Fin (m i + 1)) => p s.1 s.2
    exact ⟨p s₀.1 s₀.2, hpos _ _, fun i a => hs₀ ⟨i, a⟩⟩
  · exact ⟨1, one_pos, fun i a => absurd ⟨⟨i, a⟩⟩ hne⟩

-- A bound on the relative-entropy sum bounds every coordinate away from `0`.
private theorem le_of_klSum_le {p z : ∀ i, Fin (m i + 1) → ℝ} {c pmin : ℝ}
    (hpmin : 0 < pmin) (hp : ∀ i a, pmin ≤ p i a) (hz0 : ∀ i a, 0 < z i a)
    (hz1 : ∀ i a, z i a ≤ 1)
    (hc : ∑ i, ∑ a, p i a * (Real.log (p i a) - Real.log (z i a)) ≤ c) (i : V)
    (a : Fin (m i + 1)) :
    Real.exp (-((c - ∑ j, ∑ b, p j b * Real.log (p j b)) / pmin)) ≤ z i a := by
  set S := ∑ j, ∑ b, p j b * Real.log (p j b)
  have hterm : ∀ j b, 0 ≤ p j b * -Real.log (z j b) := fun j b =>
    mul_nonneg (hpmin.le.trans (hp j b)) (neg_nonneg.2 (Real.log_nonpos (hz0 j b).le (hz1 j b)))
  have hsplit : ∑ j, ∑ b, p j b * (Real.log (p j b) - Real.log (z j b)) =
      S + ∑ j, ∑ b, p j b * -Real.log (z j b) := by
    simp only [S, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hone : p i a * -Real.log (z i a) ≤ ∑ j, ∑ b, p j b * -Real.log (z j b) :=
    (Finset.single_le_sum (f := fun b => p i b * -Real.log (z i b)) (fun b _ => hterm i b)
      (Finset.mem_univ a)).trans (Finset.single_le_sum
        (f := fun j => ∑ b, p j b * -Real.log (z j b))
        (fun j _ => Finset.sum_nonneg fun b _ => hterm j b) (Finset.mem_univ i))
  have hnn : 0 ≤ ∑ j, ∑ b, p j b * -Real.log (z j b) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ => hterm j b
  have hK : 0 ≤ c - S := by linarith
  have hpi := hpmin.trans_le (hp i a)
  have hlog : -((c - S) / pmin) ≤ Real.log (z i a) := by
    have h1 : -Real.log (z i a) ≤ (c - S) / p i a := by
      rw [le_div_iff₀ hpi]
      linarith
    have h2 : (c - S) / p i a ≤ (c - S) / pmin := div_le_div_of_nonneg_left hK hpmin (hp i a)
    linarith
  exact (Real.le_log_iff_exp_le (hz0 i a)).1 hlog

omit [Fintype V] in
private theorem fromCumulative_le_one (y : CumulativePayoff V m) (i : V) (a : Fin (m i + 1)) :
    fromCumulative y i a ≤ 1 := by
  rw [← sum_fromCumulative y i]
  exact Finset.single_le_sum (fun b _ => (fromCumulative_pos y i b).le) (Finset.mem_univ a)

-- Lemma 2: along a solution from an interior profile of a zero-sum game with an interior Nash
-- equilibrium, every coordinate stays above some `δ > 0`.
theorem exists_pos_le_of_isPolymatrixSolution {G : PolymatrixGame V m} (hG : IsZeroSum G)
    {p : ∀ i, Fin (m i + 1) → ℝ} (hp : IsPolymatrixNash G p) (hpos : ∀ i a, 0 < p i a)
    {x : ℝ → ∀ i, Fin (m i + 1) → ℝ} (hx : IsPolymatrixSolution G x)
    (hx0 : ∀ i a, 0 < x 0 i a) (hx1 : ∀ i, ∑ a, x 0 i a = 1) :
    ∃ δ, 0 < δ ∧ ∀ t, 0 ≤ t → ∀ i a, δ ≤ x t i a := by
  obtain ⟨pmin, hpmin, hple⟩ := exists_pos_le_coord hpos
  set c := ∑ i, ∑ a, p i a * (Real.log (p i a) - Real.log (x 0 i a))
  refine ⟨Real.exp (-((c - ∑ j, ∑ b, p j b * Real.log (p j b)) / pmin)), Real.exp_pos _,
    fun t ht i a => ?_⟩
  set y0 : CumulativePayoff V m := fun c => Real.log (x 0 c.1 c.2.succ / x 0 c.1 0)
  have hy0 : fromCumulative y0 = x 0 := fromCumulative_logRatio hx0 hx1
  have hxt := eq_fromCumulative_cumFlow hx hy0.symm ht
  rw [hxt]
  refine le_of_klSum_le (c := c) hpmin hple (fromCumulative_pos _) (fromCumulative_le_one _)
    ?_ i a
  rw [← hxt, klSum_eq_of_isPolymatrixSolution hG hp hpos hx hx0 hx1 ht]

-- The flow of a zero-sum game preserves volume.
private theorem measurePreserving_cumFlow {G : PolymatrixGame V m}
    (hdiv : ∀ y, VolumeConservativeAt G y) (t : ℝ) :
    MeasurePreserving (cumFlow G t) volume volume :=
  measurePreserving_flow volume _ (contDiff_cumulativeVectorField G) hdiv t

private theorem volumeConservativeAt_of_isZeroSum {G : PolymatrixGame V m} (hG : IsZeroSum G)
    (y : CumulativePayoff V m) : VolumeConservativeAt G y := by
  change vectorDivergence (cumulativeVectorField G) y = 0
  rw [vectorDivergence_cumulativeVectorField]
  exact Finset.sum_eq_zero fun i _ => selfLoopDivergence_eq_zero_of_equivalentToZeroSum
    ⟨G.payoffs i i, 0, fun a b => hG i i a b, fun a b => by simp⟩ (sum_fromCumulative y i)

-- Theorem 5: a zero-sum polymatrix game with an interior Nash equilibrium has Poincaré
-- recurrent replicator dynamics.
theorem isPoincareRecurrent_of_isZeroSum {G : PolymatrixGame V m} (hG : IsZeroSum G)
    {p : ∀ i, Fin (m i + 1) → ℝ} (hp : IsPolymatrixNash G p) (hpos : ∀ i a, 0 < p i a) :
    IsPoincareRecurrent G := by
  intro U hU
  obtain ⟨pmin, hpmin, hple⟩ := exists_pos_le_coord hpos
  have hT := measurePreserving_cumFlow (volumeConservativeAt_of_isZeroSum hG) 1
  set K : ℕ → Set (CumulativePayoff V m) := fun n => {y | klSum p y ≤ n}
  have hcomp : ∀ i a, Continuous fun y : CumulativePayoff V m =>
      p i a * (Real.log (p i a) - Real.log (fromCumulative y i a)) := fun i a =>
    continuous_const.mul (continuous_const.sub ((differentiable_fromCumulative i a).continuous.log
      fun y => (fromCumulative_pos y i a).ne'))
  have hcont : Continuous (klSum p : CumulativePayoff V m → ℝ) := by
    unfold klSum
    fun_prop
  have hKm : ∀ n, MeasurableSet (K n) := fun n =>
    (isClosed_le hcont continuous_const).measurableSet
  have hKinv : ∀ n, cumFlow G 1 ⁻¹' K n = K n := fun n => by
    ext y
    simp only [K, mem_preimage, Set.mem_ofPred_eq, klSum_cumFlow hG hp hpos]
  have hp1 : ∀ j b, p j b ≤ 1 := fun j b => by
    rw [← hp.2.1 j]
    exact Finset.single_le_sum (fun c _ => (hpos j c).le) (Finset.mem_univ b)
  have hS : ∑ j, ∑ b, p j b * Real.log (p j b) ≤ 0 :=
    Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun b _ =>
      Real.mul_log_nonpos (hpos j b).le (hp1 j b)
  have hKfin : ∀ n, volume (K n) < ⊤ := fun n => by
    set S := ∑ j, ∑ b, p j b * Real.log (p j b)
    set R := ((n : ℝ) - S) / pmin
    have hR : 0 ≤ R := div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpmin.le
    refine Bornology.IsBounded.measure_lt_top ((Metric.isBounded_iff_subset_closedBall 0).2
      ⟨R, fun y hy => ?_⟩)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
    rintro ⟨i, k⟩
    have hlow : ∀ a, -R ≤ Real.log (fromCumulative y i a) := fun a => by
      have h := le_of_klSum_le (c := n) hpmin hple (fromCumulative_pos y) (fromCumulative_le_one y)
        hy i a
      have := Real.log_le_log (Real.exp_pos _) h
      rwa [Real.log_exp] at this
    have hup : ∀ a, Real.log (fromCumulative y i a) ≤ 0 := fun a =>
      Real.log_nonpos (fromCumulative_pos y i a).le (fromCumulative_le_one y i a)
    have hyc : y ⟨i, k⟩ =
        Real.log (fromCumulative y i k.succ) - Real.log (fromCumulative y i 0) := by
      rw [fromCumulative_succ, fromCumulative_zero, Real.log_div (Real.exp_pos _).ne'
        (normFactor_pos y i).ne', Real.log_div one_ne_zero (normFactor_pos y i).ne', Real.log_exp,
        Real.log_one]
      ring
    rw [Real.norm_eq_abs, abs_le, hyc]
    constructor <;> linarith [hlow k.succ, hlow 0, hup k.succ, hup 0]
  have hcover : ⋃ n, K n = univ := eq_univ_of_forall fun y =>
    mem_iUnion.2 ⟨⌈klSum p y⌉₊, show klSum p y ≤ (⌈klSum p y⌉₊ : ℝ) from Nat.le_ceil _⟩
  have hrec := ae_frequently_mem_of_mem_of_invariant hT hKm hKinv hKfin hcover
    (hU.preimage continuous_fromCumulative).measurableSet
  filter_upwards [hrec] with y hy hyU x hx hx0
  refine tendsto_natCast_atTop_atTop.frequently ((hy hyU).mono fun n hn => ?_)
  have hit : (cumFlow G 1)^[n] y = cumFlow G n y := iterate_flow_one _ n y
  rw [hit] at hn
  rw [eq_fromCumulative_cumFlow hx hx0 (Nat.cast_nonneg n)]
  exact hn

-- Solutions from every point of cumulative-payoff space exist.
theorem exists_isPolymatrixSolution (G : PolymatrixGame V m) (y : CumulativePayoff V m) :
    ∃ x, IsPolymatrixSolution G x ∧ x 0 = fromCumulative y :=
  ⟨_, isPolymatrixSolution_cumFlow G y, by simp only [cumFlow, flow_zero]⟩

-- Solutions from `f⁻¹(y)` stay in the interior of the product of simplices.
theorem mem_simplex_of_isPolymatrixSolution {G : PolymatrixGame V m} {y : CumulativePayoff V m}
    {x : ℝ → ∀ i, Fin (m i + 1) → ℝ} (hx : IsPolymatrixSolution G x)
    (h0 : x 0 = fromCumulative y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    (∀ a, 0 < x t i a) ∧ ∑ a, x t i a = 1 := by
  rw [eq_fromCumulative_cumFlow hx h0 ht]
  exact ⟨fromCumulative_pos _ i, sum_fromCumulative _ i⟩

-- Volume conservation of the cumulative vector field gives a flow that preserves volume.
theorem exists_measurePreserving_flow_of_isVolumeConservative {G : PolymatrixGame V m}
    (hG : IsVolumeConservative G) :
    ∃ φ : ℝ → CumulativePayoff V m → CumulativePayoff V m, (∀ y, φ 0 y = y) ∧
      (∀ y t, HasDerivAt (fun s => φ s y) (cumulativeVectorField G (φ t y)) t) ∧
        ∀ t, MeasurePreserving (φ t) volume volume :=
  ⟨cumFlow G, fun y => flow_zero _ y, fun y t => hasDerivAt_cumFlow G y t,
    measurePreserving_cumFlow hG⟩

end Polymatrix

end Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence
