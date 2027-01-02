/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PoissonLinearChainTrick
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Intermediate sub-states that reset or preserve a Poisson event dwell time

Particles enter a base sub-state of a state X. Two independent clocks run from entry: the
$k_0$-th event time of a Poisson process with rate $r_0$, after which a particle leaves X, and the
$k_1$-th event time of a Poisson process with rate $r_1$, after which it moves to an intermediate
sub-state $X_I$ of X.

* `Domains.Biology.Epidemiology.PoissonLinearChainIntermediate.EventTime` and
  `Domains.Biology.Epidemiology.PoissonLinearChainIntermediate.Params`: the event times and the
  parameters (inflow, initial amount and the two clocks).
* `Domains.Biology.Epidemiology.PoissonLinearChainIntermediate.BaseGrid`: the $k_0 \times k_1$
  grid of base sub-states.
* `Domains.Biology.Epidemiology.PoissonLinearChainIntermediate.PreservingChain`: the chain of
  $k_0$ intermediate sub-states entered at the position given by the number of events of the first
  clock already seen.
* `Domains.Biology.Epidemiology.PoissonLinearChainIntermediate.intermediate_subStates`: with
  mean-field amounts given by the survival functions and densities of Poisson event times, an
  intermediate state whose occupants stay for an independent $\kappa$-th event time with rate
  $\varrho$ is a $\kappa$-stage chain fed by the base grid; the dwell-time-preserving
  intermediate state is the preserving chain, and with it the amount in X and the flux out of X
  are those of a state whose dwell time is the $k_0$-th event time with rate $r_0$.
-/

public section

namespace Domains.Biology.Epidemiology.PoissonLinearChainIntermediate

open MeasureTheory Set
open scoped BigOperators
open Domains.Biology.Epidemiology.PoissonLinearChain

/-- **Poisson event time of a linear chain model.** The data (rate $r$ and number $k \ge 1$) of the
$k$-th event time of a Poisson process with rate $r$ started at the entry time, where $r$ is
nonnegative on $[0, \infty)$ and integrable on every interval $[0, T]$. The requirements on $r$
are the reading introduced here.

Source: as defined on the repository page
[Dwell-time-preserving versus dwell-time-resetting intermediate sub-states in linear chain models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/peak-prevalence-in-multistage-sir-models/extended-linear-chain-trick/dwell-time-preserving-versus-resetting-intermediate-sub-states.md),
which credits [Paul J. Hurtado and Adam S. Kirosingh, *Generalizations of the 'Linear Chain
Trick': Incorporating more flexible dwell time distributions into mean field ODE models* (Section
3)][hurtado2018generalizations] (not read; unverified). -/
structure EventTime where
  /-- The rate $r$ of the Poisson process. -/
  r : ℝ → ℝ
  /-- The number $k$ of the event. -/
  k : ℕ
  one_le_k : 1 ≤ k
  r_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t
  intervalIntegrable_r : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T

/-- **Parameters of a state with two competing Poisson clocks.** Particles enter the base
sub-state of a state X at rate $\mathcal I_X$, nonnegative on $[0, \infty)$ and integrable on every
interval $[0, T]$, and an amount $x_0 \ge 0$ is in it at time $0$. Two independent clocks run from
entry: the event time $T_0$, the $k_0$-th event time with rate $r_0$, after which a particle leaves
X, and the event time $T_1$, the $k_1$-th event time with rate $r_1$, after which it moves to an
intermediate sub-state $X_I$ of X. The requirements on $\mathcal I_X$ and the initial amount $x_0$
are the reading introduced here.

Source: as defined on the repository page
[Dwell-time-preserving versus dwell-time-resetting intermediate sub-states in linear chain models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/peak-prevalence-in-multistage-sir-models/extended-linear-chain-trick/dwell-time-preserving-versus-resetting-intermediate-sub-states.md),
which credits [Paul J. Hurtado and Adam S. Kirosingh, *Generalizations of the 'Linear Chain
Trick': Incorporating more flexible dwell time distributions into mean field ODE models* (Section
3)][hurtado2018generalizations] (not read; unverified). -/
structure Params where
  /-- The inflow $\mathcal I_X$ into the base sub-state. -/
  IX : ℝ → ℝ
  /-- The initial amount $x_0$. -/
  x₀ : ℝ
  /-- The event time $T_0$ after which a particle leaves X. -/
  T₀ : EventTime
  /-- The event time $T_1$ after which a particle moves to the intermediate sub-state. -/
  T₁ : EventTime
  IX_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ IX t
  intervalIntegrable_IX : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T
  x₀_nonneg : 0 ≤ x₀

/-- **Base sub-states with two competing Poisson clocks.** For the parameters (inflow
$\mathcal I_X$, initial amount $x_0$, and the $k_0$-th and $k_1$-th event times with rates $r_0$ and
$r_1$), the amounts $x_{0(a,b)}$ for $1 \le a \le k_0$ and $1 \le b \le k_1$ solve

$$\dot x_{0(a,b)} = \mathcal I_X(t)\,\mathbf 1_{a=b=1} + r_0(t)\,x_{0(a-1,b)}\mathbf 1_{a>1} +
r_1(t)\,x_{0(a,b-1)}\mathbf 1_{b>1} - \big(r_0(t)+r_1(t)\big)\,x_{0(a,b)}$$

on $[0, \infty)$, as locally absolutely continuous functions with this derivative almost
everywhere, with $x_{0(1,1)}(0) = x_0$ and $x_{0(a,b)}(0) = 0$ otherwise. The initial condition is
the reading introduced here.

Source: as defined on the repository page
[Dwell-time-preserving versus dwell-time-resetting intermediate sub-states in linear chain models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/peak-prevalence-in-multistage-sir-models/extended-linear-chain-trick/dwell-time-preserving-versus-resetting-intermediate-sub-states.md),
which credits [Paul J. Hurtado and Adam S. Kirosingh, *Generalizations of the 'Linear Chain
Trick': Incorporating more flexible dwell time distributions into mean field ODE models* (Section
3, Theorem 6 (competing Poisson processes))][hurtado2018generalizations] (not read; unverified). -/
def BaseGrid (P : Params) (x : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ P.T₀.k → 1 ≤ b → b ≤ P.T₁.k →
    ODESolution (x a b)
      (fun t => (if a = 1 ∧ b = 1 then P.IX t else 0) +
        (if 1 < a then P.T₀.r t * x (a - 1) b t else 0) +
        (if 1 < b then P.T₁.r t * x a (b - 1) t else 0) - (P.T₀.r t + P.T₁.r t) * x a b t)
      0 (if a = 1 ∧ b = 1 then P.x₀ else 0)

/-- **Dwell-time-preserving intermediate sub-states.** For the parameters (with the $k_0$-th and
$k_1$-th event times with rates $r_0$ and $r_1$) and base sub-states $x_{0(a,b)}$, the amounts
$x_{Ik}$ for $1 \le k \le k_0$ solve

$$\dot x_{Ik} = r_1(t)\,x_{0(k,k_1)} + r_0(t)\,x_{I,k-1}\mathbf 1_{k>1} - r_0(t)\,x_{Ik}$$

on $[0, \infty)$, as locally absolutely continuous functions with this derivative almost
everywhere, with $x_{Ik}(0) = 0$. The initial condition is the reading introduced here.

Source: as defined on the repository page
[Dwell-time-preserving versus dwell-time-resetting intermediate sub-states in linear chain models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/peak-prevalence-in-multistage-sir-models/extended-linear-chain-trick/dwell-time-preserving-versus-resetting-intermediate-sub-states.md),
which credits [Paul J. Hurtado and Adam S. Kirosingh, *Generalizations of the 'Linear Chain
Trick': Incorporating more flexible dwell time distributions into mean field ODE models* (Theorem 9
(dwell-time-preserving intermediate sub-states))][hurtado2018generalizations] (not read;
unverified). -/
def PreservingChain (P : Params) (x : ℕ → ℕ → ℝ → ℝ) (y : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ P.T₀.k →
    ODESolution (y k)
      (fun t => P.T₁.r t * x k P.T₁.k t + (if 1 < k then P.T₀.r t * y (k - 1) t else 0) -
        P.T₀.r t * y k t) 0 0

theorem baseGrid_iff (P : Params) (x : ℕ → ℕ → ℝ → ℝ) :
    BaseGrid P x ↔ ∀ a b : ℕ, 1 ≤ a → a ≤ P.T₀.k → 1 ≤ b → b ≤ P.T₁.k →
      ODESolution (x a b)
        (fun t => (if a = 1 ∧ b = 1 then P.IX t else 0) +
          (if 1 < a then P.T₀.r t * x (a - 1) b t else 0) +
          (if 1 < b then P.T₁.r t * x a (b - 1) t else 0) - (P.T₀.r t + P.T₁.r t) * x a b t)
        0 (if a = 1 ∧ b = 1 then P.x₀ else 0) := by
  rw [BaseGrid]

theorem preservingChain_iff (P : Params) (x : ℕ → ℕ → ℝ → ℝ) (y : ℕ → ℝ → ℝ) :
    PreservingChain P x y ↔ ∀ k : ℕ, 1 ≤ k → k ≤ P.T₀.k →
      ODESolution (y k)
        (fun t => P.T₁.r t * x k P.T₁.k t + (if 1 < k then P.T₀.r t * y (k - 1) t else 0) -
          P.T₀.r t * y k t) 0 0 := by
  rw [PreservingChain]

/-! ### Forward-time solutions -/

private theorem odeSolution_zero : ODESolution (fun _ => 0) (fun _ => 0) 0 0 :=
  ⟨rfl, fun _ _ => contDiffOn_const.absolutelyContinuousOnInterval,
    Filter.Eventually.of_forall fun t => hasDerivAt_const t 0⟩

private theorem odeSolution_add {f g v w : ℝ → ℝ} {b c : ℝ} (hf : ODESolution f v 0 b)
    (hg : ODESolution g w 0 c) :
    ODESolution (fun t => f t + g t) (fun t => v t + w t) 0 (b + c) := by
  obtain ⟨hf0, hfac, hfd⟩ := hf
  obtain ⟨hg0, hgac, hgd⟩ := hg
  refine ⟨by simp only [hf0, hg0], fun T hT => (hfac T hT).add (hgac T hT), ?_⟩
  filter_upwards [hfd, hgd] with t h1 h2 using h1.add h2

private theorem odeSolution_sub {f g v w : ℝ → ℝ} {b c : ℝ} (hf : ODESolution f v 0 b)
    (hg : ODESolution g w 0 c) :
    ODESolution (fun t => f t - g t) (fun t => v t - w t) 0 (b - c) := by
  obtain ⟨hf0, hfac, hfd⟩ := hf
  obtain ⟨hg0, hgac, hgd⟩ := hg
  refine ⟨by simp only [hf0, hg0], fun T hT => (hfac T hT).sub (hgac T hT), ?_⟩
  filter_upwards [hfd, hgd] with t h1 h2 using h1.sub h2

private theorem odeSolution_sum {ι : Type*} (s : Finset ι) {f v : ι → ℝ → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, ODESolution (f i) (v i) 0 (c i)) :
    ODESolution (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, v i t) 0 (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using odeSolution_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact odeSolution_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem odeSolution_congr {f g v w : ℝ → ℝ} {b c : ℝ} (h : ODESolution f v 0 b)
    (hfg : ∀ t, f t = g t) (hvw : ∀ t, v t = w t) (hbc : b = c) : ODESolution g w 0 c := by
  obtain ⟨h0, hac, hd⟩ := h
  obtain rfl : f = g := funext hfg
  subst hbc
  exact ⟨h0, hac, hd.mono fun t ht => ht.congr_deriv (hvw t)⟩

private theorem odeSolution_continuousOn {f v : ℝ → ℝ} {b T : ℝ} (h : ODESolution f v 0 b)
    (hT : 0 ≤ T) : ContinuousOn f (uIcc 0 T) := by
  obtain ⟨-, hac, -⟩ := h
  exact (hac T hT).continuousOn

/-! ### Poisson stage weights -/

private theorem continuousOn_stageKernel {r : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hr : IntervalIntegrable r volume 0 t) (j : ℕ) :
    ContinuousOn (fun s => stageKernel r j t s) (uIcc 0 t) := by
  have hr' : IntegrableOn r (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 hr
  have hI : ContinuousOn (fun s => intensity r t s) (uIcc 0 t) :=
    intervalIntegral.continuousOn_primitive_interval_left hr'
  unfold stageKernel
  exact ((hI.pow (j - 1)).div_const _).mul (Real.continuous_exp.comp_continuousOn hI.neg)

private theorem intervalIntegrable_mul_stageKernel {f r : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hr : IntervalIntegrable r volume 0 t) (j : ℕ) :
    IntervalIntegrable (fun s => f s * stageKernel r j t s) volume 0 t :=
  hf.mul_continuousOn (continuousOn_stageKernel ht hr j)

-- `∫ f · survival = ∑ ∫ f · stageKernel` on `[0, t]`.
private theorem integral_mul_survival {f r : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hr : IntervalIntegrable r volume 0 t) (k : ℕ) :
    ∫ s in 0..t, f s * survival r k t s =
      ∑ j ∈ Finset.Icc 1 k, ∫ s in 0..t, f s * stageKernel r j t s := by
  rw [← intervalIntegral.integral_finsetSum fun j _ =>
    intervalIntegrable_mul_stageKernel ht hf hr j]
  simp only [survival, Finset.mul_sum]

-- `r t · ∫ f · stageKernel = ∫ f · eventDensity`.
private theorem mul_integral_stageKernel (f r : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    r t * ∫ s in 0..t, f s * stageKernel r k t s = ∫ s in 0..t, f s * eventDensity r k t s := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  simp only [eventDensity]
  ring

-- Every nonnegative, locally integrable rate and inflow admit a stage chain (from the mean-field
-- equations, which hold by construction), and every stage chain has the explicit stage amounts.
private theorem exists_stageChain {r IX : ℝ → ℝ} {k : ℕ} {x₀ : ℝ} (hk : 1 ≤ k) (hx₀ : 0 ≤ x₀)
    (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t) (hIX : ∀ t : ℝ, 0 ≤ t → 0 ≤ IX t)
    (hrInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIXInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T) :
    ∃ z, StageChain r IX k x₀ z := by
  have hMF : MeanField r IX (fun _ => 0) (fun _ _ => 0) k x₀ 0
      (fun t => x₀ * survival r k t 0 + ∫ s in 0..t, IX s * survival r k t s) (fun _ => 0) :=
    fun t ht => by
      have h1 : IntervalIntegrable (fun s => IX s * eventDensity r k t s) volume 0 t := by
        have h := (intervalIntegrable_mul_stageKernel ht (hIXInt t ht) (hrInt t ht) k).const_mul
          (r t)
        refine h.congr fun s _ => ?_
        simp only [eventDensity]
        ring
      have h2 : IntervalIntegrable (fun s => IX s * survival r k t s) volume 0 t :=
        (hIXInt t ht).mul_continuousOn (by
          unfold survival
          exact continuousOn_finsetSum _ fun j _ => continuousOn_stageKernel ht (hrInt t ht) j)
      refine ⟨h1, h2, ?_, rfl, by simp⟩
      simp only [mul_zero]
      exact intervalIntegrable_const
  obtain ⟨z, hz, -, -⟩ := ((PoissonLinearChainTrick.meanField_iff_stageChain r IX (fun _ => 0)
    (fun _ _ => 0) k x₀ 0 _ (fun _ => 0) hk hx₀ hr hIX hrInt hIXInt
    fun _ _ => intervalIntegrable_const).2.1).1 hMF
  exact ⟨z, hz⟩

private theorem stageChain_eq {r IX : ℝ → ℝ} {k : ℕ} {x₀ : ℝ} (hk : 1 ≤ k) (hx₀ : 0 ≤ x₀)
    (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t) (hIX : ∀ t : ℝ, 0 ≤ t → 0 ≤ IX t)
    (hrInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIXInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T) {z : ℕ → ℝ → ℝ}
    (hz : StageChain r IX k x₀ z) {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    z j t = x₀ * stageKernel r j t 0 + ∫ s in 0..t, IX s * stageKernel r j t s ∧ 0 ≤ z j t :=
  ((PoissonLinearChainTrick.meanField_iff_stageChain r IX (fun _ => 0) (fun _ _ => 0) k x₀ 0
    (fun _ => 0) (fun _ => 0) hk hx₀ hr hIX hrInt hIXInt
    fun _ _ => intervalIntegrable_const).2.2.1 z hz j hj hjk t ht).2

/-! ### The base grid -/

private theorem baseGrid_nonneg {P : Params} {x : ℕ → ℕ → ℝ → ℝ} (hx : BaseGrid P x) :
    ∀ a b : ℕ, 1 ≤ a → a ≤ P.T₀.k → 1 ≤ b → b ≤ P.T₁.k → ∀ t : ℝ, 0 ≤ t → 0 ≤ x a b t := by
  suffices H : ∀ n a b : ℕ, a + b = n → 1 ≤ a → a ≤ P.T₀.k → 1 ≤ b → b ≤ P.T₁.k →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ x a b t from fun a b => H (a + b) a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn ha hak hb hbk t ht
    have hp₀ : 1 < a → ∀ s : ℝ, 0 ≤ s → 0 ≤ x (a - 1) b s := fun h =>
      ih (a - 1 + b) (by omega) (a - 1) b rfl (by omega) (by omega) hb hbk
    have hp₁ : 1 < b → ∀ s : ℝ, 0 ≤ s → 0 ≤ x a (b - 1) s := fun h =>
      ih (a + (b - 1)) (by omega) a (b - 1) rfl ha hak (by omega) (by omega)
    -- `x a b` is a one-stage chain with rate `r₀ + r₁` fed by a nonnegative source
    have hF0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (if a = 1 ∧ b = 1 then P.IX s else 0) +
        (if 1 < a then P.T₀.r s * x (a - 1) b s else 0) +
        (if 1 < b then P.T₁.r s * x a (b - 1) s else 0) := fun s hs => by
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · split_ifs
        exacts [P.IX_nonneg s hs, le_rfl]
      · split_ifs with h
        exacts [mul_nonneg (P.T₀.r_nonneg s hs) (hp₀ h s hs), le_rfl]
      · split_ifs with h
        exacts [mul_nonneg (P.T₁.r_nonneg s hs) (hp₁ h s hs), le_rfl]
    have hFi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun s =>
        (if a = 1 ∧ b = 1 then P.IX s else 0) + (if 1 < a then P.T₀.r s * x (a - 1) b s else 0) +
          (if 1 < b then P.T₁.r s * x a (b - 1) s else 0)) volume 0 T := fun T hT => by
      refine IntervalIntegrable.add (IntervalIntegrable.add ?_ ?_) ?_
      · by_cases h : a = 1 ∧ b = 1
        · simpa only [h, and_self, ite_true] using P.intervalIntegrable_IX T hT
        · simpa only [h, ite_false] using intervalIntegrable_const
      · by_cases h : 1 < a
        · simpa only [h, ite_true] using (P.T₀.intervalIntegrable_r T hT).mul_continuousOn
            (odeSolution_continuousOn (hx (a - 1) b (by omega) (by omega) hb hbk) hT)
        · simpa only [h, ite_false] using intervalIntegrable_const
      · by_cases h : 1 < b
        · simpa only [h, ite_true] using (P.T₁.intervalIntegrable_r T hT).mul_continuousOn
            (odeSolution_continuousOn (hx a (b - 1) ha hak (by omega) (by omega)) hT)
        · simpa only [h, ite_false] using intervalIntegrable_const
    have hc : 0 ≤ if a = 1 ∧ b = 1 then P.x₀ else 0 := by
      split_ifs
      exacts [P.x₀_nonneg, le_rfl]
    exact (stageChain_eq (z := fun _ => x a b) le_rfl hc
      (fun s hs => add_nonneg (P.T₀.r_nonneg s hs) (P.T₁.r_nonneg s hs)) hF0
      (fun T hT => (P.T₀.intervalIntegrable_r T hT).add (P.T₁.intervalIntegrable_r T hT)) hFi
      ⟨hx a b ha hak hb hbk, fun j hj hj1 => absurd (hj.trans hj1) (by norm_num)⟩ le_rfl le_rfl
      ht).2

private theorem flux_nonneg {P : Params} {x : ℕ → ℕ → ℝ → ℝ} (hx : BaseGrid P x) {a : ℕ}
    (ha : 1 ≤ a) (hak : a ≤ P.T₀.k) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.T₁.r t * x a P.T₁.k t :=
  mul_nonneg (P.T₁.r_nonneg t ht) (baseGrid_nonneg hx a _ ha hak P.T₁.one_le_k le_rfl t ht)

private theorem flux_intervalIntegrable {P : Params} {x : ℕ → ℕ → ℝ → ℝ} (hx : BaseGrid P x)
    {a : ℕ} (ha : 1 ≤ a) (hak : a ≤ P.T₀.k) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => P.T₁.r t * x a P.T₁.k t) volume 0 T :=
  (P.T₁.intervalIntegrable_r T hT).mul_continuousOn
    (odeSolution_continuousOn (hx a _ ha hak P.T₁.one_le_k le_rfl) hT)

/-! ### Row sums: the clock-1 terms telescope -/

private theorem sum_Icc_ite_pred (c : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ b ∈ Finset.Icc 1 n, (if 1 < b then c * g (b - 1) else 0) =
      c * (∑ b ∈ Finset.Icc 1 n, g b - g n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih hm]
      simp only [show 1 < m + 1 by omega, ite_true, Nat.add_sub_cancel]
      ring

private theorem rowSum_deriv (IX r₀ r₁ yprev ya : ℝ) (g g' : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (a : ℕ) :
    ∑ b ∈ Finset.Icc 1 n, ((if a = 1 ∧ b = 1 then IX else 0) + (if 1 < a then r₀ * g' b else 0) +
        (if 1 < b then r₁ * g (b - 1) else 0) - (r₀ + r₁) * g b) +
      (r₁ * g n + (if 1 < a then r₀ * yprev else 0) - r₀ * ya) =
    (if a = 1 then IX else 0) + (if 1 < a then r₀ * (∑ b ∈ Finset.Icc 1 n, g' b + yprev) else 0) -
      r₀ * (∑ b ∈ Finset.Icc 1 n, g b + ya) := by
  have h1 : ∑ b ∈ Finset.Icc 1 n, (if a = 1 ∧ b = 1 then IX else 0) = if a = 1 then IX else 0 := by
    by_cases ha : a = 1 <;> simp [ha, hn]
  have h2 : ∑ b ∈ Finset.Icc 1 n, (if 1 < a then r₀ * g' b else 0) =
      if 1 < a then r₀ * ∑ b ∈ Finset.Icc 1 n, g' b else 0 := by
    split_ifs <;> simp [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2,
    sum_Icc_ite_pred r₁ g hn, ← Finset.mul_sum]
  split_ifs <;> ring

-- The row sums of the base grid together with the preserving chain form a `k₀`-stage chain.
private theorem stageChain_rowSum {P : Params} {x : ℕ → ℕ → ℝ → ℝ} (hx : BaseGrid P x)
    {y : ℕ → ℝ → ℝ} (hy : PreservingChain P x y) :
    StageChain P.T₀.r P.IX P.T₀.k P.x₀
      (fun a t => ∑ b ∈ Finset.Icc 1 P.T₁.k, x a b t + y a t) := by
  have key : ∀ a : ℕ, 1 ≤ a → a ≤ P.T₀.k →
      ODESolution (fun t => ∑ b ∈ Finset.Icc 1 P.T₁.k, x a b t + y a t)
        (fun t => (if a = 1 then P.IX t else 0) +
          (if 1 < a then P.T₀.r t * (∑ b ∈ Finset.Icc 1 P.T₁.k, x (a - 1) b t + y (a - 1) t)
            else 0) - P.T₀.r t * (∑ b ∈ Finset.Icc 1 P.T₁.k, x a b t + y a t))
        0 (if a = 1 then P.x₀ else 0) := fun a ha hak =>
    odeSolution_congr (odeSolution_add (odeSolution_sum (Finset.Icc 1 P.T₁.k) (f := fun b => x a b)
      fun b hb => hx a b ha hak (Finset.mem_Icc.1 hb).1 (Finset.mem_Icc.1 hb).2) (hy a ha hak))
      (fun t => rfl)
      (fun t => rowSum_deriv (P.IX t) (P.T₀.r t) (P.T₁.r t) (y (a - 1) t) (y a t)
        (fun b => x a b t) (fun b => x (a - 1) b t) P.T₁.one_le_k a)
      (by
        rw [add_zero]
        by_cases h : a = 1 <;> simp [h, P.T₁.one_le_k])
  refine ⟨odeSolution_congr (key 1 le_rfl P.T₀.one_le_k) (fun t => rfl) (fun t => by simp)
    (by simp), fun j hj hjk => odeSolution_congr (key j (by omega) hjk) (fun t => rfl)
    (fun t => ?_) (by simp [show j ≠ 1 by omega])⟩
  simp only [show j ≠ 1 by omega, ite_false, show 1 < j by omega, ite_true]
  ring

/-! ### The preserving chain -/

private theorem sum_Icc_sum_Icc_sub (g : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 k, g a (k - a + 1) =
      ∑ a ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n - a + 1), g a j := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ a ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (m + 1 - a + 1), g a j =
        ∑ j ∈ Finset.Icc 1 (m - a + 1), g a j + g a (m + 1 - a + 1) := fun a ha => by
      rw [Finset.mem_Icc] at ha
      rw [show m + 1 - a + 1 = m - a + 1 + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)
        (fun a => ∑ j ∈ Finset.Icc 1 (m + 1 - a + 1), g a j),
      Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) (fun a => g a (m + 1 - a + 1))]
    simp only [Nat.sub_self, zero_add, Finset.Icc_self, Finset.sum_singleton]
    ring

-- A preserving chain exists, and every preserving chain is the sum over the entry positions `a`
-- of the `(k₀ - a + 1)`-stage chains fed by `r₁ x_{0(a,k₁)}`.
private theorem preservingChain_eq {P : Params} {x : ℕ → ℕ → ℝ → ℝ} (hx : BaseGrid P x) :
    (∃ y, PreservingChain P x y) ∧ ∀ y, PreservingChain P x y →
      ∀ k : ℕ, 1 ≤ k → k ≤ P.T₀.k → ∀ t : ℝ, 0 ≤ t →
        y k t = ∑ a ∈ Finset.Icc 1 k,
          ∫ s in 0..t, P.T₁.r s * x a P.T₁.k s * stageKernel P.T₀.r (k - a + 1) t s := by
  have hZ : ∀ a : ℕ, ∃ z : ℕ → ℝ → ℝ, 1 ≤ a → a ≤ P.T₀.k →
      StageChain P.T₀.r (fun t => P.T₁.r t * x a P.T₁.k t) (P.T₀.k - a + 1) 0 z := fun a => by
    by_cases h : 1 ≤ a ∧ a ≤ P.T₀.k
    · obtain ⟨z, hz⟩ := exists_stageChain (k := P.T₀.k - a + 1)
        (IX := fun t => P.T₁.r t * x a P.T₁.k t) (by omega) le_rfl P.T₀.r_nonneg
        (fun t ht => flux_nonneg hx h.1 h.2 ht) P.T₀.intervalIntegrable_r
        (fun T hT => flux_intervalIntegrable hx h.1 h.2 hT)
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Z hZ using hZ
  have hZeq : ∀ a : ℕ, 1 ≤ a → a ≤ P.T₀.k → ∀ j : ℕ, 1 ≤ j → j ≤ P.T₀.k - a + 1 →
      ∀ t : ℝ, 0 ≤ t → Z a j t =
        ∫ s in 0..t, P.T₁.r s * x a P.T₁.k s * stageKernel P.T₀.r j t s :=
      fun a ha hak j hj hjk t ht => by
    rw [(stageChain_eq (by omega) le_rfl P.T₀.r_nonneg (fun t ht => flux_nonneg hx ha hak ht)
      P.T₀.intervalIntegrable_r (fun T hT => flux_intervalIntegrable hx ha hak hT) (hZ a ha hak)
      hj hjk ht).1, zero_mul, zero_add]
  set Y : ℕ → ℝ → ℝ := fun k t => ∑ a ∈ Finset.Icc 1 k, Z a (k - a + 1) t with hY
  have hYchain : PreservingChain P x Y := by
    intro k hk hkk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hrest : ∀ a ∈ Finset.Icc 1 m, ODESolution (Z a (m + 1 - a + 1))
        (fun t => P.T₀.r t * (Z a (m - a + 1) t - Z a (m + 1 - a + 1) t)) 0 0 := fun a ha => by
      rw [Finset.mem_Icc] at ha
      have h := (hZ a ha.1 (by omega)).2 (m + 1 - a + 1) (by omega) (by omega)
      rwa [show m + 1 - a + 1 - 1 = m - a + 1 by omega] at h
    refine odeSolution_congr (odeSolution_add (odeSolution_sum (Finset.Icc 1 m) hrest)
      (hZ (m + 1) hk hkk).1) (fun t => ?_) (fun t => ?_) (by simp)
    · simp only [hY, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, zero_add]
    · have hif : (if 1 < m + 1 then P.T₀.r t * Y (m + 1 - 1) t else 0) = P.T₀.r t * Y m t := by
        split_ifs with h
        · rfl
        · obtain rfl : m = 0 := by omega
          simp [hY]
      rw [hif]
      simp only [hY, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, zero_add]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
  have hYeq : ∀ k : ℕ, 1 ≤ k → k ≤ P.T₀.k → ∀ t : ℝ, 0 ≤ t → Y k t = ∑ a ∈ Finset.Icc 1 k,
      ∫ s in 0..t, P.T₁.r s * x a P.T₁.k s * stageKernel P.T₀.r (k - a + 1) t s :=
    fun k hk hkk t ht => Finset.sum_congr rfl fun a ha => by
      rw [Finset.mem_Icc] at ha
      exact hZeq a ha.1 (by omega) _ (by omega) (by omega) t ht
  refine ⟨⟨Y, hYchain⟩, fun y hy k hk hkk t ht => ?_⟩
  rw [← hYeq k hk hkk t ht]
  -- the difference of two preserving chains is a chain without inflow, hence zero
  have hd : StageChain P.T₀.r (fun _ => 0) P.T₀.k 0 (fun j t => y j t - Y j t) := by
    refine ⟨odeSolution_congr (odeSolution_sub (hy 1 le_rfl P.T₀.one_le_k)
      (hYchain 1 le_rfl P.T₀.one_le_k)) (fun t => rfl) (fun t => by simp; ring) (by simp),
      fun j hj hjk => odeSolution_congr (odeSolution_sub (hy j (by omega) hjk)
        (hYchain j (by omega) hjk)) (fun t => rfl) (fun t => ?_) (by simp)⟩
    simp only [show 1 < j by omega, ite_true]
    ring
  have h0 := (stageChain_eq P.T₀.one_le_k le_rfl P.T₀.r_nonneg (fun _ _ => le_rfl)
    P.T₀.intervalIntegrable_r (fun _ _ => intervalIntegrable_const) hd hk hkk ht).1
  simp only [zero_mul, zero_add, intervalIntegral.integral_zero] at h0
  linarith

/-! ### Intermediate sub-states -/

/-- **Intermediate sub-states that reset or preserve a Poisson event dwell time.** For a Poisson
event time with rate $r$ and number $k$, started at time $s$, write $\mathcal S^k_r(t,s)$ and
$h^k_r(t,s)$ for its survival function and its density at time $t$: with
$m = \int_s^t r(u)\,du$,

$$\mathcal S^k_r(t,s) = \sum_{j=1}^{k} \frac{m^{j-1}}{(j-1)!}\,e^{-m}, \qquad
h^k_r(t,s) = r(t)\,\frac{m^{k-1}}{(k-1)!}\,e^{-m}.$$

A state is read as having dwell time that event time when the amount in it at time $t \ge 0$ is
$x(0)\,\mathcal S^k_r(t,0) + \int_0^t \mathcal J(s)\,\mathcal S^k_r(t,s)\,ds$ for its inflow
$\mathcal J$, and its outflow is $x(0)\,h^k_r(t,0) + \int_0^t \mathcal J(s)\,h^k_r(t,s)\,ds$; this
mean-field reading of the statements about the law of the time spent in a state is the reading
introduced here. Take the parameters (inflow $\mathcal I_X$, initial amount $x_0$, and the clocks,
the $k_0$-th and $k_1$-th event times with rates $r_0$ and $r_1$) and base sub-states $x_{0(a,b)}$.

1. Resetting intermediate state. Let the flux into $X_I$ be
   $\mathcal J(t) = r_1(t) \sum_{a=1}^{k_0} x_{0(a,k_1)}(t)$, and let a particle in $X_I$ stay for
   an independent $\kappa$-th event time with rate $\varrho$. An amount $x_I$ satisfies
   $x_I(t) = \int_0^t \mathcal J(s)\,\mathcal S^\kappa_\varrho(t,s)\,ds$ for every $t \ge 0$ exactly
   when $x_I = \sum_{k=1}^{\kappa} x_{Ik}$ on $[0, \infty)$ for a chain of $\kappa$ sub-states
   $\dot x_{I1} = \mathcal J(t) - \varrho(t)\,x_{I1}$,
   $\dot x_{Ik} = \varrho(t)\,(x_{I,k-1} - x_{Ik})$ for $2 \le k \le \kappa$, all starting at $0$
   (this initial condition is the reading introduced here); and the exit flux of every such chain is
   $\varrho(t)\,x_{I\kappa}(t) = \int_0^t \mathcal J(s)\,h^\kappa_\varrho(t,s)\,ds$.
2. Dwell-time-preserving intermediate state. An amount $x_I$ satisfies
   $x_I(t) = \sum_{a=1}^{k_0} \int_0^t r_1(s)\,x_{0(a,k_1)}(s)\,\mathcal S^{k_0-a+1}_{r_0}(t,s)\,ds$
   for every $t \ge 0$, that is, a particle entering $X_I$ after $a-1$ of the $k_0$ events stays for
   a $(k_0-a+1)$-th event time with rate $r_0$, exactly when $x_I = \sum_{k=1}^{k_0} x_{Ik}$ on
   $[0, \infty)$ for dwell-time-preserving intermediate sub-states $x_{Ik}$. For all such
   sub-states and $t \ge 0$, the exit flux of $X_I$ is
   $r_0(t)\,x_{Ik_0}(t) =
   \sum_{a=1}^{k_0} \int_0^t r_1(s)\,x_{0(a,k_1)}(s)\,h^{k_0-a+1}_{r_0}(t,s)\,ds$,
   the amount in X is
   $\sum_{a,b} x_{0(a,b)}(t) + \sum_k x_{Ik}(t) = x_0\,\mathcal S^{k_0}_{r_0}(t,0) +
   \int_0^t \mathcal I_X(s)\,\mathcal S^{k_0}_{r_0}(t,s)\,ds$, and the flux out of X is
   $r_0(t)\,\big(\sum_b x_{0(k_0,b)}(t) + x_{Ik_0}(t)\big) = x_0\,h^{k_0}_{r_0}(t,0) +
   \int_0^t \mathcal I_X(s)\,h^{k_0}_{r_0}(t,s)\,ds$, so the time spent in X has the law of the
   $k_0$-th event time with rate $r_0$.

Source: as stated on the repository page
[Dwell-time-preserving versus dwell-time-resetting intermediate sub-states in linear chain models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/peak-prevalence-in-multistage-sir-models/extended-linear-chain-trick/dwell-time-preserving-versus-resetting-intermediate-sub-states.md),
which credits [Paul J. Hurtado and Adam S. Kirosingh, *Generalizations of the 'Linear Chain
Trick': Incorporating more flexible dwell time distributions into mean field ODE models* (Theorem 8
(dwell-time-altering intermediate sub-states), Theorem 9 (dwell-time-preserving intermediate
sub-states))][hurtado2018generalizations] (not read; unverified). -/
theorem intermediate_subStates (P : Params) {x : ℕ → ℕ → ℝ → ℝ} (hx : BaseGrid P x) :
    (∀ R : EventTime,
      (∀ xI : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → xI t = ∫ s in 0..t,
          P.T₁.r s * (∑ a ∈ Finset.Icc 1 P.T₀.k, x a P.T₁.k s) * survival R.r R.k t s) ↔
        ∃ z : ℕ → ℝ → ℝ,
          StageChain R.r (fun t => P.T₁.r t * ∑ a ∈ Finset.Icc 1 P.T₀.k, x a P.T₁.k t) R.k 0 z ∧
            ∀ t : ℝ, 0 ≤ t → xI t = ∑ j ∈ Finset.Icc 1 R.k, z j t) ∧
      ∀ z : ℕ → ℝ → ℝ,
        StageChain R.r (fun t => P.T₁.r t * ∑ a ∈ Finset.Icc 1 P.T₀.k, x a P.T₁.k t) R.k 0 z →
          ∀ t : ℝ, 0 ≤ t → R.r t * z R.k t = ∫ s in 0..t,
            P.T₁.r s * (∑ a ∈ Finset.Icc 1 P.T₀.k, x a P.T₁.k s) * eventDensity R.r R.k t s) ∧
    (∀ xI : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → xI t = ∑ a ∈ Finset.Icc 1 P.T₀.k, ∫ s in 0..t,
          P.T₁.r s * x a P.T₁.k s * survival P.T₀.r (P.T₀.k - a + 1) t s) ↔
        ∃ y : ℕ → ℝ → ℝ, PreservingChain P x y ∧
          ∀ t : ℝ, 0 ≤ t → xI t = ∑ k ∈ Finset.Icc 1 P.T₀.k, y k t) ∧
    ∀ y : ℕ → ℝ → ℝ, PreservingChain P x y → ∀ t : ℝ, 0 ≤ t →
      P.T₀.r t * y P.T₀.k t = ∑ a ∈ Finset.Icc 1 P.T₀.k, ∫ s in 0..t,
          P.T₁.r s * x a P.T₁.k s * eventDensity P.T₀.r (P.T₀.k - a + 1) t s ∧
      (∑ a ∈ Finset.Icc 1 P.T₀.k, ∑ b ∈ Finset.Icc 1 P.T₁.k, x a b t) +
          ∑ k ∈ Finset.Icc 1 P.T₀.k, y k t =
        P.x₀ * survival P.T₀.r P.T₀.k t 0 + ∫ s in 0..t, P.IX s * survival P.T₀.r P.T₀.k t s ∧
      P.T₀.r t * (∑ b ∈ Finset.Icc 1 P.T₁.k, x P.T₀.k b t + y P.T₀.k t) =
        P.x₀ * eventDensity P.T₀.r P.T₀.k t 0 +
          ∫ s in 0..t, P.IX s * eventDensity P.T₀.r P.T₀.k t s := by
  -- the flux from the base grid into the intermediate state
  have hJ0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ P.T₁.r t * ∑ a ∈ Finset.Icc 1 P.T₀.k, x a P.T₁.k t :=
    fun t ht => mul_nonneg (P.T₁.r_nonneg t ht) (Finset.sum_nonneg fun a ha =>
      baseGrid_nonneg hx a _ (Finset.mem_Icc.1 ha).1 (Finset.mem_Icc.1 ha).2 P.T₁.one_le_k le_rfl
        t ht)
  have hJi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t => P.T₁.r t * ∑ a ∈ Finset.Icc 1 P.T₀.k, x a P.T₁.k t) volume 0 T :=
    fun T hT => (P.T₁.intervalIntegrable_r T hT).mul_continuousOn (continuousOn_finsetSum _
      fun a ha => odeSolution_continuousOn (hx a _ (Finset.mem_Icc.1 ha).1
        (Finset.mem_Icc.1 ha).2 P.T₁.one_le_k le_rfl) hT)
  refine ⟨fun R => ?_, ?_⟩
  · -- resetting: a `κ`-stage chain fed by the flux
    have hsum : ∀ z : ℕ → ℝ → ℝ,
        StageChain R.r (fun t => P.T₁.r t * ∑ a ∈ Finset.Icc 1 P.T₀.k, x a P.T₁.k t) R.k 0 z →
          ∀ t : ℝ, 0 ≤ t → ∑ j ∈ Finset.Icc 1 R.k, z j t = ∫ s in 0..t,
            P.T₁.r s * (∑ a ∈ Finset.Icc 1 P.T₀.k, x a P.T₁.k s) * survival R.r R.k t s :=
      fun z hz t ht => by
        rw [integral_mul_survival ht (hJi t ht) (R.intervalIntegrable_r t ht)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(stageChain_eq R.one_le_k le_rfl R.r_nonneg hJ0 R.intervalIntegrable_r hJi hz
          (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 ht).1, zero_mul, zero_add]
    refine ⟨fun xI => ⟨fun hxI => ?_,
      fun ⟨z, hz, hxz⟩ t ht => (hxz t ht).trans (hsum z hz t ht)⟩, fun z hz t ht => ?_⟩
    · obtain ⟨z, hz⟩ := exists_stageChain R.one_le_k le_rfl R.r_nonneg hJ0 R.intervalIntegrable_r
        hJi
      exact ⟨z, hz, fun t ht => (hxI t ht).trans (hsum z hz t ht).symm⟩
    · rw [(stageChain_eq R.one_le_k le_rfl R.r_nonneg hJ0 R.intervalIntegrable_r hJi hz
        R.one_le_k le_rfl ht).1, zero_mul, zero_add, mul_integral_stageKernel]
  · -- preserving: the sum of the chains entered at each position
    obtain ⟨⟨Y, hY⟩, hYeq⟩ := preservingChain_eq hx
    have hsum : ∀ y : ℕ → ℝ → ℝ, PreservingChain P x y → ∀ t : ℝ, 0 ≤ t →
        ∑ k ∈ Finset.Icc 1 P.T₀.k, y k t = ∑ a ∈ Finset.Icc 1 P.T₀.k, ∫ s in 0..t,
          P.T₁.r s * x a P.T₁.k s * survival P.T₀.r (P.T₀.k - a + 1) t s := fun y hy t ht => by
      rw [Finset.sum_congr rfl fun k hk => hYeq y hy k (Finset.mem_Icc.1 hk).1
        (Finset.mem_Icc.1 hk).2 t ht, sum_Icc_sum_Icc_sub
        (fun a j => ∫ s in 0..t, P.T₁.r s * x a P.T₁.k s * stageKernel P.T₀.r j t s)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [integral_mul_survival ht (flux_intervalIntegrable hx (Finset.mem_Icc.1 ha).1
        (Finset.mem_Icc.1 ha).2 ht) (P.T₀.intervalIntegrable_r t ht)]
    refine ⟨fun xI => ⟨fun hxI => ⟨Y, hY, fun t ht => (hxI t ht).trans (hsum Y hY t ht).symm⟩,
      fun ⟨y, hy, hxy⟩ t ht => (hxy t ht).trans (hsum y hy t ht)⟩, fun y hy t ht => ⟨?_, ?_, ?_⟩⟩
    · rw [hYeq y hy _ P.T₀.one_le_k le_rfl t ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_integral_stageKernel _ _ _ _
    · have hw := stageChain_rowSum hx hy
      rw [← Finset.sum_add_distrib]
      have e : ∀ a ∈ Finset.Icc 1 P.T₀.k, ∑ b ∈ Finset.Icc 1 P.T₁.k, x a b t + y a t =
          P.x₀ * stageKernel P.T₀.r a t 0 + ∫ s in 0..t, P.IX s * stageKernel P.T₀.r a t s :=
        fun a ha => (stageChain_eq P.T₀.one_le_k P.x₀_nonneg P.T₀.r_nonneg P.IX_nonneg
          P.T₀.intervalIntegrable_r P.intervalIntegrable_IX hw (Finset.mem_Icc.1 ha).1
          (Finset.mem_Icc.1 ha).2 ht).1
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum,
        integral_mul_survival ht (P.intervalIntegrable_IX t ht) (P.T₀.intervalIntegrable_r t ht)]
      rfl
    · have e := (stageChain_eq P.T₀.one_le_k P.x₀_nonneg P.T₀.r_nonneg P.IX_nonneg
        P.T₀.intervalIntegrable_r P.intervalIntegrable_IX (stageChain_rowSum hx hy)
        P.T₀.one_le_k le_rfl ht).1
      beta_reduce at e
      rw [e, mul_add, mul_integral_stageKernel]
      simp only [eventDensity]
      ring

end Domains.Biology.Epidemiology.PoissonLinearChainIntermediate
