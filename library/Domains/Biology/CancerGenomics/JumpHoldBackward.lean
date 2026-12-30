/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Analysis.ODE.ExponentialRenewal

/-!
# Backward equations for jump-and-hold payoffs

The stopped-payoff argument combines those in `DrugSanctuaryBranchingPopulationGFEqProd`
and `TypeGraphHittingTimeLimit`, allowing both a terminal payoff and killing.
-/

namespace MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {S : Type*} {q : S → ℝ} {φ : S → ℝ → ℝ} {A : Set S} {g : S → ℝ}

-- If the jump budget runs out, use the candidate value at the remaining time.
open scoped Classical in
private noncomputable def stoppedPayoff (A : Set S) (q : S → ℝ) (φ : S → ℝ → ℝ) :
    ℕ → S → ℝ → (ℕ → (S → S) × ℝ) → ℝ
  | 0, x, t, _ => φ x (max t 0)
  | m + 1, x, t, ω => if x ∈ A then 0 else if t < (ω 0).2 / q x then φ x 0
      else stoppedPayoff A q φ m ((ω 0).1 x) (t - (ω 0).2 / q x) (ctmcShift 1 ω)

private lemma norm_stoppedPayoff (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (m : ℕ) (x : S) (t : ℝ) (ω : ℕ → (S → S) × ℝ) : ‖stoppedPayoff A q φ m x t ω‖ ≤ 1 := by
  induction m generalizing x t ω with
  | zero => exact hb _ _ (le_max_right _ _)
  | succ m ih =>
    rw [stoppedPayoff]
    split_ifs
    · simp
    · exact hb _ _ le_rfl
    · exact ih _ _ _

open scoped Classical in
private lemma payoff_safe (hq : ∀ x, 0 < q x) (hinit : ∀ x ∉ A, φ x 0 = g x)
    (m : ℕ) (x : S) (t : ℝ) (ω : ℕ → (S → S) × ℝ) (hE : ∀ j, 0 ≤ (ω j).2)
    (ht : 0 ≤ t) (hm : t < jumpTime q x ω m) :
    stoppedPayoff A q φ m x t ω = if ∀ j, jumpTime q x ω j ≤ t → ctmcJumpChain x ω j ∉ A
      then g (stateAt q m x t ω) else 0 := by
  induction m generalizing x t ω with
  | zero => simp [jumpTime, not_lt_of_ge ht] at hm
  | succ m ih =>
    have hE' (j : ℕ) : 0 ≤ (ctmcShift 1 ω j).2 := hE (1 + j)
    have shift : (∀ j, jumpTime q x ω j ≤ t → ctmcJumpChain x ω j ∉ A) ↔ x ∉ A ∧
        ∀ j, jumpTime q ((ω 0).1 x) (ctmcShift 1 ω) j ≤ t - (ω 0).2 / q x →
          ctmcJumpChain ((ω 0).1 x) (ctmcShift 1 ω) j ∉ A := by
      simp only [le_sub_iff_add_le', ← jumpTime_succ_eq, ← ctmcJumpChain_succ_eq]
      refine ⟨fun h => ⟨h 0 (by simpa [jumpTime]), fun j => h (j + 1)⟩, ?_⟩
      rintro ⟨hx, hs⟩ (_ | j)
      · exact fun _ => hx
      · exact hs j
    rw [stoppedPayoff, stateAt, shift]
    by_cases hx : x ∈ A
    · simp [hx]
    simp only [hx, ↓reduceIte, not_false_eq_true, true_and]
    by_cases h : t < (ω 0).2 / q x
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left, hinit x hx]
      exact fun j hj => False.elim ((sub_neg.mpr h).not_ge
        ((jumpTime_nonneg hq hE' _ j).trans hj))
    · rw [jumpTime_succ_eq, ← sub_lt_iff_lt_add'] at hm
      rw [ite_eq_right h, ite_eq_right h, ih _ _ _ hE' (sub_nonneg.mpr (le_of_not_gt h)) hm]

variable [instC : Countable S] [instM : MeasurableSpace S] [instS : MeasurableSingletonClass S]

private lemma measurable_stoppedPayoff (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (m : ℕ) :
    Measurable fun z : S × ℝ × (ℕ → (S → S) × ℝ) => stoppedPayoff A q φ m z.1 z.2.1 z.2.2 := by
  induction m with
  | zero =>
    refine measurable_from_prod_countable_right fun x => ?_
    have h : Continuous fun t : ℝ => φ x (max t 0) :=
      (hc x).comp_continuous (continuous_id'.max continuous_const) (fun _ => le_max_right _ _)
    exact h.measurable.comp measurable_fst
  | succ m ih =>
    refine measurable_from_prod_countable_right fun x => ?_
    classical
    by_cases hx : x ∈ A
    · simp only [stoppedPayoff, hx, ↓reduceIte]; exact measurable_const
    have hz : Measurable fun p : ℝ × (ℕ → (S → S) × ℝ) => p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have he := hz.snd.div_const (q x)
    have hsh : Measurable (ctmcShift (ι := S) 1) :=
      Measurable.of_eval fun k => measurable_pi_apply (1 + k)
    simp only [stoppedPayoff, hx, ↓reduceIte]
    exact Measurable.ite (measurableSet_lt measurable_fst he) measurable_const
      (ih.comp (((measurable_pi_apply x).comp hz.fst).prodMk
        ((measurable_fst.sub he).prodMk (hsh.comp measurable_snd))))

private lemma integral_stoppedPayoff {K : S → PMF S} (hq : ∀ x, 0 < q x)
    (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (hdead : ∀ x ∈ A, ∀ t ≥ 0, φ x t = 0)
    (hr : ∀ x ∉ A, ∀ t, 0 ≤ t → φ x 0 * Real.exp (-(q x * t)) + q x *
      ∫ s in (0 : ℝ)..t, Real.exp (-(q x * s)) * (∫ y, φ y (t - s) ∂(K x).toMeasure) = φ x t)
    (m : ℕ) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, stoppedPayoff A q φ m x t ω ∂inputMeasure K) = φ x t := by
  induction m generalizing x t with
  | zero => simp [stoppedPayoff, max_eq_left ht]
  | succ m ih =>
    classical
    by_cases hx : x ∈ A
    · simp [stoppedPayoff, hx, hdead x hx t ht]
    let G := fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) =>
      if t < p.1.2 / q x then φ x 0 else stoppedPayoff A q φ m (p.1.1 x) (t - p.1.2 / q x) p.2
    have hm : Measurable G := by
      have he : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => p.1.2 / q x :=
        measurable_fst.snd.div_const _
      exact Measurable.ite (measurableSet_lt measurable_const he) measurable_const
        ((measurable_stoppedPayoff (A := A) (q := q) hc m).comp
          (((measurable_pi_apply x).comp measurable_fst.fst).prodMk
            ((measurable_const.sub he).prodMk measurable_snd)))
    have hi : Integrable G ((stepMeasure K).prod (inputMeasure K)) := by
      refine .of_bound hm.aestronglyMeasurable 1 (.of_forall fun p => ?_)
      unfold G
      split_ifs
      · exact hb _ _ le_rfl
      · exact norm_stoppedPayoff hb _ _ _ _
    have hm' : Measurable fun ω : ℕ → (S → S) × ℝ => (ω 0, ctmcShift 1 ω) :=
      (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
    have hExpProb := isProbabilityMeasure_expMeasure (r := 1) one_pos
    have hstep := hi.integral_prod_left
    rw [stepMeasure] at hstep
    simp only [stoppedPayoff, hx, ↓reduceIte]
    change (∫ ω, G (ω 0, ctmcShift 1 ω) ∂inputMeasure K) = _
    rw [← integral_map hm'.aemeasurable hm.aestronglyMeasurable, inputMeasure_map_first,
      integral_prod _ hi, stepMeasure, integral_prod_symm _ hstep, ← hr x hx t ht]
    refine integral_expMeasure_renewal (f := fun s => ∫ y, φ y s ∂(K x).toMeasure)
      (hq x) ht hstep.integral_prod_right fun e _ => ?_
    by_cases he : t < e / q x
    · simp [G, he]
    · have hs := sub_nonneg.mpr (not_lt.mp he)
      simp only [G, he, ↓reduceIte, ih _ _ hs]
      rw [← Measure.infinitePi_map_eval (fun y => (K y).toMeasure) x,
        integral_map (measurable_pi_apply x).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]

/-- **Backward equation for a payoff killed on entry to a set.** On a countable measurable
space $S$ with measurable singletons, let $K(y,\cdot)$ be a probability mass function on $S$
for each $y\in S$, $q:S\to(0,\infty)$, $A\subseteq S$ and $g:S\to\mathbb R$. From $x\in S$,
let $Y_0=x$ and draw $Y_{j+1}$ from $K(Y_j,\cdot)$ at each step $j=0,1,\ldots$. Set $T_0=0$
and $T_{j+1}=T_j+E_j/q(Y_j)$, where the $E_j$ are independent rate-one exponential clocks
independent of the chain. Assume $T_j\to\infty$ almost surely from $x$ and write $X_t=Y_j$
for $T_j\le t<T_{j+1}$.

Let $\varphi:S\times\mathbb R\to\mathbb R$. For each $y$, suppose $\varphi(y,s)$ and
$m(y,s)=\int_S\varphi(z,s)\,K(y,dz)$ are continuous in $s\ge0$, with $|\varphi(y,s)|\le1$
and $\varphi(y,s)=0$ on $A$ for $s\ge0$. For $y\notin A$ assume $\varphi(y,0)=g(y)$ and
$\partial_s^+\varphi(y,s)=q(y)(m(y,s)-\varphi(y,s))$ for every $s\ge0$ (right derivative).
For $t\ge0$ let $B_t$ be the event that $Y_j\notin A$ for every $j$ with $T_j\le t$.
Then $\mathbb E_x[\mathbf 1_{B_t}g(X_t)]=\varphi(x,t)$. -/
public theorem integral_indicator_path_of_backward {K : S → PMF S} (hq : ∀ x, 0 < q x)
    (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (hdead : ∀ x ∈ A, ∀ t ≥ 0, φ x t = 0) (hinit : ∀ x ∉ A, φ x 0 = g x)
    (hm : ∀ x, ContinuousOn (fun t => ∫ y, φ y t ∂(K x).toMeasure) (Ici 0))
    (hd : ∀ x ∉ A, ∀ t ≥ 0, HasDerivWithinAt (φ x)
      (q x * ((∫ y, φ y t ∂(K x).toMeasure) - φ x t)) (Ici t) t)
    (x : S) {t : ℝ} (ht : 0 ≤ t)
    (hne : ∀ᵐ ω ∂inputMeasure K, Tendsto (jumpTime q x ω) atTop atTop) :
    (∫ ω, {ω | ∀ j, jumpTime q x ω j ≤ t → ctmcJumpChain x ω j ∉ A}.indicator
      (fun ω => g (path q x ω t)) ω ∂inputMeasure K) = φ x t := by
  classical
  have hint := integral_stoppedPayoff (K := K) hq hc hb hdead
    (fun z hz _ hs => MathlibExt.Analysis.ODE.renewal_of_deriv hs (hc z) (hm z) (hd z hz))
  refine tendsto_nhds_unique (l := atTop (α := ℕ))
    (f := fun m => ∫ ω, stoppedPayoff A q φ m x t ω ∂inputMeasure K) ?_
    (tendsto_const_nhds.congr fun m => (hint m x t ht).symm)
  refine tendsto_integral_of_dominated_convergence (F := fun m => stoppedPayoff A q φ m x t)
    (fun _ => 1)
    (fun m => ((measurable_stoppedPayoff (A := A) (q := q) hc m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (integrable_const _) (fun m => .of_forall fun ω => norm_stoppedPayoff hb m x t ω) ?_
  filter_upwards [hne, ae_clock_nonneg K] with ω hω hE
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω.eventually_gt_atTop t] with m hm'
  rw [payoff_safe hq hinit m x t ω hE ht hm', stateAt_eq_path ht hm']
  rfl

end MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold
