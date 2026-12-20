/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugWindowTumorControl
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
Tests for the drug-window tumor-control problem: a model on the unit ball of `ℝ¹` that satisfies
the hypotheses of the existence and penalty-approximation results together with condition (6);
the zero state of zero initial data, and its rejection for nonzero initial data; admissible and
inadmissible supplies; the active penalty; and an explicit solution of Problem (P), of every
penalized problem and of the adjoint system for a window whose floor starts after the horizon.
-/

@[expose] public section

open Real Set Filter MeasureTheory Metric
open Domains.Biology.CancerGenomics.DrugWindowConcentration
open Domains.Biology.CancerGenomics.DrugWindowTumorControl

namespace DomainsTest.Biology.CancerGenomics.DrugWindowTumorControl

/-- A model on the unit ball of `ℝ¹`: diffusion `k ≡ 1`, net growth rate `d(s) = 1/5 - s` with
threshold `s_m = 1/5`, elimination rate `M₀ = 1`, initial density `y₀` and horizon `T`. -/
noncomputable def ballModel (y₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℝ) : Model 1 where
  Ω := ball 0 1
  k := fun _ => 1
  d := fun s => 1 / 5 - s
  sThreshold := 1 / 5
  M₀ := 1
  y₀ := y₀
  T := T

/-- The window problem of `ballModel` with `λ = 1`, `s₊ = 4/5`, `s₋ = 2/5` and loading time
`t₀`. -/
noncomputable def ballProblem (y₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (T t₀ : ℝ) : Problem 1 :=
  { ballModel y₀ T with controlCost := 1, sPlus := 4 / 5, sMinus := 2 / 5, t₀ := t₀ }

instance : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

theorem ballModel_hypotheses {y₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hy₀ : MemLp y₀ 2 (volume.restrict (ball 0 1))) {T : ℝ} (hT : 0 < T) :
    (ballModel y₀ T).Hypotheses where
  isOpen_Ω := isOpen_ball
  isBounded_Ω := isBounded_ball
  measurable_k := measurable_const
  k_bounds := ⟨1, 1, one_pos, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  memLp_y₀ := hy₀
  growth_sign := fun s hs => by
    change s ≠ 1 / 5 at hs
    change (1 / 5 - s) * (s - 1 / 5) < 0
    have h := pow_pos (abs_pos.2 (sub_ne_zero.2 hs)) 2
    rw [sq_abs] at h
    nlinarith
  lipschitzOnWith_d := fun _ => ⟨1, (LipschitzWith.of_dist_le_mul fun x y => by
    change dist (1 / 5 - x) (1 / 5 - y) ≤ ((1 : NNReal) : ℝ) * dist x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show (1 : ℝ) / 5 - x - (1 / 5 - y) = -(x - y) by ring, abs_neg]).lipschitzOnWith⟩
  M₀_pos := one_pos
  T_pos := hT

theorem ballProblem_hypotheses {y₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hy₀ : MemLp y₀ 2 (volume.restrict (ball 0 1))) {T t₀ : ℝ} (hT : 0 < T) (ht₀ : 0 < t₀) :
    (ballProblem y₀ T t₀).Hypotheses :=
  { ballModel_hypotheses hy₀ hT with
    controlCost_pos := one_pos
    sMinus_pos := by norm_num [ballProblem]
    t₀_pos := ht₀ }

theorem drugConcentration_zero_supply (M₀ t : ℝ) : drugConcentration M₀ (fun _ => 0) t = 0 := by
  simp [drugConcentration_eq_integral]

/-! ### Non-vacuity of the hypotheses -/

/-- The nondegenerate instance `y₀ ≡ 1`, `T = 2`, `t₀ = 1` satisfies the hypotheses of the
existence and penalty-approximation results, condition (6), and the smoothness of `d` assumed by
the optimality system. -/
example : (ballProblem (fun _ => 1) 2 1).Hypotheses ∧
    (ballProblem (fun _ => 1) 2 1).WindowCompatible ∧
    ContDiff ℝ 1 (ballProblem (fun _ => 1) 2 1).d := by
  refine ⟨ballProblem_hypotheses (memLp_const 1) two_pos one_pos, ?_, ?_⟩
  · change (1 - exp (-1 * 2)) / (1 - exp (-1 * 1)) * (2 / 5) ≤ 4 / 5
    have he : exp (-1 * 2) = exp (-1 * 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
    have h1 : exp (-1 * 1) < 1 := exp_lt_one_iff.2 (by norm_num)
    have h0 := exp_pos (-1 * 1)
    rw [he]
    generalize exp (-1 * 1) = e at h1 h0 ⊢
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (1 - e)]
  · change ContDiff ℝ 1 fun s : ℝ => 1 / 5 - s
    fun_prop

/-! ### The state equation -/

/-- Zero initial density gives the zero state, for every supply. -/
example (u : ℝ → ℝ) (T : ℝ) :
    (ballModel (fun _ => 0) T).IsState u (fun _ _ => 0) (fun _ _ => 0) :=
  isWeakSolution_zero (Eventually.of_forall fun _ => rfl)

/-- The initial condition is enforced: with `y₀ ≡ 1` the zero pair is not a state. The test
function `φ(t, x) = a(t) b(x)`, with smooth bumps `a` near `t = 0` and `b` near `x = 0`, gives
`0` on the left of the weak form and `∫_Ω b > 0` on the right. -/
example (u : ℝ → ℝ) : ¬ (ballModel (fun _ => 1) 2).IsState u (fun _ _ => 0) (fun _ _ => 0) := by
  intro hs
  obtain ⟨-, hweak⟩ := hs
  let a : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : ∀ p : ℝ × EuclideanSpace ℝ (Fin 1),
      p ∉ closedBall (0 : ℝ) (1 / 2) ×ˢ closedBall 0 (1 / 2) → a p.1 * b p.2 = 0 := by
    intro p hp
    rw [mem_prod, not_and_or, mem_closedBall, mem_closedBall, not_le, not_le] at hp
    rcases hp with h | h
    · rw [a.zero_of_le_dist h.le, zero_mul]
    · rw [b.zero_of_le_dist h.le, mul_zero]
  have htest : IsTestFunction (Iio 2 ×ˢ ball 0 1) (fun t x => a t * b x) := by
    refine ⟨(a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd),
      HasCompactSupport.intro ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) hsupp,
      ?_⟩
    have hsub : Function.support (Function.uncurry fun t x => a t * b x) ⊆
        closedBall (0 : ℝ) (1 / 2) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
      intro p hp
      by_contra h
      exact hp (hsupp p h)
    refine (closure_minimal hsub (isClosed_closedBall.prod isClosed_closedBall)).trans
      (prod_mono (fun t ht => ?_) (closedBall_subset_ball (by norm_num : (1 : ℝ) / 2 < 1)))
    rw [mem_closedBall, Real.dist_eq, sub_zero] at ht
    exact mem_Iio.2 (by linarith [le_abs_self t])
  have h := hweak _ htest
  simp only [zero_mul, mul_zero, neg_zero, inner_zero_left, add_zero, sub_zero,
    integral_zero] at h
  have ha : a 0 = 1 := a.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have hb : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, b x = ∫ x, b x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => b.zero_of_le_dist (by
      rw [mem_ball, not_lt] at hx
      change (1 : ℝ) / 2 ≤ dist x 0
      linarith)
  have hpos := b.integral_pos (μ := volume)
  change (0 : ℝ) = ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, 1 * (a 0 * b x) at h
  simp only [one_mul, ha] at h
  rw [hb] at h
  linarith

/-! ### Admissible supplies and the penalty -/

/-- With zero initial density, the loading infusion with its zero state is admissible for
`T = 2`, `t₀ = 1`. -/
example : (ballProblem (fun _ => 0) 2 1).IsAdmissible (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => loadingRate 1 1 (2 / 5)) := by
  refine ⟨memLp_const _, isWeakSolution_zero (Eventually.of_forall fun _ => rfl), ?_⟩
  refine inWindow_loadingRate one_pos one_pos (by norm_num [ballProblem]) ?_
  change (1 - exp (-1 * 2)) / (1 - exp (-1 * 1)) * (2 / 5) ≤ 4 / 5
  have he : exp (-1 * 2) = exp (-1 * 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
  have h1 : exp (-1 * 1) < 1 := exp_lt_one_iff.2 (by norm_num)
  have h0 := exp_pos (-1 * 1)
  rw [he]
  generalize exp (-1 * 1) = e at h1 h0 ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (1 - e)]

/-- The window is enforced: the zero supply is inadmissible for `T = 2`, `t₀ = 1`, whatever the
state. -/
example (y : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :
    ¬ (ballProblem (fun _ => 0) 2 1).IsAdmissible y g (fun _ => 0) := by
  rintro ⟨-, -, -, hfloor⟩
  have h := hfloor (3 / 2) ⟨by norm_num [ballProblem], by norm_num [ballProblem, ballModel]⟩
  change (2 : ℝ) / 5 ≤ drugConcentration 1 (fun _ => 0) (3 / 2) at h
  rw [drugConcentration_zero_supply] at h
  norm_num at h

/-- The penalty is active: the zero supply and zero density pay `J_ε = ε⁻¹ · 4/25` for
`T = 2`, `t₀ = 1`, while their tracking cost is `0`. -/
example (ε : ℝ) :
    (ballProblem (fun _ => 0) 2 1).cost (fun _ _ => 0) (fun _ => 0) = 0 ∧
      (ballProblem (fun _ => 0) 2 1).penalizedCost ε (fun _ _ => 0) (fun _ => 0) =
        ε⁻¹ * (4 / 25) := by
  have hc : (ballProblem (fun _ => 0) 2 1).cost (fun _ _ => 0) (fun _ => 0) = 0 := by
    simp [Problem.cost]
  refine ⟨hc, ?_⟩
  rw [Problem.penalizedCost, hc, zero_add]
  congr 1
  change windowPenalty (4 / 5) (2 / 5) 1 2 (drugConcentration 1 fun _ => 0) = 4 / 25
  simp only [windowPenalty, drugConcentration_zero_supply, ceilingPenalty, floorPenalty,
    setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 2),
    Real.volume_real_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-! ### An explicit solution when the floor starts after the horizon -/

/-- With `y₀ ≡ 0`, `T = 1` and `t₀ = 2`, the floor never applies and the zero supply stays below
the ceiling. -/
theorem late_inWindow :
    InWindow (ballProblem (fun _ => 0) 1 2).sPlus (ballProblem (fun _ => 0) 1 2).sMinus
      (ballProblem (fun _ => 0) 1 2).t₀ (ballProblem (fun _ => 0) 1 2).T
      (drugConcentration (ballProblem (fun _ => 0) 1 2).M₀ fun _ => 0) := by
  refine ⟨fun t _ => ?_, fun t ht => ?_⟩
  · change drugConcentration 1 (fun _ => 0) t ≤ 4 / 5
    rw [drugConcentration_zero_supply]
    norm_num
  · change t ∈ Ioo (2 : ℝ) 1 at ht
    exact absurd (ht.1.trans ht.2) (by norm_num)

theorem late_admissible :
    (ballProblem (fun _ => 0) 1 2).IsAdmissible (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) :=
  ⟨memLp_const _, isWeakSolution_zero (Eventually.of_forall fun _ => rfl), late_inWindow⟩

theorem late_cost_zero :
    (ballProblem (fun _ => 0) 1 2).cost (fun _ _ => 0) (fun _ => 0) = 0 := by
  simp [Problem.cost]

/-- Condition (6) holds for this instance: `(1 - e^{-1}) / (1 - e^{-2}) · 2/5 ≤ 2/5 ≤ 4/5`. -/
theorem late_compatible : (ballProblem (fun _ => 0) 1 2).WindowCompatible := by
  change (1 - exp (-1 * 1)) / (1 - exp (-1 * 2)) * (2 / 5) ≤ 4 / 5
  have h12 : exp (-1 * 2) ≤ exp (-1 * 1) := exp_le_exp.2 (by norm_num)
  have h2 : exp (-1 * 2) < 1 := exp_lt_one_iff.2 (by norm_num)
  have hr : (1 - exp (-1 * 1)) / (1 - exp (-1 * 2)) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  have hr0 : 0 ≤ (1 - exp (-1 * 1)) / (1 - exp (-1 * 2)) :=
    div_nonneg (by linarith [exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) * 1 < 0)]) (by linarith)
  nlinarith

/-- The zero triple solves Problem (P) for this instance, which satisfies its hypotheses and (6). -/
example : (ballProblem (fun _ => 0) 1 2).Hypotheses ∧
    (ballProblem (fun _ => 0) 1 2).WindowCompatible ∧
    (ballProblem (fun _ => 0) 1 2).IsOptimal (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨ballProblem_hypotheses (memLp_const 0) one_pos two_pos, late_compatible,
    late_admissible, fun y' g' u' _ => ?_⟩
  rw [late_cost_zero]
  exact Problem.cost_nonneg _ (by norm_num [ballProblem]) _ _

/-- The zero triple also solves every penalized Problem (P_ε), `ε > 0`. -/
theorem late_isPenaltyOptimal {ε : ℝ} (hε : 0 < ε) :
    (ballProblem (fun _ => 0) 1 2).IsPenaltyOptimal ε (fun _ _ => 0) (fun _ _ => 0)
      (fun _ => 0) := by
  refine ⟨⟨memLp_const _, isWeakSolution_zero (Eventually.of_forall fun _ => rfl)⟩,
    fun y' g' u' _ _ => ?_⟩
  rw [Problem.penalizedCost_eq_cost _ late_inWindow, late_cost_zero]
  exact (Problem.cost_nonneg _ (by norm_num [ballProblem]) _ _).trans
    (Problem.cost_le_penalizedCost _ hε _ _)

/-- This instance satisfies, jointly, the hypotheses of every deferred statement: (i)–(ii), (6), a
continuously differentiable growth rate, and a family of solutions of (P_ε) for all `ε > 0`. -/
example : (ballProblem (fun _ => 0) 1 2).Hypotheses ∧
    (ballProblem (fun _ => 0) 1 2).WindowCompatible ∧
    ContDiff ℝ 1 (ballProblem (fun _ => 0) 1 2).d ∧
    ∀ ε, 0 < ε → (ballProblem (fun _ => 0) 1 2).IsPenaltyOptimal ε (fun _ _ => 0) (fun _ _ => 0)
      (fun _ => 0) := by
  refine ⟨ballProblem_hypotheses (memLp_const 0) one_pos two_pos, late_compatible, ?_,
    fun _ hε => late_isPenaltyOptimal hε⟩
  change ContDiff ℝ 1 fun s : ℝ => 1 / 5 - s
  fun_prop

theorem late_adjointRhs (ε τ : ℝ) (hτ : τ < 2) :
    (ballProblem (fun _ => 0) 1 2).adjointRhs ε (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0)
      (fun _ => 0) τ = 0 := by
  change deriv (fun s : ℝ => 1 / 5 - s) (drugConcentration 1 (fun _ => 0) τ) *
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, (0 : ℝ) * 0) - 1 * 0 -
      ε⁻¹ * penaltyGradient (4 / 5) (2 / 5) 2 (drugConcentration 1 (fun _ => 0) τ) τ = 0
  rw [drugConcentration_zero_supply]
  simp [penaltyGradient, not_le.2 hτ, show (0 : ℝ) ≤ 4 / 5 by norm_num]

/-- The zero triple is the adjoint state of the zero solution of (P_ε), and the optimal supply
is `λ⁻¹ p₂ = 0`. -/
example {ε : ℝ} :
    (ballProblem (fun _ => 0) 1 2).IsAdjointState ε (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ => 0) ∧
    (fun _ => (0 : ℝ)) =ᵐ[volume.restrict (Ioo 0 (ballProblem (fun _ => 0) 1 2).T)]
      fun t => (fun _ => (0 : ℝ)) t / (ballProblem (fun _ => 0) 1 2).controlCost := by
  refine ⟨⟨⟨(isWeakSolution_zero (k := fun _ => 1) (c := fun _ => 0) (T := 1)
      (Eventually.of_forall fun _ => rfl : (fun _ => (0 : ℝ)) =ᵐ[volume.restrict (ball
        (0 : EuclideanSpace ℝ (Fin 1)) 1)] 0)).1, fun φ _ => by simp⟩, ?_, fun t ht => ?_⟩,
      Eventually.of_forall fun _ => by simp⟩
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun τ hτ => ?_
    rw [late_adjointRhs ε τ (by
      change τ ∈ uIoc (0 : ℝ) 1 at hτ
      rw [uIoc_of_le zero_le_one] at hτ
      linarith [hτ.2])]
  · change (0 : ℝ) = ∫ τ in t..1, _
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => late_adjointRhs ε τ (by
      change t ∈ Icc (0 : ℝ) 1 at ht
      rw [uIcc_of_le ht.2] at hτ
      linarith [hτ.2]), intervalIntegral.integral_zero]

/-- The terminal condition `p₂(T) = 0` is enforced: `p₂ ≡ 1` is not an adjoint state. -/
example (ε : ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (h₁ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :
    ¬ (ballProblem (fun _ => 0) 1 2).IsAdjointState ε (fun _ _ => 0) (fun _ => 0) p₁ h₁
      (fun _ => 1) := by
  rintro ⟨-, -, h⟩
  have := h 1 ⟨zero_le_one, le_rfl⟩
  change (1 : ℝ) = ∫ τ in (1 : ℝ)..1, _ at this
  rw [intervalIntegral.integral_same] at this
  norm_num at this

/-- Inequality (8) for the zero solution of (P_ε) against the admissible zero triple: its window
penalty is at most `ε J(0, 0) = 0`. -/
example {ε : ℝ} (hε : 0 < ε) :
    windowPenalty (4 / 5) (2 / 5) 2 1 (drugConcentration 1 fun _ => 0) ≤ ε * 0 := by
  have h := (Problem.IsPenaltyOptimal.cost_le (P := ballProblem (fun _ => 0) 1 2)
    (by norm_num [ballProblem]) hε (late_isPenaltyOptimal hε) late_admissible).2
  rw [late_cost_zero] at h
  exact h

end DomainsTest.Biology.CancerGenomics.DrugWindowTumorControl
