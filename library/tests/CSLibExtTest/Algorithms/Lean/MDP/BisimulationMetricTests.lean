/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BisimulationMetric

/-!
# Tests for the bisimulation metric

The examples assume $c_R \ge 0$ and $0 \le c_T < 1$; the other hypotheses used are proved. The two
states `true` and `false` are absorbing.

* One action, rewards $1$ at `true` and $0$ at `false`: $d^*(\mathrm{true}, \mathrm{false}) =
  c_R/(1 - c_T)$, which is the bound $M_0 = c_R \Delta/(1 - c_T)$ with $\Delta = 1$.
* Two actions, rewards $1$ and $0$ at `true`, $1$ and $-1$ at `false`:
  $d^*(\mathrm{true}, \mathrm{false}) = c_R/(1 - c_T)$ again.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.MDP.BisimulationMetric

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.BisimulationMetric
open MathlibExt.Probability.FiniteTransport

/-- A process on `Bool` with absorbing states, reward `r` and actions `A`. -/
def absorbing {A : Type*} (r : Bool → A → ℝ) : MDP Bool A ℝ :=
  ⟨r, fun s _ s' => if s' = s then 1 else 0⟩

/-- Its transitions are stochastic. -/
theorem absorbing_stochastic {A : Type*} (r : Bool → A → ℝ) : (absorbing r).Stochastic :=
  ⟨fun _ _ _ => by simp only [absorbing]; split_ifs <;> norm_num,
    fun s _ => by cases s <;> simp [absorbing]⟩

/-- For an absorbing process on `Bool` with finite nonempty actions, real reward weight $c_R$,
$0 \le c_T < 1$ and largest weighted reward gap $c_R$, the fixed point is $0$ on the diagonal and
$c_R/(1-c_T)$ elsewhere. -/
theorem metric_absorbing {A : Type*} [Fintype A] [Nonempty A] (r : Bool → A → ℝ) {cR cT : ℝ}
    (hr : Finset.univ.sup' Finset.univ_nonempty (fun a => cR * |r true a - r false a|) = cR)
    (hcT0 : 0 ≤ cT) (hcT1 : cT < 1) (s t : Bool) :
    bisimulationMetric (absorbing r) (absorbing_stochastic r) cR hcT0 hcT1 s t =
      if s = t then 0 else cR / (1 - cT) := by
  have hc : (1 : ℝ) - cT ≠ 0 := by linarith
  set D : Bool → Bool → ℝ := fun s t => if s = t then 0 else cR / (1 - cT)
  have hem : ∀ s t a, earthmover D (transitionDist (absorbing_stochastic r) s a)
      (transitionDist (absorbing_stochastic r) t a) = D s t := fun s t a =>
    earthmover_dirac D _ _ s t (fun _ => rfl) (fun _ => rfl)
  refine congrFun (congrFun ((bisimulationMetric_unique _ cR hcT0 hcT1).2.1 D (funext fun s =>
    funext fun t => ?_)).symm s) t
  have key : ∀ (g : A → ℝ) (k : ℝ), Finset.univ.sup' Finset.univ_nonempty (fun a => g a + k) =
      Finset.univ.sup' Finset.univ_nonempty g + k := fun g k => by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ => by
      linarith [Finset.le_sup' g (Finset.mem_univ a)]) ?_
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [ha]
    exact Finset.le_sup' (fun a => g a + k) (Finset.mem_univ a)
  simp only [bisimulationStep, hem]
  cases s <;> cases t
  · simp [D]
  · simp only [D, Bool.false_eq_true, ite_false]
    rw [key (fun a => cR * |(absorbing r).reward false a - (absorbing r).reward true a|)]
    simp only [absorbing]
    simp_rw [abs_sub_comm (r false _)]
    rw [hr]; field_simp; ring
  · simp only [D, Bool.true_eq_false, ite_false]
    rw [key (fun a => cR * |(absorbing r).reward true a - (absorbing r).reward false a|)]
    simp only [absorbing]
    rw [hr]; field_simp; ring
  · simp [D]

/-- The rewards of the first example: one action, `1` at `true` and `0` at `false`. -/
def oneAction : Bool → Unit → ℝ := fun s _ => if s then 1 else 0

/-- The rewards of the second example: `1` for the action `true`, and `0` at `true` and `-1` at
`false` for the action `false`. -/
def twoActions : Bool → Bool → ℝ := fun s b => if b then 1 else if s then 0 else -1

/-- The largest weighted reward gap of the first example is `c_R`. -/
theorem sup_oneAction (cR : ℝ) : Finset.univ.sup' Finset.univ_nonempty
    (fun a => cR * |oneAction true a - oneAction false a|) = cR := by
  simp [oneAction]

/-- The largest weighted reward gap of the second example is `c_R` when `c_R ≥ 0`. -/
theorem sup_twoActions {cR : ℝ} (hcR : 0 ≤ cR) : Finset.univ.sup' Finset.univ_nonempty
    (fun a => cR * |twoActions true a - twoActions false a|) = cR :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by cases b <;> norm_num [twoActions, hcR])
    (le_trans (by norm_num [twoActions]) (Finset.le_sup' _ (Finset.mem_univ false)))

end CSLibExtTest.Algorithms.Lean.MDP.BisimulationMetric

namespace CSLibExtTest.Algorithms.Lean.MDP.BisimulationMetric

open Cslib.Algorithms.Lean.MarkovDecision.BisimulationMetric MathlibExt.Probability.FiniteTransport

-- Test section: in the first example the metric attains the bound `M_0` with `Δ = 1`.
example {cR cT : ℝ} (hcR : 0 ≤ cR) (hcT0 : 0 ≤ cT) (hcT1 : cT < 1) :
    bisimulationMetric (absorbing oneAction) (absorbing_stochastic _) cR hcT0 hcT1 true false =
      cR * 1 / (1 - cT) ∧
    bisimulationMetric (absorbing oneAction) (absorbing_stochastic _) cR hcT0 hcT1 true false ≤
      cR * 1 / (1 - cT) := by
  have h := (bisimulationMetric_isBoundedPseudometric (absorbing_stochastic oneAction) hcR hcT0
    hcT1 (Δ := 1) fun s t a => by cases s <;> cases t <;> norm_num [absorbing, oneAction]).1.1
      true false
  rw [metric_absorbing _ (sup_oneAction cR) hcT0 hcT1] at h ⊢
  simp only [Bool.true_eq_false, ite_false, mul_one] at h ⊢
  exact ⟨trivial, h.2⟩

-- Test section: in the second example the metric is `c_R / (1 - c_T)` too.
example {cR cT : ℝ} (hcR : 0 ≤ cR) (hcT0 : 0 ≤ cT) (hcT1 : cT < 1) :
    bisimulationMetric (absorbing twoActions) (absorbing_stochastic _) cR hcT0 hcT1 true false =
      cR / (1 - cT) := by
  rw [metric_absorbing _ (sup_twoActions hcR) hcT0 hcT1]
  simp

-- Test section: the dual form of the earthmover value for the discrete metric on `Bool` and the
-- point masses at `true` and `false`: the supremum of the gaps of expectations is `1`.
example : (⨆ f : {f : Bool → ℝ // ∀ x y, |f x - f y| ≤ if x = y then 0 else 1},
    (∑ x, (if x = true then (1 : ℝ) else 0) * f.1 x -
      ∑ x, (if x = false then (1 : ℝ) else 0) * f.1 x)) = 1 := by
  have hp : IsDist fun x : Bool => if x = true then (1 : ℝ) else 0 :=
    ⟨fun x => by cases x <;> norm_num, by simp⟩
  have hq : IsDist fun x : Bool => if x = false then (1 : ℝ) else 0 :=
    ⟨fun x => by cases x <;> norm_num, by simp⟩
  have h := earthmover_eq_iSup_lipschitz (d := fun x y : Bool => if x = y then (0 : ℝ) else 1)
    (fun x => by simp) (fun x y => by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z => by cases x <;> cases y <;> cases z <;> norm_num) ⟨_, hp⟩ ⟨_, hq⟩
  rw [earthmover_dirac _ _ _ true false (fun _ => rfl) (fun _ => rfl)] at h
  simpa using h.symm

end CSLibExtTest.Algorithms.Lean.MDP.BisimulationMetric
