/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.IndustryDynamics

open Economics.IndustryDynamics MeasureTheory Set ProbabilityTheory

noncomputable section

-- A uniform shock and a transition with a single incumbent state realize the primitives.
example : Nonempty (Model 2 1) := by
  let f := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have law : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      volume.restrict (Icc (0 : ℝ) 1) := by
    rw [← withDensity_indicator_one measurableSet_Icc]
    congr 1
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [f, hx]
  let d : Shock := {
    interval := Icc 0 1
    connected := inferInstance
    nonempty := by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one
    density := f
    measurable := measurable_const.indicator measurableSet_Icc
    nonneg := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
    positive := fun x hx ↦ by simp [f, interior_subset hx]
    outside := fun x hx ↦ indicator_of_notMem hx _
    normalized := by rw [law]; exact ⟨by simp [Real.volume_Icc]⟩
    finiteMean := by rw [law]; exact continuous_id.integrableOn_Icc }
  refine ⟨{ scrap := d, setup := d, discount := 1 / 2, incumbentCap := 2, entryCap := 0,
            profit := fun _ _ _ ↦ 1,
            transition := fun _ χ _ ↦ Convexity.StdSimplex.single
              (fun j ↦ if χ j then 0 else Fin.last 1),
            active := ?_ }⟩
  intro ω χ x ω' h i
  simp [Finsupp.single_apply] at h
  subst ω'
  cases he : χ i <;> simp [he, Fin.last]

variable {N M : ℕ} (G : Model N M) (i : Fin N) (ω : State N M) (u : ∀ j, G.Action ω j)
  (V : State N M → ℝ)

example : IsProbabilityMeasure G.privateDraws := by unfold Model.privateDraws; infer_instance

-- A constant future payoff survives both the joint transition and the rivals' lottery.
example (v : ℝ) : G.continuation i ω u (fun _ ↦ v) = v := by
  simp [Model.continuation, ← Finset.sum_mul, integral_const]

-- Exit still earns current profit. Staying out earns nothing.
example (hp : (u i).1 = 0) (h : ω i ≠ Fin.last M) :
    G.localIncome i ω u V = G.profit i ω h + G.scrap.mean := by
  simp [Model.localIncome, hp, h]

example (hp : (u i).1 = 0) (h : ω i = Fin.last M) : G.localIncome i ω u V = 0 := by
  simp [Model.localIncome, hp, h]

-- Investment and continuation enter both pure participation payoffs, but setup only one.
example (hp : (u i).1 = 1) (h : ω i ≠ Fin.last M) :
    G.localIncome i ω u V = G.profit i ω h - (u i).2.val + G.discount * G.continuation i ω u V := by
  simp [Model.localIncome, hp, h, sub_eq_add_neg, add_assoc]

example (hp : (u i).1 = 1) (h : ω i = Fin.last M) :
    G.localIncome i ω u V = -G.setup.mean - (u i).2.val + G.discount * G.continuation i ω u V := by
  simp [Model.localIncome, hp, h]

-- On the interior, the scrap term is the upper tail at the ordinary quantile.
example (d : Shock) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    d.adjustment true p = ∫ x in Ioi (cdfQuantile d.law p), x - d.mean ∂d.law :=
  d.adjustment_eq (((d.cutoff_quantile hp).2 _).mpr rfl) true

-- Any feasible deviation at any state is bounded by the prescribed local income.
example (W : Fin N → State N M → ℝ) (s : ∀ j, G.Strategy j)
    (h : G.IsStationaryMarkovPerfect W s) (b : G.Action ω i) :
    G.localIncome i ω (Function.update (fun j ↦ s j ω) i b) (W i) ≤
      G.localIncome i ω (fun j ↦ s j ω) (W i) := by
  rw [(h i ω).2]
  exact (h i ω).1.1 (mem_range_self b)
