/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.FiniteStateGraphonGameExistsIsForwardBackwardSolution
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Equilibrium for a two-state graphon game

The test uses positive transition rates, a nonzero graphon and a control that depends on
the aggregate. It checks the probability-vector flow, state dynamics and Nash conclusion.
-/

open Set Matrix MeasureTheory ProbabilityTheory
open Domains.Biology.Epidemiology.FiniteStateGraphonGame
open WantedExt.Biology.Epidemiology.FiniteStateGraphonGameWanted

namespace DomainsTest.Biology.Epidemiology.FiniteStateGraphonGameExistsIsForwardBackwardSolution

private noncomputable def cap (z : ℝ) : ℝ := max 0 (min 1 z)

private theorem cap_mem (z : ℝ) : cap z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem cap_eq {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : cap z = z := by
  rw [cap, min_eq_right hz.2, max_eq_right hz.1]

private theorem cap_lip : LipschitzWith 1 cap :=
  (LipschitzWith.id.const_min 1).const_max 0

private def rates (i j : Fin 2) : ℝ := if i = j then -1 else 1

private def start (i : Fin 2) : ℝ := if i = 0 then 1 else 0

private noncomputable def game : Model (Fin 2) where
  T := 1
  A := Icc 0 1
  w := fun _ _ => 1/2
  q := fun _ i j _ _ => rates i j
  K := fun a _ => (a+1)/2
  f := fun _ _ _ z a => |cap a - cap z|
  g := fun _ i _ => start i
  p₀ := fun _ => start

private noncomputable def selectControl (_x _t : ℝ) (_i : Fin 2) (z : ℝ)
    (_h : Fin 2 → ℝ) : ℝ :=
  cap z

private theorem selectControl_minimizes : game.IsHamiltonianMinimizer selectControl := by
  intro x t e z h
  refine ⟨cap_mem z, fun a _ => ?_⟩
  change (∑ i, rates e i * h i) + |cap (cap z) - cap z| ≤
    (∑ i, rates e i * h i) + |cap a - cap z|
  rw [cap_eq (cap_mem z), sub_self, abs_zero]
  exact add_le_add le_rfl (abs_nonneg _)

example : ∃ (u p : ℝ → ℝ → Fin 2 → ℝ) (Z : ℝ → ℝ → ℝ),
    game.IsForwardBackwardSolution selectControl u p Z ∧
    game.IsNashEquilibrium (fun x => feedback selectControl x (Z x) (u x)) p ∧
    (∀ x ∈ Icc (0 : ℝ) 1, p x 0 = start) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, p x t 0 + p x t 1 = 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => p x s 0) (p x t 1 - p x t 0) t) := by
  have hrate (x a z : ℝ) (_ha : a ∈ game.A) : IsRateMatrix (game.rateMatrix x a z) := by
    refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
    · change 0 ≤ rates i j
      simp [rates, hij]
    · change ∑ j, rates i j = 0
      fin_cases i <;> norm_num [rates, Fin.sum_univ_two]
  have hq (x : ℝ) (i j : Fin 2) (a z : ℝ) (_ha : a ∈ game.A) :
      |game.q x i j a z| ≤ 1 := by
    change |rates i j| ≤ 1
    by_cases hij : i = j <;> simp [rates, hij]
  have hKL (a : ℝ) (_ha : a ∈ game.A) (b : ℝ) (_hb : b ∈ game.A) (i : Fin 2) :
      |game.K a i - game.K b i| ≤ 1 * |a - b| := by
    change |(a+1)/2 - (b+1)/2| ≤ 1 * |a-b|
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div]
    norm_num
  have hKb (a : ℝ) (ha : a ∈ game.A) (i : Fin 2) : |game.K a i| ≤ 1 := by
    have ha' : a ∈ Icc (0 : ℝ) 1 := ha
    change |(a+1)/2| ≤ 1
    rw [abs_le]
    constructor <;> linarith [ha'.1, ha'.2]
  have hfb (x t : ℝ) (i : Fin 2) (z a : ℝ) : |game.f x t i z a| ≤ 1 := by
    change |(|cap a - cap z|)| ≤ 1
    rw [abs_abs, abs_le]
    constructor <;> linarith [(cap_mem a).1, (cap_mem a).2, (cap_mem z).1, (cap_mem z).2]
  have hgb (x : ℝ) (i : Fin 2) (z : ℝ) : |game.g x i z| ≤ 1 := by
    change |start i| ≤ 1
    by_cases h : i = 0 <;> simp [start, h]
  have hp₀ (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) :
      (∀ i, 0 ≤ game.p₀ x i) ∧ ∑ i, game.p₀ x i = 1 := by
    change (∀ i, 0 ≤ start i) ∧ ∑ i, start i = 1
    refine ⟨fun i => ?_, by norm_num [start, Fin.sum_univ_two]⟩
    by_cases h : i = 0 <;> simp [start, h]
  have hsmall :
      √(∫ r in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, game.w r.1 r.2 ^ 2) * 1 * 1 < 1 := by
    have hvol : volume.real (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      simp
    simp only [game, setIntegral_const, hvol, one_smul, mul_one]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hfc (x : ℝ) (i : Fin 2) :
      Continuous fun r : ℝ × ℝ × ℝ => game.f x r.1 i r.2.1 r.2.2 :=
    ((cap_lip.continuous.comp continuous_snd.snd).sub
      (cap_lip.continuous.comp continuous_snd.fst)).abs
  have hfm (i : Fin 2) :
      Measurable fun r : ℝ × ℝ × ℝ × ℝ => game.f r.1 r.2.1 i r.2.2.1 r.2.2.2 :=
    (((cap_lip.continuous.comp continuous_snd.snd.snd).sub
      (cap_lip.continuous.comp continuous_snd.snd.fst)).abs).measurable
  obtain ⟨u, p, Z, hs, hprob, _, _, _, hNash⟩ := exists_isForwardBackwardSolution game
    (by norm_num [game]) (a₀ := 0) (a₁ := 1) zero_le_one rfl
    ⟨measurable_const, fun _ _ => rfl, fun _ _ => by norm_num [game, Set.mem_Icc]⟩
    hrate (qmax := 1) (Cq := 0) hq (by intros; simp [game])
    (fun _ _ _ => continuous_const) (fun _ _ => measurable_const)
    (LK := 1) (CK := 1) hKL hKb (F := 1) (G := 1) hfb hgb hfc
    (fun _ _ => continuous_const) hfm (fun _ => measurable_const) hp₀
    (fun _ => measurable_const) selectControl_minimizes
    (fun _ _ => cap_lip.continuous.comp continuous_snd.fst)
    (fun _ => cap_lip.continuous.measurable.comp measurable_snd.snd.fst)
    (L := 1) (fun _ _ _ z z' _ _ _ _ => by
      simpa only [selectControl, Real.dist_eq, NNReal.coe_one] using cap_lip.dist_le_mul z z')
    hsmall
  refine ⟨u, p, Z, hs, hNash, fun x hx => (hs x hx).2.2.1, ?_, ?_⟩
  · intro x hx t ht
    simpa only [Fin.sum_univ_two] using (hprob x hx t ht).2
  · intro x hx t ht
    have h := hasDerivAt_pi.mp ((hs x hx).2.1.2 t ht) (0 : Fin 2)
    simpa [Model.controlledRates, game, vecMul, dotProduct, Fin.sum_univ_two, rates, sub_eq_add_neg,
      add_comm] using h

end DomainsTest.Biology.Epidemiology.FiniteStateGraphonGameExistsIsForwardBackwardSolution
