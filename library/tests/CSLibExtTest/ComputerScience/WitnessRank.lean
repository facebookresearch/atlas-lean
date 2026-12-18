/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.WitnessRank

/-!
# Witness-rank characterization tests

Three-stage corollaries with positive scale and factorization bound, contextual-decision-process
models, and optimal measurable policies, on a measurable context space with a finite nonempty
action space and measurable singletons.

## Main results

The examples exercise zero-dimensional admissibility, positive finite rank and padding to three
columns, finite minimum attainment under Bellman domination, infinite rank for empty tests on a
nonempty model class, infinite minimum attainment at a small positive bound, and a maximum over
three distinct stages. They use
`Cslib.Algorithms.Lean.MarkovDecision.WitnessRank.witnessRank_characterization`.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford,
*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements
 over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933;
https://arxiv.org/abs/1811.08540v3, Sections 2.1–2.2, Definition 3, Eqs. (2)–(4),
Assumption 2 and Definition 5.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.WitnessRank

open Cslib.Algorithms.Lean.MarkovDecision.WitnessRank
open scoped Matrix

example {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (level : X → Fin 4) (Mstar : Model X A) (pol : Model X A → X → A)
    (models : Finset (Model X A)) (tests : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ)
    (hcdpStar : IsContextualDecisionProcess level Mstar)
    (hcdp : ∀ M ∈ models, IsContextualDecisionProcess level M)
    (hpol : ∀ M ∈ models, IsOptimalPolicy level M (pol M))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (h : Fin 3) :
    witnessRank level Mstar pol models tests κ β h = 0 ↔
      (0 : Matrix models models ℝ) ∈
        witnessMatrices level Mstar pol models tests κ h := by
  have hs := witnessRank_characterization (by decide) level Mstar pol models
    tests κ β hcdpStar hcdp hpol hκ0 hκ1 hβ
  constructor
  · intro hr
    obtain ⟨U, V, hmem, -⟩ := ((hs.1 h).1 0).mp hr.le
    have hz : U * Vᵀ = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    simpa only [hz] using hmem
  · intro hmem
    refine le_antisymm (((hs.1 h).1 0).mpr ⟨0, 0, ?_, ?_⟩) zero_le
    · simpa using hmem
    · intro i j
      change ‖WithLp.toLp 2 (0 : Fin 0 → ℝ)‖ * ‖WithLp.toLp 2 (0 : Fin 0 → ℝ)‖ ≤ β
      simpa only [WithLp.toLp_zero, norm_zero, zero_mul] using hβ.le

example {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (level : X → Fin 4) (Mstar : Model X A) (pol : Model X A → X → A)
    (models : Finset (Model X A)) (tests : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ)
    (hcdpStar : IsContextualDecisionProcess level Mstar)
    (hcdp : ∀ M ∈ models, IsContextualDecisionProcess level M)
    (hpol : ∀ M ∈ models, IsOptimalPolicy level M (pol M))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (h : Fin 3)
    (U V : Matrix models (Fin 1) ℝ)
    (hmem : U * Vᵀ ∈ witnessMatrices level Mstar pol models tests κ h)
    (hUV : ∀ i j, ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V j)‖ ≤ β)
    (hdom : IsBellmanDominated level Mstar pol models tests)
    (hpos : ∃ i j : models,
      0 < κ * averageBellmanError level Mstar (pol i) (pol j) j h) :
    witnessRank level Mstar pol models tests κ β h = 1 ∧
      (∃ U' V' : Matrix models (Fin 3) ℝ,
        U' * V'ᵀ ∈ witnessMatrices level Mstar pol models tests κ h ∧
          ∀ i j, ‖WithLp.toLp 2 (U' i)‖ * ‖WithLp.toLp 2 (V' j)‖ ≤ β) ∧
      ∃ B ∈ witnessMatrices level Mstar pol models tests κ h,
        B.boundedFactorizationRank β = 1 := by
  have hs := witnessRank_characterization (by decide) level Mstar pol models
    tests κ β hcdpStar hcdp hpol hκ0 hκ1 hβ
  have hle := ((hs.1 h).1 1).mpr ⟨U, V, hmem, hUV⟩
  have hn : witnessRank level Mstar pol models tests κ β h ≠ 0 := by
    intro hz
    obtain ⟨U0, V0, hzero, -⟩ := ((hs.1 h).1 0).mp hz.le
    obtain ⟨i, j, hij⟩ := hpos
    exact hij.not_ge (by simpa [Matrix.mul_apply] using (hzero i j).1)
  have heq : witnessRank level Mstar pol models tests κ β h = 1 := by
    exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hn)
  refine ⟨heq, ((hs.1 h).1 3).mp ?_, ?_⟩
  · rw [heq]
    norm_num
  · obtain ⟨-, B, hB, hr⟩ := (hs.1 h).2.2 hdom
    exact ⟨B, hB, hr.trans heq⟩

example {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (level : X → Fin 4) (Mstar : Model X A) (pol : Model X A → X → A)
    (models : Finset (Model X A)) (tests : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ)
    (hcdpStar : IsContextualDecisionProcess level Mstar)
    (hcdp : ∀ M ∈ models, IsContextualDecisionProcess level M)
    (hpol : ∀ M ∈ models, IsOptimalPolicy level M (pol M))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β)
    (hne : models.Nonempty) (hF : tests = ∅) (h : Fin 3) :
    witnessRank level Mstar pol models tests κ β h = ⊤ := by
  have hs := witnessRank_characterization (by decide) level Mstar pol models
    tests κ β hcdpStar hcdp hpol hκ0 hκ1 hβ
  classical
  apply ((hs.1 h).2.1).mpr
  rintro ⟨k, U, V, hmem, -⟩
  obtain ⟨M, hM⟩ := hne
  have hu := (hmem ⟨M, hM⟩ ⟨M, hM⟩).2
  simp only [witnessedMisfit, hF, Set.mem_empty_iff_false, iSup_false, iSup_bot,
    le_bot_iff, EReal.coe_ne_bot] at hu

example {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (level : X → Fin 4) (Mstar : Model X A) (pol : Model X A → X → A)
    (models : Finset (Model X A)) (tests : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ)
    (hcdpStar : IsContextualDecisionProcess level Mstar)
    (hcdp : ∀ M ∈ models, IsContextualDecisionProcess level M)
    (hpol : ∀ M ∈ models, IsOptimalPolicy level M (pol M))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (h : Fin 3)
    (hdom : IsBellmanDominated level Mstar pol models tests)
    (hpos : ∃ i j : models,
      β < κ * averageBellmanError level Mstar (pol i) (pol j) j h) :
    witnessRank level Mstar pol models tests κ β h = ⊤ ∧
      ∃ B ∈ witnessMatrices level Mstar pol models tests κ h,
        B.boundedFactorizationRank β = ⊤ := by
  have hs := witnessRank_characterization (by decide) level Mstar pol models
    tests κ β hcdpStar hcdp hpol hκ0 hκ1 hβ
  obtain ⟨-, B, hB, hr⟩ := (hs.1 h).2.2 hdom
  obtain ⟨i, j, hij⟩ := hpos
  have ht : B.boundedFactorizationRank β = ⊤ :=
    Matrix.boundedFactorizationRank_eq_top_of_lt_abs
      (hij.trans_le ((hB i j).1.trans (le_abs_self _)))
  exact ⟨hr ▸ ht, B, hB, ht⟩

example {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (level : X → Fin 4) (Mstar : Model X A) (pol : Model X A → X → A)
    (models : Finset (Model X A)) (tests : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ)
    (hcdpStar : IsContextualDecisionProcess level Mstar)
    (hcdp : ∀ M ∈ models, IsContextualDecisionProcess level M)
    (hpol : ∀ M ∈ models, IsOptimalPolicy level M (pol M))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β)
    (h0 : witnessRank level Mstar pol models tests κ β 0 ≤ 1)
    (h1 : witnessRank level Mstar pol models tests κ β 1 = 2)
    (h2 : witnessRank level Mstar pol models tests κ β 2 ≤ 2) :
    maxWitnessRank level Mstar pol models tests κ β = 2 ∧
      ∃ h : Fin 3, maxWitnessRank level Mstar pol models tests κ β =
        witnessRank level Mstar pol models tests κ β h := by
  have hs := witnessRank_characterization (by decide) level Mstar pol models
    tests κ β hcdpStar hcdp hpol hκ0 hκ1 hβ
  refine ⟨?_, hs.2.2⟩
  rw [hs.2.1]
  refine le_antisymm (iSup_le fun h => ?_) ?_
  · fin_cases h
    · exact h0.trans (by norm_num)
    · exact h1.le
    · exact h2
  · exact h1 ▸ le_iSup (fun h : Fin 3 =>
      witnessRank level Mstar pol models tests κ β h) 1

end CSLibExtTest.ComputerScience.WitnessRank

end
