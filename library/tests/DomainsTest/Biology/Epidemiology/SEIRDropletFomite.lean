/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEIRDropletFomite
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for SEIR with droplet and fomite inoculum pools

Uses positive durations, positive shedding, and both uptake routes.
The mask tests include increased fomite uptake and unequal shedding factors.

Source: R. O. J. H. Stutt, R. Retkute, M. Bradley, C. A. Gilligan and J. Colvin,
"A modelling framework to assess the likely effectiveness of facemasks in combination
with 'lock-down' in managing the COVID-19 pandemic", Proceedings of the Royal Society A
(2020), Section 2(b) and Table 1, https://doi.org/10.1098/rspa.2020.0376.
-/

namespace DomainsTest.Biology.SEIRDropletFomite

open WantedExt.Biology.SEIRDropletFomiteWanted MeasureTheory

private def p : Parameters := ⟨1, 2, 3, 4, 5, 1, 2, 3, 4, 100⟩

private theorem admissible : Admissible p := by
  constructor <;> norm_num [p]

example : sheddingPerCase p = 8 ∧ dropletFraction p = 3 / 8 := by
  norm_num [sheddingPerCase, dropletFraction, p]

example : reproductionNumber p 1 1 1 1 = 25600 := by
  rw [(reproductionNumber_eq p admissible).2.1]
  norm_num [p, sheddingPerCase]

example : reproductionNumber p (1 / 2) (1 / 3) (1 / 4) 2 = 12900 := by
  rw [(reproductionNumber_eq p admissible).2.2.2.1
    (1 / 2) (1 / 3) (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [p]

example : reproductionNumber p (1 / 2) (1 / 2) (1 / 2) (1 / 2) = 6400 := by
  rw [(reproductionNumber_eq p admissible).2.2.2.2.1 (1 / 2) (by norm_num)]
  rw [(reproductionNumber_eq p admissible).2.1]
  norm_num [p, sheddingPerCase]

example : HasFDerivAt (infectedField p (1 / 2) (1 / 3) (1 / 4) 2)
    (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (newInfectionMatrix p (1 / 4) 2 - transitionMatrix p (1 / 2) (1 / 3))))
    0 :=
  (reproductionNumber_eq p admissible).1 (1 / 2) (1 / 3) (1 / 4) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def L : (Fin 5 → ℝ) →L[ℝ] Fin 5 → ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (-transitionMatrix p 1 1))

private noncomputable def history (t : ℝ) : Fin 5 → ℝ :=
  NormedSpace.exp (t • L) ![1, 0, 0, 0, 0]

private theorem introduced : IsIntroducedCase p history := by
  constructor
  · simp [history]
  · intro t _ i
    have h := (ContinuousLinearMap.apply ℝ (Fin 5 → ℝ) (![1, 0, 0, 0, 0] : Fin 5 → ℝ)).hasFDerivAt
      |>.comp_hasDerivAt t (hasDerivAt_exp_smul_const' L t)
    have hd : HasDerivAt history (L (history t)) t := by
      convert h using 1
      · funext s
        rfl
      · simp [history, mul_apply_eq_comp]
    convert (hasDerivAt_pi.mp hd) i using 1
    fin_cases i <;>
      simp only [infectedField, vectorField, mul_zero, Fin.isValue, Matrix.cons_val,
        zero_mul, add_zero, neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_sub, mul_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, L, transitionMatrix,
        one_div, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty, neg_neg,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_succ,
        neg_mul, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Fin.reduceSucc, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_const_zero,
        neg_inj, zero_add, Finset.sum_neg_distrib, Finset.sum_singleton] <;> ring

example : (∀ i, IntegrableOn (fun t => history t i) (Set.Ici (0 : ℝ))) ∧
    (∫ t in Set.Ici (0 : ℝ), p.βA * history t 1 + p.βS * history t 2) = 8 ∧
    (∫ t in Set.Ici (0 : ℝ), history t 3 / p.τD) = 8 ∧
    (∫ t in Set.Ici (0 : ℝ), history t 4 / p.τF) = 8 ∧
    (∫ t in Set.Ici (0 : ℝ), history t 3) = 32 ∧
    (∫ t in Set.Ici (0 : ℝ), history t 4) = 40 := by
  obtain ⟨hi, hs, hd, hf, hdi, hfi⟩ :=
    (reproductionNumber_eq p admissible).2.2.1 history introduced
  norm_num [p, sheddingPerCase] at hs hd hf hdi hfi
  exact ⟨hi, by simpa [p] using hs, by simpa [p] using hd,
    by simpa [p] using hf, hdi, hfi⟩

example : p.βD = (3 / 8 : ℝ) * reproductionNumber p 1 1 1 1 /
      (sheddingPerCase p * p.N * p.τD) ∧
    p.βF = (1 - (3 / 8 : ℝ)) * reproductionNumber p 1 1 1 1 /
      (sheddingPerCase p * p.N * p.τF) ∧
    p.βD / p.βF = (3 / 8 : ℝ) / (1 - (3 / 8 : ℝ)) * (p.τF / p.τD) := by
  obtain ⟨hd, hf, hr, _⟩ := (reproductionNumber_eq p admissible).2.2.2.2.2 (3 / 8)
    (by norm_num [dropletFraction, p]) (by norm_num) (by norm_num)
    (by norm_num [sheddingPerCase, p])
  exact ⟨hd, hf, hr⟩

example : reproductionNumber p (1 / 2) (1 / 2) (1 / 4) 2 = 17200 := by
  obtain ⟨_, _, _, hm⟩ := (reproductionNumber_eq p admissible).2.2.2.2.2 (3 / 8)
    (by norm_num [dropletFraction, p]) (by norm_num) (by norm_num)
    (by norm_num [sheddingPerCase, p])
  rw [hm (1 / 2) (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num),
    (reproductionNumber_eq p admissible).2.1]
  norm_num [p, sheddingPerCase]

end DomainsTest.Biology.SEIRDropletFomite
