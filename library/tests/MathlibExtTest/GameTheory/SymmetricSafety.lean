/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SymmetricSafety
import Mathlib.Tactic

open Convexity Set MathlibExt.GameTheory
open LemkeHowsonWanted TwoByTwo SymmetricSafety

namespace MathlibExtTest.GameTheory.SymmetricSafety

private noncomputable def mix (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) := firstProbEquiv.symm ⟨q, hq⟩
private theorem weights (q : ℝ) (hq) :
    (mix q hq).weights 0 = q ∧ (mix q hq).weights 1 = 1 - q := by
  have h : (mix q hq).weights 0 = q := by simp [mix]
  exact ⟨h, by linarith [(mix q hq).total_fin_two]⟩

-- Both lines cross: a third is safe, a half is Nash, and every opponent gives the safe mix three.
example : let s := mix (1 / 3) (by constructor <;> norm_num)
    let n := mix (1 / 2) (by constructor <;> norm_num)
    (∀ z, bilinPayoff (table 5 1 2 4) s z = 3) ∧
    (¬ IsBimatrixNash (table 5 1 2 4) (Function.swap (table 5 1 2 4)) s s) ∧
    IsBimatrixNash (table 5 1 2 4) (Function.swap (table 5 1 2 4)) n n := by
  intro s n
  have H := (crossing_comparison 5 1 2 4 (by norm_num) (by norm_num)).2.2.2.2 s n
    (by norm_num [s, mix]) (by norm_num [n, mix])
  exact ⟨fun z => by rw [(H.2.2 z).1]; norm_num, mt H.2.1.mp (by norm_num), H.1⟩

-- Without both crossings a safety pair can itself be Nash and pay less than an interior equilibrium.
private noncomputable def pureB := mix 0 (by constructor <;> norm_num)
private noncomputable def half := mix (1 / 2) (by constructor <;> norm_num)

example : let A := table 4 0 3 1
    (∀ x : StdSimplex ℝ (Fin 2), (∀ y, level 4 0 3 1 ≤ bilinPayoff A x y) ↔ x.weights 0 = 0) ∧
    IsBimatrixNash A (Function.swap A) pureB pureB ∧ IsBimatrixNash A (Function.swap A) half half ∧
    bilinPayoff A pureB pureB = 1 ∧ bilinPayoff A half half = 2 := by
  intro A; have hz := weights 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have hh := weights (1 / 2) (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  change pureB.weights 0 = _ ∧ pureB.weights 1 = _ at hz
  change half.weights 0 = _ ∧ half.weights 1 = _ at hh
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_⟩
  · rw [(safety_solution 4 0 3 1).2 x]; have hp : 0 ≤ x.weights 0 := x.nonneg 0
    norm_num [level]; constructor <;> intro h <;> grind
  · rw [TwoByTwo.isBimatrixNash_iff]; norm_num [A, rowGap, colGap, table, Function.swap, hz.1]
  · rw [TwoByTwo.isBimatrixNash_iff]; norm_num [A, rowGap, colGap, table, Function.swap, hh.1]
  · norm_num [A, bilinPayoff, table, Fin.sum_univ_two, hz.1, hz.2]
  · norm_num [A, bilinPayoff, table, Fin.sum_univ_two, hh.1, hh.2]

-- Parallel but distinct columns: every pair is Nash, and no lottery equalizes one's return.
example (x y : StdSimplex ℝ (Fin 2)) : IsBimatrixNash (table 2 0 2 0)
    (Function.swap (table 2 0 2 0)) x y ∧
    ¬ (∀ u v, bilinPayoff (table 2 0 2 0) x u = bilinPayoff (table 2 0 2 0) x v) := by
  rw [TwoByTwo.isBimatrixNash_iff, equalizer_iff]; norm_num [rowGap, colGap, table, Function.swap]

-- A feasible interior equalizer need not maximize security when the Nash crossing is absent.
example : level 3 4 1 0 = 3 ∧ ¬ ∃ x : StdSimplex ℝ (Fin 2),
    (∀ y z, bilinPayoff (table 3 4 1 0) x y = bilinPayoff (table 3 4 1 0) x z) ∧
    ∀ y, level 3 4 1 0 ≤ bilinPayoff (table 3 4 1 0) x y := by
  rw [(existence_tests 3 4 1 0).1]; norm_num [level]

#print axioms MathlibExt.GameTheory.SymmetricSafety.crossing_comparison
#print axioms MathlibExt.GameTheory.SymmetricSafety.safety_solution
#print axioms MathlibExt.GameTheory.SymmetricSafety.existence_tests

end MathlibExtTest.GameTheory.SymmetricSafety
