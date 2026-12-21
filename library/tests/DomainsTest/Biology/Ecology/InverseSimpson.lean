/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.InverseSimpson
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Convexity
open Domains.Biology.Ecology.InverseSimpson
open scoped BigOperators

namespace DomainsTest.Biology.Ecology.InverseSimpson

private noncomputable def community (p : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg i := by simpa using hn i
  total := by simpa [Finsupp.sum_fintype] using ht

private noncomputable def pure : StdSimplex ℝ (Fin 3) := StdSimplex.single 0

private noncomputable def balanced : StdSimplex ℝ (Fin 3) :=
  community ![1 / 2, 1 / 2, 0] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

private noncomputable def skewed : StdSimplex ℝ (Fin 3) :=
  community ![3 / 4, 1 / 4, 0] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

private noncomputable def uniform : StdSimplex ℝ (Fin 3) :=
  community (fun _ => 1 / 3) (by intro _; norm_num) (by norm_num [Fin.sum_univ_three])

-- With no types the probability simplex is empty, not a community of diversity zero.
example : IsEmpty (StdSimplex ℝ (Fin 0)) := ⟨fun p => by
  obtain ⟨i⟩ := p.nonempty
  exact Fin.elim0 i⟩

private theorem pure_value : inverseSimpson pure = 1 := by
  apply (inverseSimpson_eq_iff_sum_sq_eq_inv _ _).2
  norm_num [pure, Fin.sum_univ_three, StdSimplex.weights_single, Finsupp.single_apply]

-- Two equally abundant types have diversity two even in the presence of an absent type.
private theorem balanced_value : inverseSimpson balanced = 2 := by
  apply (inverseSimpson_eq_iff_sum_sq_eq_inv _ _).2
  norm_num [balanced, community, Fin.sum_univ_three]

private theorem skewed_value : inverseSimpson skewed = 8 / 5 := by
  apply (inverseSimpson_eq_iff_sum_sq_eq_inv _ _).2
  norm_num [skewed, community, Fin.sum_univ_three]

private theorem uniform_value : inverseSimpson uniform = 3 := by
  apply (inverseSimpson_eq_iff_sum_sq_eq_inv _ _).2
  norm_num [uniform, community, Fin.sum_univ_three]

-- The numerical endpoints and a nonuniform interior point, independently of the bounds theorem.
example : inverseSimpson pure = 1 ∧ pure.weights 0 = 1 := by
  refine ⟨pure_value, ?_⟩
  simp [pure]

example : inverseSimpson uniform = 3 ∧ ∀ i, uniform.weights i = (3 : ℝ)⁻¹ := by
  refine ⟨uniform_value, fun i => ?_⟩
  norm_num [uniform, community]

example : 1 < inverseSimpson skewed ∧ inverseSimpson skewed < 3 := by
  rw [skewed_value]
  norm_num

-- Order-two Hill diversity and the probability of a same-type pair computed separately.
example : (∑ i, skewed.weights i ^ (2 : ℝ)) ^ (1 / (1 - (2 : ℝ))) = 8 / 5 := by
  rw [show (1 / (1 - (2 : ℝ))) = -1 by norm_num, Real.rpow_neg_one]
  simp_rw [Real.rpow_two]
  norm_num [skewed, community, Fin.sum_univ_three]

example : (∑ i, ∑ j, if j = i then skewed.weights i * skewed.weights j else 0) = 5 / 8 := by
  simp_rw [Fin.sum_univ_three]
  norm_num [skewed, community]

-- Moving 1/4 from type 1 to type 0 gives the skewed community. The calculated indices
-- give a strict drop, without invoking either transfer monotonicity or Schur concavity.
example : skewed.weights 1 = balanced.weights 1 - 1 / 4 ∧
    skewed.weights 0 = balanced.weights 0 + 1 / 4 ∧
    skewed.weights 2 = balanced.weights 2 ∧ inverseSimpson skewed < inverseSimpson balanced := by
  rw [skewed_value, balanced_value]
  norm_num [skewed, balanced, community]

-- Sending the entire rarer type to the commoner type is a valid endpoint transfer.
example : skewed.weights 1 < skewed.weights 0 ∧ pure.weights 1 = 0 ∧
    inverseSimpson pure < inverseSimpson skewed := by
  rw [pure_value, skewed_value]
  norm_num [pure, skewed, community, StdSimplex.weights_single, Finsupp.single_apply]

-- Both vectors are already in decreasing abundance order. The prefixes at lengths
-- 0, 1, 2, 3 are (0, 1/2, 5/6, 1) and (0, 3/4, 1, 1), respectively.
private noncomputable def spread : StdSimplex ℝ (Fin 3) :=
  community ![1 / 2, 1 / 3, 1 / 6] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

private noncomputable def prefixMass (p : StdSimplex ℝ (Fin 3)) (k : ℕ) (hk : k ≤ 3) : ℝ :=
  ∑ i : Fin k, p.weights (Fin.castLE hk i)

example : Antitone (fun i => spread.weights i) ∧ Antitone (fun i => skewed.weights i) := by
  constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.le_iff_val_le_val] at hij <;> norm_num [spread, skewed, community]

example : (prefixMass spread 0 (by decide), prefixMass spread 1 (by decide),
      prefixMass spread 2 (by decide), prefixMass spread 3 (by decide)) = (0, 1 / 2, 5 / 6, 1) ∧
    (prefixMass skewed 0 (by decide), prefixMass skewed 1 (by decide),
      prefixMass skewed 2 (by decide), prefixMass skewed 3 (by decide)) = (0, 3 / 4, 1, 1) := by
  norm_num [prefixMass, spread, skewed, community, Fin.sum_univ_succ, Fin.castLE]

-- The concentrations are 7/18 and 5/8. Compute both indices and compare them
-- independently of the majorization theorem.
example : inverseSimpson spread = 18 / 7 ∧ inverseSimpson skewed = 8 / 5 ∧
    inverseSimpson skewed < inverseSimpson spread := by
  have hspread : inverseSimpson spread = 18 / 7 := by
    apply (inverseSimpson_eq_iff_sum_sq_eq_inv _ _).2
    norm_num [spread, community, Fin.sum_univ_three]
  rw [hspread, skewed_value]
  norm_num

-- Client: use the public bounds on a community with two occupied types and one absent type.
example : 1 ≤ inverseSimpson balanced ∧ inverseSimpson balanced ≤ 3 := by
  simpa only [Nat.cast_ofNat] using inverseSimpson_bounds balanced

end DomainsTest.Biology.Ecology.InverseSimpson
