/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Fluid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Elimination on food-chain prefixes

Comparing two solutions with the same forcing through row `i` gives a homogeneous
recurrence for their difference. First use it on vectors of equal length to prove
injectivity, then on neighboring prefixes to find the new last coordinate.
-/

public section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open MathlibExt.Analysis.InnerProductSpace.ShiftFredholmIndex renaming extZeroFun → densityAt
variable {p : FoodChainParams} {m l k : ℕ}

/-- Forward-sweep coefficients below the top predator are positive. -/
theorem sweepC_pos (p : FoodChainParams) (i : ℕ) (hi : i + 1 < p.n) : 0 < p.sweepC i := by
  induction i with
  | zero => exact div_pos (p.hpred _ hi) (p.hcomp _ (by omega))
  | succ i ih =>
    rw [sweepC]
    exact div_pos (p.hpred _ hi) (add_pos (p.hcomp _ (by omega))
      (mul_pos (p.hconv _ (by omega) (by omega)) (ih (by omega))))

private lemma pivot_pos (p : FoodChainParams) (k : ℕ) (hk : k < p.n) (hk0 : 0 < k) :
    0 < p.comp k + p.conv k * p.sweepC (k - 1) := by
  exact add_pos (p.hcomp k hk) (mul_pos (p.hconv k hk0 hk) (p.sweepC_pos _ (by omega)))

private lemma sweep_difference (u : Fin m → ℝ) (v : Fin l → ℝ) (i : ℕ)
    (hi : i < p.n) (hm : i < m) (hl : i < l)
    (he : ∀ r, ∀ hr : r ≤ i, (p.chainMatrix m).mulVec u ⟨r, hr.trans_lt hm⟩ =
      (p.chainMatrix l).mulVec v ⟨r, hr.trans_lt hl⟩) :
    u ⟨i, hm⟩ - v ⟨i, hl⟩ = -p.sweepC i * (densityAt u (i + 1) - densityAt v (i + 1)) := by
  induction i with
  | zero =>
    have h := he 0 le_rfl
    simp only [chainMatrix_row, lt_self_iff_false, ↓reduceIte] at h
    rw [sweepC, ← neg_div, div_mul_eq_mul_div, eq_div_iff (p.hcomp _ hi).ne']
    linear_combination -h
  | succ i ih =>
    have h := he _ le_rfl
    have h' := ih (by omega) (by omega) (by omega) fun r hr => he r (by omega)
    simp only [chainMatrix_row, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at h
    rw [show densityAt u i = u ⟨i, by omega⟩ by simp [densityAt, show i < m by omega],
      show densityAt v i = v ⟨i, by omega⟩ by simp [densityAt, show i < l by omega]] at h
    simp only [densityAt, hm, hl, ↓reduceDIte] at h'
    have hp := pivot_pos p _ hi (Nat.succ_pos i)
    rw [Nat.add_sub_cancel] at hp
    rw [sweepC, ← neg_div, div_mul_eq_mul_div, eq_div_iff hp.ne']
    linear_combination p.conv (i + 1) * h' - h

/-- The chain matrix on every prefix of length at most `n` has unit determinant. -/
theorem chainMatrix_unit (p : FoodChainParams) (j : ℕ) (hj : j ≤ p.n) :
    IsUnit (p.chainMatrix j).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v he
  have eq (i : ℕ) (hi : i ≤ j) : densityAt u i = densityAt v i := by
    induction hi using Nat.decreasingInduction with
    | self => simp [densityAt]
    | of_succ i hi ih =>
      have h := sweep_difference u v i (hi.trans_le hj) hi hi fun r hr =>
        congrFun he ⟨r, hr.trans_lt hi⟩
      rw [ih, sub_self, mul_zero, sub_eq_zero] at h
      simp [densityAt, hi, h]
  funext i
  simpa [densityAt] using eq i i.isLt.le

/-- The inverse formula gives the unique solution on every prefix of length at most `n`. -/
theorem chain_unique (p : FoodChainParams) (j : ℕ) (hj : j ≤ p.n) :
    (p.chainMatrix j).mulVec (p.chainSol j hj) = p.chainRHS j hj ∧
    ∀ y, (p.chainMatrix j).mulVec y = p.chainRHS j hj → y = p.chainSol j hj := by
  have hu := p.chainMatrix_unit j hj
  constructor
  · rw [chainSol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · intro y hy
    rw [chainSol, ← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- Adding species `k`, where `1 ≤ k < n`, gives its invasion rate divided by the
positive last pivot as the new last coordinate. -/
theorem last_eq_rate (p : FoodChainParams) (k : ℕ) (hk : k < p.n) (hk0 : 0 < k) :
    p.chainSol (k + 1) hk ⟨k, by omega⟩ = p.invasionRate k hk /
      (p.comp k + p.conv k * p.sweepC (k - 1)) := by
  have hu := (p.chain_unique (k + 1) hk).1
  have hv := (p.chain_unique k hk.le).1
  have hd := sweep_difference (p.chainSol (k + 1) hk) (p.chainSol k hk.le) (k - 1)
    (show k - 1 < p.n by omega) (by omega) (by omega) (by
      intro r hr
      rw [hu, hv]
      rfl)
  rw [Nat.sub_add_cancel hk0] at hd
  simp only [densityAt, Nat.lt_succ_self, lt_self_iff_false, ↓reduceDIte, sub_zero] at hd
  have hl := congrFun hu ⟨k, by omega⟩
  simp [chainMatrix_row, hk0, chainRHS, hk0.ne', densityAt, show k - 1 < k + 1 by omega] at hl
  rw [invasionRate, dite_eq_right hk0.ne', eq_div_iff (pivot_pos p k hk hk0).ne']
  linear_combination p.conv k * hd - hl

/-- Each prefix ending at `k < n` has a positive last coordinate exactly when its
last species has positive invasion rate, including `k = 0`. -/
theorem last_pos_iff (p : FoodChainParams) (k : ℕ) (hk : k < p.n) :
    0 < p.chainSol (k + 1) hk ⟨k, by omega⟩ ↔ 0 < p.invasionRate k hk := by
  rcases k.eq_zero_or_pos with rfl | hk0
  · have he := congrFun (p.chain_unique 1 hk).1 ⟨0, by omega⟩
    simp [chainMatrix_row, densityAt, chainRHS] at he
    rw [← mul_pos_iff_of_pos_left (p.hcomp 0 hk)]
    simp [invasionRate, he]
  rw [p.last_eq_rate k hk hk0, div_pos_iff_of_pos_right (pivot_pos p k hk hk0)]

/-- Food-chain parameters give the determinant and sign conditions for fluid paths. -/
theorem prefixAlgebra (p : FoodChainParams) : p.PrefixAlgebra :=
  ⟨fun j _ hj => p.chainMatrix_unit j hj, p.last_pos_iff⟩

private lemma rate_down (hi : k < p.n) (h : 0 < p.invasionRate k hi) (i : ℕ) (hik : i ≤ k) :
    0 < p.invasionRate i (hik.trans_lt hi) := by
  induction hik using Nat.decreasingInduction with
  | self => exact h
  | of_succ i hik ih =>
    have hi' := hik.trans hi
    rw [← p.last_pos_iff i hi', ← mul_pos_iff_of_pos_left
      (p.hconv (i + 1) (by omega) (by omega))]
    simp only [invasionRate, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at ih
    linarith [p.rateDeath_pos (i + 1) (by omega) (by omega)]

/-- A full chain with positive final invasion rate has the full invasion cut. -/
theorem full_cut (p : FoodChainParams)
    (h : 0 < p.invasionRate (p.n - 1) (by have := p.hn; omega)) : p.InvasionCut p.n := by
  intro i
  exact ⟨fun _ => i.isLt, fun _ => rate_down _ h i (by omega)⟩

/-- A negative invasion rate at `j < n`, preceded by a positive rate if `j ≠ 0`,
gives an invasion cut at `j`. -/
theorem below_cut (p : FoodChainParams) (j : ℕ) (hj : j < p.n)
    (hp : j = 0 ∨ 0 < p.invasionRate (j - 1) (by omega)) (hn : p.invasionRate j hj < 0) :
    p.InvasionCut j := by
  intro i
  constructor
  · intro h
    exact lt_of_not_ge fun hji => hn.not_ge (rate_down i.isLt h j hji).le
  · intro hi
    exact rate_down _ (hp.resolve_left (by omega)) i (by omega)

private lemma positive_back (hj : k < p.n) (h : 0 < p.invasionRate k hj) (i : ℕ) (hi : i ≤ k) :
    0 < p.chainSol (k + 1) hj ⟨i, by omega⟩ ∧
      0 ≤ densityAt (p.chainSol (k + 1) hj) (i + 1) := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨(p.last_pos_iff k hj).mpr h, by simp [densityAt]⟩
  | of_succ i hi ih =>
    have hi' : i + 1 < p.n := by omega
    refine ⟨?_, by simpa [densityAt, show i + 1 < k + 1 by omega] using ih.1.le⟩
    have he := congrFun (p.chain_unique (k + 1) hj).1 ⟨i + 1, by omega⟩
    simp only [chainMatrix_row, chainRHS, Nat.succ_pos, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel] at he
    rw [densityAt, dite_eq_left (show i < k + 1 by omega)] at he
    have hp : 0 ≤ p.pred (i + 1) := by
      rcases (show i + 1 + 1 ≤ p.n by omega).eq_or_lt with htop | hlt
      · exact (p.hpredLast _ htop).ge
      · exact (p.hpred _ hlt).le
    rw [← mul_pos_iff_of_pos_left (p.hconv (i + 1) (by omega) hi')]
    linarith [p.rateDeath_pos (i + 1) (by omega) hi', mul_pos (p.hcomp _ hi') ih.1,
      mul_nonneg hp ih.2]

/-- Positive invasion of the top species implies positivity at every coordinate of
the full solution. -/
theorem full_positive (p : FoodChainParams)
    (h : 0 < p.invasionRate (p.n - 1) (by have := p.hn; omega)) (i : Fin p.n) :
    0 < p.chainSol p.n le_rfl i := by
  have general (m : ℕ) (hm : m ≤ p.n) (hm0 : 0 < m)
      (hp : 0 < p.invasionRate (m - 1) (by omega)) (l : Fin m) :
      0 < p.chainSol m hm l := by
    cases m with
    | zero => omega
    | succ m => exact (positive_back hm hp l (Nat.le_of_lt_succ l.isLt)).1
  exact general _ le_rfl (by have := p.hn; omega) h i

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
