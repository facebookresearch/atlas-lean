/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StrictlyComplementaryEquilibrium
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Tests for strictly complementary equilibria

* The game `G = [[1, 1], [0, 0]]`, in which the first row dominates and the value is `1`. The
  pair `((1, 0), (1/2, 1/2))` is a strictly complementary equilibrium, while `((1, 0), (1, 0))` is
  an equilibrium in which the second column gives the value without being played. The theorem's
  equilibrium plays only the first row and both columns.
* The alternative holds for every `v`: in `G`, for the second row, only the first case can hold at
  `v = 0` and only the second at `v = 1`.
* With no column, the alternative plays every row at every level.
* A unique equilibrium is strictly complementary: every row outside the support of its row
  strategy earns less than the value.
* Symmetric zero-sum games: for an antisymmetric matrix, some mixed strategy holds every pure
  strategy to at most `0`, and every pure strategy is played by it or earns less than `0` against
  it, which is Tucker's form of strict complementarity.
* The game `[[0, 0], [1, -1]]`: the pair `((1, 0), (1/2, 1/2))` is an equilibrium whose supports
  contain those of every equilibrium, but the second row earns the value without being played, so
  the largest supports do not make an equilibrium strictly complementary.
-/

open Convexity MathlibExt.GameTheory.LemkeHowsonWanted
open MathlibExt.GameTheory.StrictlyComplementaryEquilibrium

namespace MathlibExtTest.GameTheory.StrictlyComplementaryEquilibrium

-- The mixed strategy `(p, q)` on two actions.
private noncomputable def mk (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![p, q] (fun i => by fin_cases i <;> simpa) (by simpa [Fin.sum_univ_two])

private theorem mk_weights (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) (i : Fin 2) :
    (mk p q hp hq h).weights i = ![p, q] i :=
  StdSimplex.ofWeights_weights _ _ _ i

private noncomputable def e0 : StdSimplex ℝ (Fin 2) := mk 1 0 (by norm_num) le_rfl (by norm_num)

private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  mk (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

private theorem sum_two (p : StdSimplex ℝ (Fin 2)) : p.weights 0 + p.weights 1 = 1 := by
  rw [← p.total_of_fintype, Fin.sum_univ_two]

private theorem bilinPayoff_two (C : Fin 2 → Fin 2 → ℝ) (p q : StdSimplex ℝ (Fin 2)) :
    bilinPayoff C p q = p.weights 0 * C 0 0 * q.weights 0 + p.weights 0 * C 0 1 * q.weights 1 +
      (p.weights 1 * C 1 0 * q.weights 0 + p.weights 1 * C 1 1 * q.weights 1) := by
  simp [bilinPayoff, Fin.sum_univ_two]

/-! ### A game in which the first row dominates -/

private def G : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

private theorem G_pay (p q : StdSimplex ℝ (Fin 2)) : bilinPayoff G p q = p.weights 0 := by
  have := sum_two q
  rw [bilinPayoff_two]
  simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination p.weights 0 * this

private theorem G_isNash (y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash G (fun i j => -G i j) e0 y := by
  have h0 : e0.weights 0 = 1 := by simp [e0, mk_weights]
  refine ⟨fun p => ?_, fun q => ?_⟩
  · rw [G_pay, G_pay, h0]
    linarith [sum_two p, p.weights_nonneg 1]
  · simp only [bilinPayoff, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
    have h1 := G_pay e0 q
    have h2 := G_pay e0 y
    simp only [bilinPayoff] at h1 h2
    rw [h1, h2]

-- `((1, 0), (1/2, 1/2))` is an equilibrium of value `1`, and it is strictly complementary.
example : IsBimatrixNash G (fun i j => -G i j) e0 half ∧ bilinPayoff G e0 half = 1 ∧
    (∀ i, 0 < e0.weights i ↔ ∑ j, G i j * half.weights j = bilinPayoff G e0 half) ∧
    (∀ j, 0 < half.weights j ↔ ∑ i, e0.weights i * G i j = bilinPayoff G e0 half) := by
  have hv : bilinPayoff G e0 half = 1 := by rw [G_pay]; simp [e0, mk_weights]
  refine ⟨G_isNash half, hv, fun i => ?_, fun j => ?_⟩
  · rw [hv]
    fin_cases i
    · simp [G, e0, half, mk_weights, Fin.sum_univ_two]
      norm_num
    · simp [G, e0, half, mk_weights, Fin.sum_univ_two]
  · rw [hv]
    fin_cases j <;> simp [G, e0, half, mk_weights, Fin.sum_univ_two]

-- `((1, 0), (1, 0))` is an equilibrium of value `1` in which the second column gives the value
-- without being played.
example : IsBimatrixNash G (fun i j => -G i j) e0 e0 ∧ bilinPayoff G e0 e0 = 1 ∧
    e0.weights 1 = 0 ∧ ∑ i, e0.weights i * G i 1 = bilinPayoff G e0 e0 := by
  have hv : bilinPayoff G e0 e0 = 1 := by rw [G_pay]; simp [e0, mk_weights]
  refine ⟨G_isNash e0, hv, by simp [e0, mk_weights], ?_⟩
  rw [hv]
  simp [G, e0, mk_weights, Fin.sum_univ_two]

-- The equilibrium given by the theorem plays only the first row and both columns.
example : ∃ (xs ys : StdSimplex ℝ (Fin 2)), IsBimatrixNash G (fun i j => -G i j) xs ys ∧
    xs.weights 1 = 0 ∧ ∀ j, 0 < ys.weights j := by
  obtain ⟨xs, ys, hNE, hcx, -, hmax⟩ := exists_strictly_complementary_equilibrium G
  refine ⟨xs, ys, hNE, ?_, fun j => (hmax e0 half (G_isNash half)).2 j ?_⟩
  · have hv : bilinPayoff G xs ys = 1 := by
      have h := hNE.1 e0
      rw [G_pay, G_pay] at h
      have : e0.weights 0 = 1 := by simp [e0, mk_weights]
      rw [G_pay]
      linarith [sum_two xs, xs.weights_nonneg 1]
    have h := (hcx 1).not
    rw [hv] at h
    have h' : ¬ ∑ j, G 1 j * ys.weights j = 1 := by simp [G, Fin.sum_univ_two]
    exact le_antisymm (not_lt.1 (h.2 h')) (xs.weights_nonneg 1)
  · fin_cases j <;> simp [half, mk_weights]

-- The alternative for the second row: at `v = 0` the first case holds, since no column strategy
-- holds the first row to `0`; at `v = 1` the second holds, since no row strategy guaranteeing `1`
-- plays the second row.
example : ∃ x : StdSimplex ℝ (Fin 2), (∀ j, 0 ≤ ∑ k, x.weights k * G k j) ∧ 0 < x.weights 1 := by
  rcases exists_forall_ge_pos_or_exists_forall_le_lt G 0 1 with h | ⟨y, hy, -⟩
  · exact h
  · have := hy 0
    simp only [G, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at this
    linarith [sum_two y]

example : ∃ y : StdSimplex ℝ (Fin 2), (∀ k, ∑ j, G k j * y.weights j ≤ 1) ∧
    ∑ j, G 1 j * y.weights j < 1 := by
  rcases exists_forall_ge_pos_or_exists_forall_le_lt G 1 1 with ⟨x, hx, hx1⟩ | h
  · have := hx 0
    simp only [G, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero] at this
    linarith [sum_two x]
  · exact h

/-! ### No columns -/

-- With no column, no mixed strategy of the column player exists, and the alternative plays every
-- row at every level.
example (v : ℝ) (i : Fin 2) : ∃ x : StdSimplex ℝ (Fin 2), 0 < x.weights i := by
  rcases exists_forall_ge_pos_or_exists_forall_le_lt (fun (_ : Fin 2) (_ : Fin 0) => (0 : ℝ)) v i
    with ⟨x, -, hx⟩ | ⟨y, -, -⟩
  · exact ⟨x, hx⟩
  · exact (IsEmpty.false (y.nonempty.some)).elim

/-! ### A unique equilibrium -/

-- If the equilibrium is unique, every row outside the support of its row strategy earns less
-- than the value against its column strategy.
example {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ)
    (xs : StdSimplex ℝ M) (ys : StdSimplex ℝ N) (hNE : IsBimatrixNash A (fun i j => -A i j) xs ys)
    (huniq : ∀ x y, IsBimatrixNash A (fun i j => -A i j) x y → x = xs ∧ y = ys) (i : M)
    (hi : xs.weights i = 0) : ∑ j, A i j * ys.weights j < bilinPayoff A xs ys := by
  classical
  obtain ⟨x', y', hNE', hc, -, -⟩ := exists_strictly_complementary_equilibrium A
  obtain ⟨rfl, rfl⟩ := huniq x' y' hNE'
  have hle : ∑ j, A i j * y'.weights j ≤ bilinPayoff A x' y' := by
    have h := hNE.1 (StdSimplex.single i)
    simpa [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply] using h
  refine lt_of_le_of_ne hle fun h => ?_
  have := (hc i).2 h
  rw [hi] at this
  exact lt_irrefl _ this

/-! ### Symmetric zero-sum games -/

-- For an antisymmetric matrix, some mixed strategy `z` holds every pure strategy to at most `0`,
-- and every pure strategy is played by `z` or earns less than `0` against it (Tucker's form).
example {M : Type*} [Fintype M] [Nonempty M] (A : M → M → ℝ) (hA : ∀ i j, A i j = -A j i) :
    ∃ z : StdSimplex ℝ M, (∀ k, ∑ j, A k j * z.weights j ≤ 0) ∧
      ∀ k, 0 < z.weights k ∨ ∑ j, A k j * z.weights j < 0 := by
  classical
  obtain ⟨xs, ys, hNE, hcx, -, -⟩ := exists_strictly_complementary_equilibrium A
  have hself : ∀ p : StdSimplex ℝ M, bilinPayoff A p p = 0 := fun p => by
    have h : bilinPayoff A p p = -bilinPayoff A p p := by
      conv_rhs => rw [bilinPayoff, Finset.sum_comm]
      simp only [bilinPayoff, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA j i]; ring
    linarith
  have hrow : ∀ k, ∑ j, A k j * ys.weights j ≤ bilinPayoff A xs ys := fun k => by
    have h := hNE.1 (StdSimplex.single k)
    simpa [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply] using h
  have hcol : ∀ k, bilinPayoff A xs ys ≤ ∑ i, xs.weights i * A i k := fun k => by
    have h := hNE.2 (StdSimplex.single k)
    simp only [bilinPayoff, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h
    simpa [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply] using h
  have hv : bilinPayoff A xs ys = 0 := by
    have h1 := hNE.1 ys
    have h2 := hNE.2 xs
    simp only [bilinPayoff, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h2
    have h3 := hself xs
    have h4 := hself ys
    simp only [bilinPayoff] at h3 h4 h1 ⊢
    exact le_antisymm (by linarith) (by linarith)
  have hxs : ∀ k, ∑ j, A k j * xs.weights j ≤ 0 := fun k => by
    have h := hcol k
    rw [hv] at h
    have e : ∑ j, A k j * xs.weights j = -∑ i, xs.weights i * A i k :=
      by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [hA]; ring
    linarith
  set z := StdSimplex.ofWeights (fun k => (xs.weights k + ys.weights k) / 2)
    (fun k => by positivity) (by
      rw [← Finset.sum_div, Finset.sum_add_distrib, xs.total_of_fintype, ys.total_of_fintype]
      norm_num)
  have hz : ∀ k, z.weights k = (xs.weights k + ys.weights k) / 2 :=
    StdSimplex.ofWeights_weights _ _ _
  have hAz : ∀ k, ∑ j, A k j * z.weights j =
      (∑ j, A k j * xs.weights j + ∑ j, A k j * ys.weights j) / 2 := fun k => by
    simp only [hz, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨z, fun k => ?_, fun k => ?_⟩
  · rw [hAz]
    linarith [hxs k, hv ▸ hrow k]
  · rcases (hv ▸ hrow k).lt_or_eq with h | h
    · right
      rw [hAz]
      linarith [hxs k]
    · left
      rw [hz]
      have := (hcx k).2 (h.trans hv.symm)
      linarith [ys.weights_nonneg k]

/-! ### Largest supports without strict complementarity -/

private def H : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, -1]]

-- `((1, 0), (1/2, 1/2))` is an equilibrium whose supports contain those of every equilibrium, and
-- the second row earns the value without being played.
example : IsBimatrixNash H (fun i j => -H i j) e0 half ∧
    (∀ (x y : StdSimplex ℝ (Fin 2)), IsBimatrixNash H (fun i j => -H i j) x y →
      (∀ i, 0 < x.weights i → 0 < e0.weights i) ∧ ∀ j, 0 < y.weights j → 0 < half.weights j) ∧
    e0.weights 1 = 0 ∧ ∑ j, H 1 j * half.weights j = bilinPayoff H e0 half := by
  have hH : ∀ p q : StdSimplex ℝ (Fin 2),
      bilinPayoff H p q = p.weights 1 * (q.weights 0 - q.weights 1) := fun p q => by
    rw [bilinPayoff_two]
    simp only [H, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hneg : ∀ p q : StdSimplex ℝ (Fin 2),
      bilinPayoff (fun i j => -H i j) p q = -bilinPayoff H p q := fun p q => by
    simp only [bilinPayoff, mul_neg, neg_mul, Finset.sum_neg_distrib]
  have he0 : e0.weights 1 = 0 := by simp [e0, mk_weights]
  have hhalf : half.weights 0 - half.weights 1 = 0 := by simp [half, mk_weights]
  refine ⟨⟨fun p => ?_, fun q => ?_⟩, fun x y h => ⟨fun i hi => ?_, fun j _ => ?_⟩, he0, ?_⟩
  · rw [hH, hH, hhalf, he0]
    simp
  · rw [hneg, hneg, hH, hH, he0]
    simp
  · -- every equilibrium row strategy stays on the first row
    have h1 := h.1 e0
    have h2 := h.2 (StdSimplex.single 0)
    have h3 := h.2 (StdSimplex.single 1)
    rw [hneg, hneg, neg_le_neg_iff, hH, hH] at h2 h3
    rw [hH, hH, he0, zero_mul] at h1
    simp only [StdSimplex.weights_single, Finsupp.single_apply] at h2 h3
    norm_num at h2 h3
    fin_cases i
    · simp [e0, mk_weights]
    · exfalso
      have hi' : 0 < x.weights 1 := hi
      linarith
  · fin_cases j <;> simp [half, mk_weights]
  · rw [hH, he0, zero_mul]
    simp [H, half, mk_weights, Fin.sum_univ_two]

end MathlibExtTest.GameTheory.StrictlyComplementaryEquilibrium
