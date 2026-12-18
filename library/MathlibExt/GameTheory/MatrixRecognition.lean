/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.MatrixRecognition

open Convexity Matrix Finset Function
open ZeroSumOptimal ZeroSumLP

private theorem mean_strict {n : ℕ} (x : StdSimplex ℝ (Fin n)) {f g : Fin n → ℝ}
    (H : ∀ i, 0 < x.weights i → f i < g i) :
    ∑ i, x.weights i * f i < ∑ i, x.weights i * g i := by
  have ex := exists_ne_zero_of_sum_ne_zero (x.total_of_fintype.trans_ne one_ne_zero)
  obtain ⟨t,ht,ht'⟩ := ex
  have pos := lt_of_le_of_ne (x.weights_nonneg t) ht'.symm
  apply Finset.sum_lt_sum (f := fun i => x.weights i * f i) (g := fun i => x.weights i * g i)
    _ ⟨t, ht, mul_lt_mul_of_pos_left (H t pos) pos⟩
  intro i _; by_cases hi : x.weights i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_left (H i (lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hi))).le
      (x.weights_nonneg i)

private theorem mean_const {n : ℕ} (x : StdSimplex ℝ (Fin n)) (v : ℝ) :
    ∑ i, x.weights i * v = v := by rw [← sum_mul, x.total_of_fintype, one_mul]

private theorem eq_on_pos {n : ℕ} (x : StdSimplex ℝ (Fin n)) (f : Fin n → ℝ) (v : ℝ)
    (hlo : ∀ i, v ≤ f i) (hhi : ∑ i, x.weights i * f i ≤ v) (j) (hj : 0 < x.weights j) :
    f j = v := by
  by_contra ne
  have h := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hlo i) (x.weights_nonneg i))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hlo j) (Ne.symm ne)) hj⟩
  rw [mean_const] at h; linarith

private theorem cyclic_pos {n : ℕ} (x : StdSimplex ℝ (Fin n)) (T : Fin n → Fin n)
    (reach : ∀ i j, ∃ t : ℕ, T^[t] i = j)
    (step : ∀ i, x.weights i = 0 → x.weights (T i) = 0) : ∀ i, 0 < x.weights i := by
  intro i; by_contra! h
  have hi := le_antisymm h (x.weights_nonneg i)
  have rep (k : ℕ) : x.weights (T^[k] i) = 0 := by
    induction k with
    | zero => exact hi
    | succ k ih => rw [iterate_succ_apply']; exact step _ ih
  have all (j) : x.weights j = 0 := by obtain ⟨t,rfl⟩ := reach i j; exact rep t
  have := x.total_of_fintype; simp [all] at this

private theorem propagation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (p q r s : Fin n → Fin n)
    (cols : ∀ k i, i ≠ k → A i (q k) < A i (p (q k)))
    (rows : ∀ l j, j ≠ l → A (r (s l)) j < A (s l) j)
    (reach : ∀ i j, ∃ t : ℕ, (fun k => r (s (p (q k))))^[t] i = j)
    (x y : StdSimplex ℝ (Fin n)) (hx : IsMaximinStrategy A x) (hy : IsMinimaxStrategy A y) :
    (∀ i, 0 < x.weights i) ∧ ∀ j, 0 < y.weights j := by
  let v := matrixGameValue A
  let C (j : Fin n) := ∑ i, x.weights i * A i j
  let R (i : Fin n) := ∑ j, y.weights j * A i j
  have HC (j) : v ≤ C j := (isMaximinStrategy_iff hn hn A x).mp hx j
  have HR (i) : R i ≤ v := by simpa [R,mulVec,dotProduct,mul_comm] using
    (isMinimaxStrategy_iff hn hn A y).mp hy i
  have eqsum : ∑ i, x.weights i * R i = ∑ j, y.weights j * C j := by
    simp only [R,C,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    exact sum_congr rfl fun i _ => mul_left_comm ..
  have upper : ∑ i, x.weights i * R i ≤ v := calc
    _ ≤ ∑ i, x.weights i * v :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (HR i) (x.weights_nonneg i)
    _ = _ := mean_const ..
  have lower : v ≤ ∑ j, y.weights j * C j := calc
    _ = ∑ j, y.weights j * v := (mean_const ..).symm
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (HC j) (y.weights_nonneg j)
  have nextY k (h : x.weights k = 0) : y.weights (p (q k)) = 0 := by
    by_contra ne
    have pos := lt_of_le_of_ne (y.weights_nonneg _) (Ne.symm ne)
    have gap : C (q k) < C (p (q k)) :=
      mean_strict x (fun i hi => cols k i (by rintro rfl; linarith))
    have e := eq_on_pos y C v HC (eqsum ▸ upper) _ pos
    linarith [HC (q k)]
  have nextX l (h : y.weights l = 0) : x.weights (r (s l)) = 0 := by
    by_contra ne
    have pos := lt_of_le_of_ne (x.weights_nonneg _) (Ne.symm ne)
    have gap : R (r (s l)) < R (s l) :=
      mean_strict y (fun j hj => rows l j (by rintro rfl; linarith))
    have hh : ∑ i, x.weights i * (-R i) ≤ -v := by
      simp only [mul_neg,sum_neg_distrib,neg_le_neg_iff]; rwa [eqsum]
    have e := eq_on_pos x (fun i => -R i) (-v) (fun i => neg_le_neg (HR i)) hh _ pos
    linarith [HR (s l)]
  have full := cyclic_pos x _ reach (fun k hk => nextX _ (nextY k hk))
  refine ⟨full,fun j => ?_⟩
  by_contra! h; exact (full _).ne' (nextX j (le_antisymm h (y.weights_nonneg j)))

/-- **Cyclic comparisons certify complete mixing.** In a two-player zero-sum game on a
nonempty square real payoff matrix $A$ with $N$ rows, all indices are taken modulo $N$.
Suppose four offsets $p,q,r,s$ have sum coprime to $N$. Moving from column $j$ to $j+p$
strictly increases the row payoff in every row $i$ except possibly when $j=i+q$; moving
from row $i$ to $i+r$ strictly decreases it in every column $j$ except possibly when
$i=j+s$. Then every maximin row lottery and every minimax column lottery gives positive
probability to every one of its actions. Optimality here means maximizing the guaranteed
payoff, or minimizing the opponent's attainable payoff, respectively.

Source: A. J. Goldman, [*Recognition of Completely Mixed Games*](https://nvlpubs.nist.gov/nistpubs/jres/67B/jresv67Bn1p23_A1b.pdf),
Journal of Research of the National Bureau of Standards 67B (1963), §3, Theorem 2. -/
theorem completely_mixed_of_cyclic_comparisons {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p q r s : Fin (n + 1)) (hc : (p + q + r + s).val.Coprime (n + 1))
    (h₁ : ∀ i j, j ≠ i + q → A i j < A i (j + p))
    (h₂ : ∀ i j, i ≠ j + s → A (i + r) j < A i j)
    (x y : StdSimplex ℝ (Fin (n + 1))) (hx : IsMaximinStrategy A x) (hy : IsMinimaxStrategy A y) :
    (∀ i, 0 < x.weights i) ∧ ∀ j, 0 < y.weights j := by
  let d : ZMod (n + 1) := p + q + r + s
  have inv : IsUnit d := by
    rw [← ZMod.natCast_zmod_val d]; exact (ZMod.isUnit_iff_coprime ..).mpr hc
  apply propagation A (Nat.succ_pos _) (· + p) (· + q) (· + r) (· + s) _ _ _ x y hx hy
  · intro k i h; exact h₁ _ _ fun e => h (add_right_cancel e).symm
  · intro l j h; exact h₂ _ _ fun e => h (add_right_cancel e).symm
  · intro i j; obtain ⟨u,hu⟩ := inv
    let I : ZMod (n + 1) := i
    let J : ZMod (n + 1) := j
    let z := (J - I) * ↑u⁻¹
    refine ⟨z.val, ?_⟩
    have hh : (fun k : Fin (n + 1) => k + q + p + s + r) = (fun k => k + d) := by
      funext k; dsimp [d]; abel
    rw [hh]; change (fun a : ZMod (n + 1) => a + d)^[z.val] I = J
    rw [add_right_iterate]; change I + z.val • d = J
    rw [nsmul_eq_mul z.val d, ZMod.natCast_zmod_val z, ← hu]; simp [z, mul_assoc]

end MathlibExt.GameTheory.MatrixRecognition
