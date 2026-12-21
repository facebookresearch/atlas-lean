/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

private noncomputable def entry {n : ℕ} (a : ℝ) (i j : Fin n) : ℝ :=
  (if i = j then a else 0) + (1 - a) / (n : ℝ)

private lemma unit_sum {n : ℕ} (hn : 0 < n) (a : ℝ) (i : Fin n) :
    (∑ j, entry a i j) = 1 ∧ (∑ j, entry a j i) = 1 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor <;> simp [entry, sum_add_distrib, nsmul_eq_mul, h, mul_div_cancel₀]

private lemma act {n : ℕ} (a : ℝ) (K : Fin n → Fin n → ℝ) (i j : Fin n) :
    (∑ x, entry a i x * K x j) = a * K i j + (1 - a) / (n : ℝ) * ∑ x, K x j := by
  simp [entry, add_mul, sum_add_distrib, ite_mul, ← mul_sum]

/-- **When one Potts channel can be obtained by processing the output of another.**
On an alphabet of size $N\ge2$, write the channel with parameter $a$ as $aI+(1-a)J/N$,
where $J$ is the all-ones matrix. A stochastic postprocessor turns parameter $a\ne0$ into
$b$ exactly if $-1/(N-1)\le b/a\le1$. When it exists it is unique: it is the Potts kernel
at $b/a$. From parameter zero one can simulate another Potts channel only at zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.25, p. 671, specifies the Potts kernels and admissible range
and asks for a KL contraction coefficient. The postprocessing criterion and uniqueness are
proved here; no KL contraction formula is claimed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem potts_degradation_order (k : ℕ) (a b : ℝ) :
    let N := ((k + 2 : ℕ) : ℝ)
    let W := fun (t : ℝ) (i j : Fin (k + 2)) => (if i = j then t else 0) + (1 - t) / N
    let post := fun K : Fin (k + 2) → Fin (k + 2) → ℝ =>
      (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j = 1) ∧
      ∀ i j, ∑ x, W a i x * K x j = W b i j
    ((∃ K, post K) ↔ (a = 0 ∧ b = 0) ∨
      (a ≠ 0 ∧ -(1 / (N - 1)) ≤ b / a ∧ b / a ≤ 1)) ∧
    (a ≠ 0 → ∀ K, post K → K = W (b / a)) := by
  classical
  intro N W post
  have hN : 1 < N := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn : 0 < k + 2 := by omega
  have np : 0 < N := zero_lt_one.trans hN
  have nm : 0 < N - 1 := sub_pos.mpr hN
  have formula (K) (h : post K) (i j : Fin (k + 2)) :
      a * K i j + (1 - a) / N = W b i j := by
    have col : (∑ x, K x j) = 1 := by
      calc
        _ = ∑ x, ∑ u, entry a u x * K x j := by
          simp only [← sum_mul, (unit_sum hn a _).2, one_mul]
        _ = ∑ u, W b u j := by rw [sum_comm]; exact sum_congr rfl (fun u _ => h.2.2 u j)
        _ = _ := (unit_sum hn b j).2
    simpa only [act, col, mul_one] using (show ∑ x, entry a i x * K x j = W b i j from h.2.2 i j)
  have unique (ha : a ≠ 0) (K) (h : post K) : K = W (b / a) := by
    funext i j; have e := formula K h i j
    dsimp only [W] at e ⊢
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] at e ⊢ <;>
      field_simp [ha, np.ne'] at e ⊢ <;> linarith only [e]
  have off : (0 : Fin (k + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
  refine ⟨⟨?_, ?_⟩, unique⟩
  · rintro ⟨K, h⟩; by_cases ha : a = 0
    · left; refine ⟨ha, ?_⟩; have e := formula K h 0 0; have f := formula K h 0 1
      simp only [W, ha, zero_mul, zero_add, sub_zero, off, ite_false, ite_true] at e f; linarith
    · right; let t := b / a; have diag := h.1 0 0; have side := h.1 0 1
      rw [unique ha K h] at diag side
      simp only [W, ite_true] at diag; simp only [W, off, ite_false, zero_add] at side
      change 0 ≤ t + (1 - t) / N at diag
      change 0 ≤ (1 - t) / N at side
      refine ⟨ha, ?_, ?_⟩
      · rw [neg_div', div_le_iff₀ nm]; change -1 ≤ t*(N-1)
        have e : 0 ≤ t*N + (1-t) := by
          simpa only [add_mul, div_mul_cancel₀ _ np.ne'] using mul_nonneg diag np.le
        linarith only [e]
      · have e := mul_nonneg side np.le
        rw [div_mul_cancel₀ _ np.ne'] at e
        exact sub_nonneg.mp e
  · rintro (⟨rfl, rfl⟩ | ⟨ha, lo, hi⟩)
    · refine ⟨W 1, fun i j => by simp [W]; split_ifs <;> norm_num, fun i => (unit_sum hn 1 i).1, ?_⟩
      intro i j; change (∑ x, entry 0 i x * entry 1 x j) = _
      rw [act, (unit_sum hn 1 j).2]; simp [W,N]
    · let t := b / a
      have ab : a * t = b := by dsimp only [t]; field_simp
      refine ⟨W t, ?_, fun i => (unit_sum hn t i).1, ?_⟩
      · intro i j; change 0 ≤ (if i = j then t else 0) + (1-t)/N
        by_cases e : i = j
        · rw [ite_eq_left e]
          have lower : (-1) / (N-1) ≤ t := by
            change -1 / (N-1) ≤ b/a
            rwa [neg_div]
          have h := (div_le_iff₀ nm).mp lower
          apply nonneg_of_mul_nonneg_left (b := N) _ np
          rw [add_mul, div_mul_cancel₀ _ np.ne']; linarith only [h]
        · rw [ite_eq_right e, zero_add]; exact div_nonneg (sub_nonneg.mpr hi) np.le
      · intro i j; change (∑ x, entry a i x * entry t x j) = _
        rw [act, (unit_sum hn t j).2, mul_one]; change a * ((if i=j then t else 0) + _) + _ = _
        dsimp only [W]
        split_ifs <;> field_simp [np.ne'] <;>
          nlinarith only [ab, congrArg (fun r : ℝ => r*N) ab]

end InformationTheory
