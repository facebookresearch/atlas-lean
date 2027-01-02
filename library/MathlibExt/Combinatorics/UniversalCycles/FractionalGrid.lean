/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A rational right inverse on transversal grids
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev Point (r a : ℕ) := Fin r → Fin (a + 1)

private def factor {a : ℕ} (x j : Fin (a + 1)) : ℚ := 1 / a - if j = x then 1 else 0

private theorem one_axis {a : ℕ} (ha : 0 < a) (x y : Fin (a + 1)) :
    (∑ j : Fin (a + 1), if y ≠ j then factor x j else 0) = if x = y then 1 else 0 := by
  classical
  let S := (Finset.univ : Finset (Fin (a + 1))).erase y
  have count : S.card = a := by simp [S]
  have sum : (∑ j ∈ S, factor x j) = if x = y then 1 else 0 := by
    simp only [factor, Finset.sum_sub_distrib, Finset.sum_const, count, nsmul_eq_mul]
    rw [Finset.sum_ite_eq']; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
    have scale : (a : ℚ) * (1 / a) = 1 := by field_simp
    rw [scale]; by_cases eq : x = y <;> simp [eq]
  convert sum using 1
  rw [← Finset.sum_filter]; apply congrArg (fun s ↦ ∑ j ∈ s, factor x j)
  ext j; simp [S,ne_comm]

/- **Signed point basis on a transversal grid.** Give each of $r$ classes $a+1$ letters,
where $a>0$. Index the balanced width-$a$ subgrids by the letter omitted in each class.
For each point $x$ there are rational coefficients of absolute value at most one which
induce load one at $x$ and zero at every other point. This is an identity on the actual
subgrids, not an assumption about eigenvalues of an arbitrary motif.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs* (transversal
constructions; tensorized signed basis derived here)][glockJoosKuhnOsthus2020]. -/
private theorem signed_subgrid_basis (r a : ℕ) (ha : 0 < a) :
    ∃ ψ : (Fin r → Fin (a + 1)) → (Fin r → Fin (a + 1)) → ℚ, (∀ x j, |ψ x j| ≤ 1) ∧
      (∀ j, (∑ x, ψ x j) = (1 / (a : ℚ)) ^ r) ∧ ∀ x y,
        (∑ j, if ∀ i, y i ≠ j i then ψ x j else 0) = if x = y then 1 else 0 := by
  classical
  have apos : 0 < (a : ℚ) := by exact_mod_cast ha
  have low : 0 ≤ 1 / (a : ℚ) := by positivity
  have up : 1 / (a : ℚ) ≤ 1 := (div_le_iff₀ apos).mpr (by
    simpa using (show (1 : ℚ) ≤ a by exact_mod_cast ha))
  have bound (x j : Fin (a + 1)) : |factor x j| ≤ 1 := by
    dsimp only [factor]; split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  refine ⟨fun x j ↦ ∏ i, factor (x i) (j i), fun x j ↦ ?_, fun j ↦ ?_, fun x y ↦ ?_⟩
  · rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ bound (x i) (j i))).trans_eq
      (by simp)
  · rw [← Fintype.prod_sum (fun i (x : Fin (a + 1)) ↦ factor x (j i))]
    have total (s : Fin (a+1)) : (∑ x, factor x s) = 1 / a := by
      simp only [factor, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]; field_simp; linarith
    simp [total]
  · have split (j : Point r a) : (if ∀ i, y i ≠ j i then ∏ i, factor (x i) (j i) else 0) =
        ∏ i, (if y i ≠ j i then factor (x i) (j i) else 0) := by
      simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const]
    simp only [split, ← Fintype.prod_sum (fun i j ↦ if y i ≠ j then factor (x i) j else 0),
      one_axis ha, Finset.prod_boole, Finset.mem_univ, forall_const]
    simp only [← funext_iff]

/-- **Fractional grid weights for perturbed demands.** Let $a>0$ and put a rational demand
on every point of the $(a+1)^r$ grid. If each demand differs from $v$ by at most $u\ge0$,
there are rational weights on the width-$a$ subgrids giving exactly the prescribed loads.
Each weight differs from $v/a^r$ by at most $(a+1)^r u$. In particular it is the total
signed correction at a copy, rather than just each individual coefficient, that is bounded.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: transversal constructions;
perturbation estimate)][glockJoosKuhnOsthus2020]. -/
public theorem fractional_subgrid_demands (r a : ℕ) (ha : 0 < a) (v u : ℚ) (hu : 0 ≤ u)
    (load : (Fin r → Fin (a + 1)) → ℚ) (err : ∀ x, |load x - v| ≤ u) :
    ∃ w : (Fin r → Fin (a + 1)) → ℚ, (∀ y, (∑ j, if ∀ i, y i ≠ j i then w j else 0) = load y) ∧
      ∀ j, |w j - v * (1 / (a : ℚ)) ^ r| ≤ ((a + 1 : ℕ) : ℚ) ^ r * u := by
  classical
  obtain ⟨ψ, unit, base, inverse⟩ := signed_subgrid_basis r a ha
  let w (j : Point r a) := ∑ x, load x * ψ x j
  refine ⟨w, fun y ↦ ?_, fun j ↦ ?_⟩
  · calc
      _ = ∑ x, ∑ j, load x * (if ∀ i, y i ≠ j i then ψ x j else 0) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        by_cases hit : ∀ i, y i ≠ j i <;> simp [hit, w]
      _ = ∑ x, load x * (if x = y then 1 else 0) := Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.mul_sum, inverse]
      _ = _ := by simp [mul_ite]
  · have eq : w j - v * (1 / (a : ℚ)) ^ r = ∑ x, (load x - v) * ψ x j := by
      rw [← base j, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [eq]; apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _x : Point r a, u := Finset.sum_le_sum fun x _ ↦ by
        rw [abs_mul]; exact (mul_le_mul (err x) (unit x j) (abs_nonneg _) hu).trans_eq (mul_one _)
      _ = _ := by simp [Point]

end MathlibExt.Combinatorics.UniversalCycles
