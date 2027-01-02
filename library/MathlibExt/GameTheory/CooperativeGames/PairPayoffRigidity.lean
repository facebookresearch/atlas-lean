/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Quantitative rigidity of efficient awards under pair guarantees -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairPayoffRigidity
open Finset

/-- **Efficient awards with approximately protected pairs.** In a population of size $n$,
the awards sum to $nc$ (average $c$ when $n>0$), and no distinct pair may fall more than
$e$ below its equal-division benchmark $2c$. Transfers may have either sign. The slack
is measured per pair, not per person. Larger coalitions are not subject to a constraint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.1, pp. 205–206, gives a game
with pair production. The approximate pair guarantee is defined here. -/
def Safe {I : Type*} [Fintype I] (c e : ℝ) (x : I → ℝ) :=
  (∑ i, x i)=(Fintype.card I : ℝ) * c ∧ ∀ i j, i ≠ j → 2 * c - e ≤ x i + x j

private theorem pairMean {I : Type*} (s : Finset I) (x : I → ℝ) (z : ℝ)
    (two : 2 ≤ s.card) (ok : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → z ≤ x i + x j) :
    (s.card : ℝ) * z ≤ 2*∑ j ∈ s, x j := by
  classical
  let m : ℝ := s.card; let X := ∑ j ∈ s, x j
  have row i (hi : i ∈ s) : (m - 1) * z ≤ (m - 2) * x i + X := by
    have l := sum_le_sum (s := s.erase i) (f := fun _ => z) (g := fun j => x i + x j)
      (fun j hj => ok i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    have cnt : ((s.erase i).card : ℝ)=m - 1 := by
      rw [card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one]
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, cnt] at l
    have sum := sum_erase_add s x hi; change _=X at sum; linarith only [l, sum]
  have total := sum_le_sum (fun i hi => row i hi)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib,← mul_sum, sum_const, nsmul_eq_mul] at total
  change m * ((m - 1) * z) ≤ (m - 2) * X + m * X at total
  have one : 0 < m - 1 := by
    have t : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast two
    linarith
  apply (mul_le_mul_iff_right₀ one).1
  change (m - 1) * (m * z) ≤ (m - 1) * (2 * X); linarith only [total]

/-- **Sharp two-sided individual bounds from approximate pair stability.** In a finite
population of $n≥3$, fix any member. With nonnegative pair slack $e$, its feasible awards
are exactly the closed interval from $c-(n-1)e/(n-2)$ to $c+(n-1)e/2$. For each point
of that interval one can give *all other members the same award* and achieve it. In
particular the ends are sharp and at zero slack all awards equal $c$. This describes
every feasible coordinate at a specified slack, not a least slack over allocations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.1, pp. 205–206, concerns joint
production. The individual range and equal-complement witnesses are proved here. -/
theorem coordinate {I : Type*} [Fintype I] [DecidableEq I] (large : 3 ≤ Fintype.card I)
    (c e : ℝ) (slack : 0 ≤ e) (j : I) :
    let n : ℝ := Fintype.card I; let lo := c - (n - 1) * e / (n - 2); let hi := c + (n - 1) * e / 2
    lo ≤ c ∧ c ≤ hi ∧ ∀ t : ℝ, let u := (n * c - t) / (n - 1)
      ((∃ x, Safe c e x ∧ x j=t) ↔ t ∈ Set.Icc lo hi) ∧
        (t ∈ Set.Icc lo hi ↔ Safe c e (fun i => if i=j then t else u)) := by
  classical
  intro n lo hi
  have n3 : (3 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast large
  have p1 : 0 < n - 1 := by linarith
  have p2 : 0 < n - 2 := by linarith
  refine ⟨by dsimp [lo]; linarith [div_nonneg (mul_nonneg p1.le slack) p2.le],
    by dsimp [hi]; nlinarith [mul_nonneg p1.le slack], ?_⟩; intro t u
  let s := univ.erase j
  have sz : (s.card : ℝ)=n - 1 := by
    dsimp [s, n]; simp [Nat.cast_sub (by omega : 1 ≤ Fintype.card I)]
  have ueq : u * (n - 1)=n * c - t := div_mul_cancel₀ _ p1.ne'
  have bounds : t ∈ Set.Icc lo hi ↔ 2 * c - e ≤ t + u ∧ 2 * c - e ≤ u + u := by
    change c - (n - 1) * e / (n - 2) ≤ t ∧ t ≤ c + (n - 1) * e / 2 ↔ _
    rw [sub_le_iff_le_add',← sub_le_iff_le_add, le_div_iff₀ p2]; constructor <;> rintro ⟨l, h⟩
    · exact ⟨(mul_le_mul_iff_left₀ p1).1 (by linarith only [l, ueq]),
        (mul_le_mul_iff_left₀ p1).1 (by linarith only [h, ueq])⟩
    · have v := mul_le_mul_of_nonneg_right l p1.le; have w := mul_le_mul_of_nonneg_right h p1.le
      constructor <;> linarith only [v, w, ueq]
  have need (x : I → ℝ) (safe : Safe c e x) (fixed : x j=t) : t ∈ Set.Icc lo hi := by
    have sum := sum_erase_add univ x (mem_univ j); change (∑ i ∈ s, x i) + x j=_ at sum
    rw [safe.1, fixed] at sum
    have z := sum_le_sum (s := s) (f := fun _ => 2 * c - e) (g := fun i => x j + x i)
      (fun i hi => safe.2 j i (mem_erase.mp hi).1.symm)
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, sz, fixed] at z
    have card : 2 ≤ s.card := by dsimp [s]; simp; omega
    have y := pairMean s x (2 * c - e) card (fun i _ k _ h => safe.2 i k h); rw [sz] at y
    apply bounds.2
    constructor <;> apply (mul_le_mul_iff_left₀ p1).1 <;> linarith only [y, z, sum, ueq]
  let profile := fun i : I => if i=j then t else u
  have atj : profile j=t := by simp [profile]
  have enough (bt : t ∈ Set.Icc lo hi) : Safe c e profile := by
    obtain ⟨mix, other⟩ := bounds.1 bt; constructor
    · rw [← sum_erase_add univ profile (mem_univ j), atj]
      have eq : ∑ i ∈ s, profile i=(∑ _i ∈ s, u) := by
        apply sum_congr rfl; intro i hi; simp [profile, (mem_erase.mp hi).1]
      change (∑ i ∈ s, profile i) + t=n * c
      rw [eq, sum_const, nsmul_eq_mul, sz]; linarith only [ueq]
    · intro i k ne; dsimp [profile]; split_ifs <;> grind
  exact ⟨⟨fun ⟨x, h, eq⟩ => need x h eq, fun h => ⟨profile, enough h, atj⟩⟩,
    enough, fun h => need _ h atj⟩

end MathlibExt.GameTheory.PairPayoffRigidity
