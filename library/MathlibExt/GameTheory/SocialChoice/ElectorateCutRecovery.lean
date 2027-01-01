/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Recovering electorate masses from single-crossing comparisons -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ElectorateCutRecovery

open Finset

/-- **Support on a prefix of voter types.** In an ordered electorate, suppose each oriented
observed pair is favored exactly by a prefix of types. Group the types between consecutive
observed cuts into nonempty blocks. With $m$ blocks and a normalized electorate, of total mass
one, include the two boundary cuts with supports zero and one. Comparisons at the same cut must give
the same support; record it once. Block $j$ has $s_j+1$ types, with nonnegative masses $w_{ji}$. The
pair at cut $k$ has support equal to total mass in blocks $j<k$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.2, p. 218, sets up rankings
from preferences. The ordered electorate and cut observations are defined here. -/
def support (s : ℕ → ℕ) (w : (j : ℕ) → Fin (s j + 1) → ℝ) (k : ℕ) :=
  ∑ j ∈ range k,∑ i, w j i

/-- **Identified block totals and sharp simultaneous type intervals.** Prescribe real
supports $y_0,\ldots,y_m$ at the ordered cuts, with $y_0=0$ and $y_m=1$. In each block
choose one designated type and prescribe its mass $x_j$. A nonnegative electorate realizes
all observations and proposed masses exactly when $0≤x_j≤y_{j+1}-y_j$ in each block, with
equality to the upper bound compulsory in singleton blocks. The choices in different blocks
are independent. In particular consistent data require nondecreasing support; an individual
type is uniquely identified when its block is a singleton or the block mass is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.2, p. 218, concerns preference
profiles. The population identification intervals from prefix totals are proved here. -/
theorem recovery (m : ℕ) (s : ℕ → ℕ) (y x : ℕ → ℝ) (chosen : ∀ j, Fin (s j + 1))
    (zero : y 0 = 0) (unit : y m = 1) :
    (∃ w : (j : ℕ) → Fin (s j + 1) → ℝ, (∀ j<m, ∀ i, 0 ≤ w j i) ∧
      support s w m=1 ∧ (∀ k ≤ m, support s w k=y k) ∧ ∀ j<m, w j (chosen j)=x j) ↔
      ∀ j<m, x j ∈ Set.Icc 0 (y (j + 1) - y j) ∧ (s j=0 → x j=y (j + 1) - y j) := by
  classical
  constructor
  · rintro ⟨w, nn, _, obs, hit⟩ j hj
    have plus : support s w (j + 1)=support s w j+∑ i, w j i := sum_range_succ ..
    rw [obs _ hj, obs _ hj.le] at plus
    have cap := single_le_sum (fun i _ => nn j hj i) (mem_univ (chosen j))
    rw [hit j hj] at cap; refine ⟨⟨hit j hj ▸ nn j hj _, by linarith⟩, ?_⟩
    intro one
    have only (i : Fin (s j + 1)) : i=chosen j := Fin.ext (by
      have a := i.isLt; have b := (chosen j).isLt; omega)
    have sum : (∑ i, w j i)=w j (chosen j) := by
      apply sum_eq_single (chosen j)
      · intro i _ ne; exact (ne (only i)).elim
      · simp
    linarith [hit j hj]
  · intro condition
    let w (j : ℕ) (i : Fin (s j + 1)) : ℝ :=
      if i=chosen j then x j else (y (j + 1) - y j - x j) / (s j : ℝ)
    have good j (hj : j<m) : (∀ i, 0 ≤ w j i) ∧ (∑ i, w j i)=y (j + 1) - y j := by
      obtain ⟨⟨lo, hi⟩, single⟩ := condition j hj
      constructor
      · intro i; dsimp [w]; split_ifs
        · exact lo
        · exact div_nonneg (by linarith) (by positivity)
      · let v := (y (j + 1) - y j - x j) / (s j : ℝ)
        have row (i) : w j i = v + if i=chosen j then x j - v else 0 := by
          dsimp [w, v]; split_ifs <;> ring
        simp_rw [row]; rw [sum_add_distrib]; simp only [sum_const, card_univ, Fintype.card_fin,
          Nat.cast_add, Nat.cast_one, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
        by_cases z : s j=0
        · simp [v, z, single z]
        · have mul : (s j : ℝ) * v=y (j + 1) - y j - x j := by dsimp [v]; field_simp
          linarith
    have obs k (hk : k ≤ m) : support s w k=y k := by
      induction k with
      | zero => simp [support, zero]
      | succ k ih =>
        change (∑ j ∈ range (k + 1),∑ i, w j i)=_; rw [sum_range_succ]
        change support s w k + _=y (k + 1); rw [ih (by omega), (good k (by omega)).2]; ring
    exact ⟨w, fun j h => (good j h).1, (obs _ le_rfl).trans unit, obs, fun j _ => by simp [w]⟩

end MathlibExt.GameTheory.ElectorateCutRecovery
