/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Secession and the residual club -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SecessionProofClubRemainder
open Finset

/-- **Per-member cost of an anonymous club.** A club with $m>0$ members shares
setup expense $k(k+1)$ equally. Each member additionally bears congestion cost $m$.
Any group of people may leave their respective clubs together and form a new one.
They do so only if every member of the new club strictly lowers their own bill.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, contrasts outcomes
inside and outside an agreement. The setup and congestion costs are defined here. -/
def charge (k m : ℕ) : ℝ := (k : ℝ) * (k + 1) / m + m

/-- **Secession-proof partitions have at most one undersized residual club.**
For a positive integer $k$ and finitely many positive club sizes, no group can
secede to lower every participant's bill precisely when all clubs have size $k$ or
$k+1$, except possibly one smaller club. If there is a residual club of size $r$,
the total cost above charging everybody the best per-person price $2k+1$ is
$(k-r)(k+1-r)$; without one it is zero. A stable partition's excess can therefore
be positive even when its population can be divided into clubs of the ideal sizes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns group
participation. The secession criterion and residual expense are established here. -/
theorem partition {I : Type*} [Fintype I] (k : ℕ) (pk : 0 < k)
    (s : I → ℕ) (positive : ∀ i, 0 < s i) :
    let good := fun i => s i=k ∨ s i=k + 1
    let bad := univ.filter fun i => ¬good i
    let count := fun m : ℕ => ∑ i, if charge k m<charge k (s i) then s i else 0
    let stable := ∀ m : ℕ, 0<m → count m<m
    let extra := ∑ i, (s i : ℝ) * (charge k (s i) - (2 * k + 1))
    (stable ↔ bad=∅ ∨ ∃ j, bad={j} ∧ s j<k) ∧
      (bad=∅ → extra=0) ∧ ∀ j, bad={j} → extra=((k : ℝ) - s j) * (k + 1 - s j) := by
  classical
  intro good bad count stable extra
  have formula (m : ℕ) (hm : 0<m) : (m : ℝ) * (charge k m - (2 * k + 1))=
      ((k : ℝ) - m) * (k + 1 - m) := by
    dsimp [charge]; have mp : (0 : ℝ)<m := by exact_mod_cast hm
    field_simp; ring
  have equal m (eq : m=k ∨ m=k + 1) : charge k m=2 * k + 1 := by
    have hm : 0<m := by rcases eq with e|e <;> omega
    have f := formula _ hm; have mp : (0 : ℝ)<m := by exact_mod_cast hm
    apply sub_eq_zero.mp; apply mul_left_cancel₀ mp.ne'; rcases eq with e|e <;> subst m <;>
      push_cast at f ⊢ <;> nlinarith only [f]
  have strict m (hm : 0<m) (off : ¬(m=k ∨ m=k + 1)) : (2 * (k : ℝ) + 1)<charge k m := by
    have f := formula m hm; have mp : (0 : ℝ)<m := by exact_mod_cast hm
    apply sub_pos.mp; apply pos_of_mul_pos_right (a := (m : ℝ)) _ mp.le; rw [f]
    by_cases small : m<k
    · have h : (m : ℝ)<k := by exact_mod_cast small
      apply mul_pos <;> linarith
    · have h : k + 1<m := by omega
      have a : (k : ℝ) + 1<m := by exact_mod_cast h
      apply mul_pos_of_neg_of_neg <;> linarith
  have cheap m (hm : 0<m) : (2 * (k : ℝ) + 1)≤charge k m := by
    by_cases h : m=k ∨ m=k + 1
    · rw [equal _ h]
    · exact (strict _ hm h).le
  have falling a b (ha : 0<a) (ab : a<b) (bk : b≤k) : charge k b<charge k a := by
    have ap : (0 : ℝ)<a := by exact_mod_cast ha
    have bp : (0 : ℝ)<b := by exact_mod_cast ha.trans ab
    have lt : (a : ℝ)<b := by exact_mod_cast ab
    have bound : (a : ℝ) * b≤(k : ℝ) * k  := by
      apply mul_le_mul _ _ bp.le (by positivity)
      · exact_mod_cast ab.le.trans bk
      · exact_mod_cast bk
    have cmp := mul_pos (sub_pos.mpr lt) (show 0<(k : ℝ) * (k + 1) - a * b by nlinarith [bound])
    dsimp [charge]; field_simp; nlinarith only [cmp]
  have mem i : i ∈ bad ↔ ¬good i := by simp [bad]
  have outside m (hm : 0<m) i (hi : i ∉ bad) : ¬charge k m<charge k (s i) := by
    have g : good i := by simpa [bad] using hi
    rw [equal _ g]; exact not_lt_of_ge (cheap _ hm)
  have total : count k=∑ i ∈ bad, s i := by
    dsimp [count, bad]; rw [sum_filter]; apply sum_congr rfl; intro i _
    by_cases g : good i
    · rw [equal _ (Or.inl rfl), equal _ g]; simp [g]
    · have h := strict (s i) (positive i) g; rw [equal _ (Or.inl rfl)]; simp [g, h]
  have split m (hm : 0<m) : count m=∑ i ∈ bad, if charge k m<charge k (s i) then s i else 0 := by
    apply Eq.symm; apply sum_subset (subset_univ bad); intro i _ ni; simp [outside _ hm i ni]
  constructor
  · constructor
    · intro ok; by_cases empty : bad=∅
      · exact Or.inl empty
      · right; obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr empty
        let R := ∑ i ∈ bad, s i
        have cap : R<k := by change (∑ i ∈ bad, s i)<k; rw [← total]; exact ok k pk
        have small i (hi : i ∈ bad) : s i≤R := single_le_sum (fun _ _ => Nat.zero_le _) hi
        have unique : bad={j} := by
          by_contra diff
          have pair i (hi : i ∈ bad) : ∃ v ∈ bad, v≠i := by
            by_contra! all; have e : bad={i} := by
              ext v; simp only [mem_singleton]; exact ⟨all v, fun h => h ▸ hi⟩
            have id := all j hj; subst i; exact diff e
          have all i (hi : i ∈ bad) : s i<R := by
            obtain ⟨v, hv, ne⟩ := pair i hi
            have b := sum_le_sum_of_subset_of_nonneg (f := s) (show ({i, v} : Finset I) ⊆ bad by
              intro a ha; simp only [mem_insert, mem_singleton] at ha
              rcases ha with rfl|rfl <;> assumption)
              (fun _ _ _ => Nat.zero_le _)
            rw [sum_pair (Ne.symm ne)] at b; have vz := positive v; dsimp [R]; omega
          have rp : 0<R := (positive j).trans (all _ hj)
          have e : count R=R := by
            rw [split R rp]; apply sum_congr rfl; intro i hi
            simp only [falling _ _ (positive i) (all _ hi) cap.le,↓reduceIte]
          have impossible := ok R rp; omega
        exact ⟨j, unique, (small j hj).trans_lt cap⟩
    · rintro (empty|⟨j, alone, small⟩) m hm
      · rw [split _ hm, empty]; simpa using hm
      · rw [split _ hm, alone, sum_singleton]; split_ifs with lower
        · by_contra! no; rcases eq_or_lt_of_le no with e|l
          · subst m; exact lt_irrefl _ lower
          · exact (falling _ _ hm l small.le).asymm lower
        · exact hm
  · let f := fun i => (s i : ℝ) * (charge k (s i) - (2 * k + 1))
    have short : extra=∑ i ∈ bad, f i := by
      apply Eq.symm; apply sum_subset (subset_univ bad); intro i _ no
      have g : good i := by simpa [bad] using no
      dsimp [f]; rw [equal _ g]; ring
    constructor
    · intro empty; rw [short, empty, sum_empty]
    · intro j alone; rw [short, alone, sum_singleton]; exact formula _ (positive j)

end MathlibExt.GameTheory.SecessionProofClubRemainder
