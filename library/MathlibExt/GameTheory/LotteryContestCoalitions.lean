/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Which contestants spend in a proportional effort lottery? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LotteryContestCoalitions
open Finset

/-- **Normalized effort payoff.** A participant values a prize positively and pays a
constant marginal cost per unit of effort. Divide its payoff by its prize value and
write $c>0$ for the cost/value ratio. With the opponents spending $h>0$, spending $x≥0$
wins with probability $x/(h+x)$ and gives normalized payoff $x/(h+x)-cx$. The model
below needs no rule to break an all-zero tie because every participant faces positive
opposing effort at the constructed profile and at each compared equilibrium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests payoff deviations.
The proportional effort lottery is defined here. -/
def utility (c h x : ℝ) := x / (h + x) - c * x

private theorem reply (c h x : ℝ) (pc : 0 < c) (ph : 0 < h) (nx : 0 ≤ x) :
    (∀ y : ℝ, 0 ≤ y → utility c h y ≤ utility c h x) ↔ x=max 0 (h + x - c * (h + x) ^ 2) := by
  let s := h / (c * (h + x)) - h
  have hx : 0 < h + x := by linarith
  have root : (s + h) * (c * (h + x))=h := by dsimp [s]; field_simp; ring
  have diff y (ny : 0 ≤ y) : (utility c h y - utility c h x) * (h + y)=c * (y - x) * (s - y) := by
    have hy : 0 < h + y := by linarith
    dsimp [utility]; field_simp; linear_combination -(y - x) * root
  have localTest : (∀ y : ℝ, 0 ≤ y → utility c h y ≤ utility c h x) ↔ s ≤ x ∧ (x=0 ∨ x ≤ s) := by
    constructor
    · intro all; constructor
      · by_contra! err; let y := (x + s) / 2; have xy : x < y := by dsimp [y]; linarith
        have ys : y < s := by dsimp [y]; linarith
        have eq := diff y (nx.trans xy.le); have u := all y (nx.trans xy.le)
        nlinarith only [eq, mul_pos (mul_pos pc (sub_pos.mpr xy)) (sub_pos.mpr ys),
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (by linarith : 0 ≤ h + y)]
      · by_contra! err; let y := (x + max 0 s) / 2
        have lo : max 0 s < x := max_lt (lt_of_le_of_ne nx err.1.symm) err.2
        have yx : y < x := by dsimp [y]; linarith
        have sy : s < y := by dsimp [y]; linarith [le_max_right 0 s]
        have ny : 0 ≤ y := by dsimp [y]; linarith [le_max_left 0 s]
        have eq := diff y ny; have u := all y ny
        nlinarith only [eq, mul_pos pc (mul_pos_of_neg_of_neg (sub_neg.mpr yx) (sub_neg.mpr sy)),
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (by linarith : 0 ≤ h + y)]
    · rintro ⟨up, rfl|lo⟩ y ny
      · have d := diff y ny; by_contra! bad
        nlinarith only [d, mul_pos (sub_pos.mpr bad) (by linarith : 0 < h + y),
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg pc.le ny) (by linarith : s - y ≤ 0)]
      · have e := le_antisymm up lo; rw [e] at diff; have d := diff y ny; by_contra! bad
        nlinarith only [d, mul_pos (sub_pos.mpr bad) (by linarith : 0 < h + y),
          mul_nonneg pc.le (sq_nonneg (y - x))]
  rw [localTest]; have k := mul_pos pc hx
  have fact : h - c * (h + x) ^ 2=(s - x) * (c * (h + x)) := by linarith only [root]
  have lo : h - c * (h + x) ^ 2 ≤ 0 ↔ s ≤ x := by
    rw [fact]; constructor
    · intro z; by_contra! bad; linarith only [z, mul_pos (sub_pos.mpr bad) k]
    · intro z; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) k.le
  have hi : 0 ≤ h - c * (h + x) ^ 2 ↔ x ≤ s := by
    rw [fact]; constructor
    · intro z; by_contra! bad; linarith only [z, mul_neg_of_neg_of_pos (sub_neg.mpr bad) k]
    · intro z; exact mul_nonneg (sub_nonneg.mpr z) k.le
  simp only [max_def]; split_ifs <;> grind

/-- **Subset formula for equilibrium spending.** For every nonempty group $S$ divide
$|S|-1$ by its summed cost/value ratios, and let $T$ be the largest of these numbers.
(The empty group's ratio is set to zero.) For a finite population of at least two contestants
with positive cost/value ratios, $T$ is positive.
Equilibrium effort of player $i$ is $T\max(0,1-c_iT)$. Exactly the strict inequality
$c_iT<1$ implies entry, so an equality at the cutoff entails zero spending. These efforts
sum to $T$ and are the unique profile with positive opposing effort for every player
that admits no profitable unilateral deviation. Prize values need not be the same.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
equilibrium condition. The active-set spending formula for the lottery is proved here. -/
theorem equilibrium {I : Type*} [Fintype I] (many : 2 ≤ Fintype.card I)
    (c : I → ℝ) (pos : ∀ i, 0 < c i) :
    let R := fun S : Finset I => ((S.card : ℝ) - 1) / (∑ i ∈ S, c i)
    let T := (univ : Finset (Finset I)).sup' univ_nonempty R
    let x := fun i => T * max 0 (1 - c i * T)
    let E := fun y : I → ℝ => let t := ∑ i, y i
      ∀ i, 0 ≤ y i ∧ 0 < t - y i ∧
        ∀ z : ℝ, 0 ≤ z → utility (c i) (t - y i) z ≤ utility (c i) (t - y i) (y i)
    0 < T ∧ (∑ i, x i)=T ∧ (∀ i, 0 < x i ↔ c i * T < 1) ∧ ∀ y, E y ↔ y=x := by
  classical
  intro R T x E
  let mass := fun t : ℝ => ∑ i, max 0 (1 - c i * t)
  have group (S : Finset I) (non : S.Nonempty) : 0 < ∑ i ∈ S, c i := sum_pos (fun i _ => pos i) non
  have ratio t (S : Finset I) (non : S.Nonempty) : R S ≤ t ↔ (∑ i ∈ S, (1 - c i * t)) ≤ 1 := by
    dsimp [R]; rw [div_le_iff₀ (group S non), sum_sub_distrib,← sum_mul]
    simp only [sum_const, nsmul_eq_mul, mul_one]; constructor <;> intro h <;> linarith
  have top S : R S ≤ T := le_sup' R (mem_univ S)
  have un : (univ : Finset I).Nonempty :=
    card_pos.mp (by simpa using (show 0 < Fintype.card I by omega))
  have pt : 0 < T := by
    apply lt_of_lt_of_le _ (top univ); dsimp [R]; apply div_pos _ (group _ un)
    exact sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card I by omega))
  have major t S : (∑ i ∈ S, (1 - c i * t)) ≤ mass t := by
    apply (sum_le_sum fun i (_ : i ∈ S) => le_max_right 0 (1 - c i * t)).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => le_max_left ..)
  have cut t : mass t=∑ i ∈ univ.filter (fun i => 0 < 1 - c i * t), (1 - c i * t) := by
    dsimp [mass]; rw [sum_filter]; apply sum_congr rfl; intro i _; split_ifs <;> grind
  have mT : mass T=1 := by
    apply le_antisymm
    · rw [cut]; by_cases s : (univ.filter (fun i => 0 < 1 - c i * T)).Nonempty
      · exact (ratio _ _ s).1 (top _)
      · rw [not_nonempty_iff_eq_empty.mp s, sum_empty]; norm_num
    · obtain ⟨S, _, e⟩ := exists_mem_eq_sup' univ_nonempty R
      change T=R S at e; have non : S.Nonempty := by
        by_contra! empty; rw [empty] at e; simp [R] at e; linarith
      have h := (div_eq_iff (group S non).ne').1 e.symm
      have g := major T S; rw [sum_sub_distrib,← sum_mul] at g
      simp only [sum_const, nsmul_eq_mul, mul_one] at g; linarith
  have sumx : (∑ i, x i)=T := by dsimp [x]; rw [← mul_sum]; change T * mass T=T; rw [mT, mul_one]
  have strict t (h : 0 < t) i : max 0 (1 - c i * t) < 1 :=
    max_lt zero_lt_one (by nlinarith [mul_pos (pos i) h])
  refine ⟨pt, sumx, fun i => by simp [x, pt, sub_pos], ?_⟩; intro y; constructor
  · intro ok; let t := ∑ i, y i
    obtain ⟨j, _⟩ := un
    have nz := (ok j).2.1
    have tp : 0 < t := by have v := (ok j).1; dsimp [t]; linarith
    have formula i : y i=t * max 0 (1 - c i * t) := by
      obtain ⟨ny, ph, best⟩ := ok i; have z := (reply _ _ _ (pos i) ph ny).1 best
      change y i=max 0 (t - y i + y i - c i * (t - y i + y i) ^ 2) at z
      rw [sub_add_cancel] at z; rw [mul_max_of_nonneg _ _ tp.le, mul_zero]
      convert z using 2; ring
    have mt : mass t=1 := by
      have z : (∑ i, y i)=t * mass t := by rw [mul_sum]; exact sum_congr rfl (fun i _ => formula i)
      change t=t * mass t at z
      exact (mul_left_cancel₀ tp.ne' (show t * 1=t * mass t by simpa using z)).symm
    have tt : T ≤ t := by
      apply sup'_le; intro S _; rcases S.eq_empty_or_nonempty with rfl|non
      · simpa [R] using tp.le
      · exact (ratio _ _ non).2 ((major t S).trans_eq mt)
    have same : t=T := by
      by_contra e; have lt := lt_of_le_of_ne tt (Ne.symm e)
      have has : ∃ i ∈ univ, 0 < max 0 (1 - c i * t) := by
        by_contra! no; have v := sum_nonpos no; change mass t ≤ 0 at v; linarith
      obtain ⟨i, mi, hit⟩ := has
      have each j (_ : j ∈ univ) : max 0 (1 - c j * t) ≤ max 0 (1 - c j * T) := by
        apply max_le_max_left; nlinarith [mul_nonneg (pos j).le (sub_nonneg.mpr tt)]
      have z : max 0 (1 - c i * t) < max 0 (1 - c i * T) := by
        have hi : 0 < 1 - c i * t := by simpa using hit
        rw [max_eq_right hi.le]; apply lt_of_lt_of_le _ (le_max_right ..)
        nlinarith [mul_pos (pos i) (sub_pos.mpr lt)]
      have h := sum_lt_sum each ⟨i, mi, z⟩; change mass t < mass T at h; linarith
    funext i; rw [formula, same]
  · rintro rfl i; rw [sumx]; have n : 0 ≤ x i := mul_nonneg pt.le (le_max_left ..)
    have smaller := mul_lt_mul_of_pos_left (strict T pt i) pt
    have ph : 0 < T - x i := by dsimp [x]; linarith
    refine ⟨n, ph, (reply _ _ _ (pos i) ph n).2 ?_⟩; rw [sub_add_cancel]
    dsimp [x]; rw [mul_max_of_nonneg _ _ pt.le, mul_zero]; congr 1; ring

end MathlibExt.GameTheory.LotteryContestCoalitions
