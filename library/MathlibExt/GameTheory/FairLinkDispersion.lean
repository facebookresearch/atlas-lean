/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Dispersion of expected fair-link charges -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FairLinkDispersion

/-- **Expected unit-cost share with two uncertain co-users.** One player always uses a
link of cost one. There are $k$ further users plus two independently active users whose
probabilities are $u,v∈[0,1]$. Split the cost equally among everyone using the link. Each
of the four activity patterns therefore charges the fixed player the reciprocal of its
total number of users.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.2, p. 157, splits an edge cost among its
users. The independent participation experiment is defined here. -/
def share (k : ℕ) (u v : ℝ) :=
  (1 - u) * (1 - v) / ((k : ℝ) + 1) + (u * (1 - v) + (1 - u) * v) / ((k : ℝ) + 2)+
    u * v / ((k : ℝ) + 3)

private theorem compare (k : ℕ) (a b u v : ℝ) (same : a + b = u + v) :
    share k a b - share k u v = (a * b - u * v) * (2 / (((k : ℝ) + 1) * (k + 2) * (k + 3))) := by
  have e : b=u + v - a := by linarith
  rw [e]; dsimp [share]; field_simp; ring

/-- **Sharp dispersion premium at a fixed total participation rate.** The background count
may be random with a finite probability law independent of the two users. Write $s=u+v$
and $C$ for the expectation of $2/((k+1)(k+2)(k+3))$ under that law. Among all feasible
probability pairs with sum $s$, the fixed player's bill is largest at $(s/2,s/2)$ and least
at $(l,h)$ or $(h,l)$, with $l=\max(0,s-1)$ and $h=\min(1,s)$. Equalizing the pair raises
the bill by exactly $C(u-v)^2/4$. Departing from an endpoint raises it by $C(u-l)(h-u)$.
Those are the only equality cases, including at $s=0,2$ when they coincide.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.2, p. 157, defines fair link payments.
The fixed-sum range and dispersion premium for two independent users are proved here. -/
theorem premium {I : Type*} [Fintype I] (k : I → ℕ) (p : I → ℝ) (np : ∀ i, 0 ≤ p i)
    (mass : (∑ i, p i) = 1) (s : ℝ) (hs : s ∈ Set.Icc 0 2) :
    let cost := fun u v => ∑ i, p i * share (k i) u v
    let C := ∑ i, p i * (2 / (((k i : ℝ) + 1) * (k i + 2) * (k i + 3)))
    let l := max 0 (s - 1); let h := min 1 s
    let feasible := fun u v : ℝ => u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧ u + v=s
    0<C ∧ feasible l h ∧ feasible (s / 2) (s / 2) ∧ ∀ u v, feasible u v →
      cost (s / 2) (s / 2) - cost u v=C * (u - v) ^ 2 / 4 ∧
      cost u v - cost l h=C * (u - l) * (h - u) ∧
      (cost u v=cost (s / 2) (s / 2) ↔ u=v) ∧ (cost u v=cost l h ↔ u=l ∨ u=h) := by
  intro cost C l h feasible
  have pos : 0<C := by
    have e : ∃ j, 0 < p j := by
      by_contra! no
      have z i := le_antisymm (no i) (np i); simp_rw [z, Finset.sum_const_zero] at mass
      norm_num at mass
    obtain ⟨j, pj⟩ := e
    apply lt_of_lt_of_le (b := p j * (2 / (((k j : ℝ) + 1) * (k j + 2) * (k j + 3))))
      (by positivity)
    have term (i) : 0 ≤ p i * (2 / (((k i : ℝ) + 1) * (k i + 2) * (k i + 3))) :=
      mul_nonneg (np i) (by positivity)
    exact Finset.single_le_sum (fun i _ => term i) (Finset.mem_univ j)
  have interval : feasible l h := by dsimp [feasible, l, h]; grind
  have middle : feasible (s / 2) (s / 2) := by dsimp [feasible]; grind
  have diff (a b u v : ℝ) (eq : a + b=u + v) : cost a b - cost u v=(a * b - u * v) * C := by
    dsimp [cost, C]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]; apply Finset.sum_congr rfl
    intro i _; rw [← mul_sub, compare _ _ _ _ _ eq]; ring
  refine ⟨pos, interval, middle, ?_⟩; rintro u v ⟨ur, vr, eq⟩
  have lo : l ≤ u := by dsimp [l]; exact max_le ur.1 (by linarith [vr.2])
  have hi : u ≤ h := by dsimp [h]; exact le_min ur.2 (by linarith [vr.1])
  have a : cost (s / 2) (s / 2) - cost u v=C * (u - v) ^ 2 / 4 := by
    rw [diff _ _ _ _ (middle.2.2.trans eq.symm),← eq]; ring
  have b : cost u v - cost l h=C * (u - l) * (h - u) := by
    rw [diff _ _ _ _ (eq.trans interval.2.2.symm)]; have sum := interval.2.2
    have vv : v=l + h - u := by linarith
    rw [vv]; ring
  refine ⟨a, b,⟨?_, ?_⟩,⟨?_, ?_⟩⟩
  · intro e; have z : C * (u - v) ^ 2=0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left pos.ne'))
  · rintro rfl; simp at a; linarith
  · intro e; by_contra! no; rcases no with ⟨x, y⟩
    have zl := sub_pos.mpr (lt_of_le_of_ne lo (Ne.symm x))
    have zh := sub_pos.mpr (lt_of_le_of_ne hi y)
    linarith [mul_pos (mul_pos pos zl) zh]
  · rintro (e|e) <;> rw [e] at b ⊢ <;> simp at b <;> linarith

end MathlibExt.GameTheory.FairLinkDispersion
