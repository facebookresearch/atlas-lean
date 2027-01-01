/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Deadline-dependent tolerance for upgrading a weakest-link partnership -/

@[expose] public section
namespace MathlibExt.GameTheory.WeakestLinkTransition

/-- **Reachability by unilateral moves with bounded immediate loss.** Two levels lie
in the unit interval. Each partner gets their minimum minus half its own level. A move
changes only one level, and the mover may sacrifice at most $e$ relative to its payoff
immediately before that move. Staying is allowed. The initial levels are both zero;
the natural index counts moves and not simultaneous rounds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The technology and the per-move sacrifice bound are defined here. -/
def reaches (e : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, x, y => x=0 ∧ y=0
  | t + 1, x, y => x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ ∃ a b, reaches e t a b ∧
    ((y=b ∧ min a b - a / 2 ≤ min x y - x / 2 + e) ∨ (x=a ∧ min a b - b / 2 ≤ min x y - y / 2 + e))

/-- **The least single-move sacrifice falls quadratically with the coordination deadline.**
Both partners can reach full capability in $n+1$ moves from zero exactly when the
loss tolerance is at least $1/(n(n+1))$, for positive $n$. The lower bound includes
histories that wait, overshoot the other partner or lower an installed level. Tightness
uses moves that overtake the previous leader, followed by one final catch-up. It is
not enough simply to divide a one-unit jump into $n$ equally costly small upgrades.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests individual
deviations. The finite-time coordination barrier and its attaining path are proved here. -/
theorem deadline (n : ℕ) (time : 0 < n) (e : ℝ) :
    reaches e (n + 1) 1 1 ↔ 1 / ((n : ℝ) * (n + 1)) ≤ e := by
  have swap t x y (r : reaches e t x y) : reaches e t y x := by
    induction t generalizing x y with
    | zero => exact ⟨r.2, r.1⟩
    | succ t ih =>
      obtain ⟨hx, hy, a, b, prev, m⟩ := r
      refine ⟨hy, hx, b, a, ih _ _ prev, ?_⟩; rw [min_comm b a, min_comm y x]
      exact m.symm
  have delta (a b : ℝ) : min a b - a / 2=(b-|a - b|) / 2 := by
    rcases le_or_gt a b with l|l
    · rw [min_eq_left l, abs_of_nonpos (sub_nonpos.mpr l)]; ring
    · rw [min_eq_right l.le, abs_of_pos (sub_pos.mpr l)]; ring
  have bound t x y (r : reaches e t x y) : |x - y|≤2 * t * e ∧ max x y≤(t : ℝ) * (t + 1) * e := by
    induction t generalizing x y with
    | zero => obtain ⟨rfl, rfl⟩ := r; norm_num
    | succ t ih =>
      obtain ⟨_, _, a, b, prev, m⟩ := r; obtain ⟨dg, mg⟩ := ih _ _ prev
      have gap : |x - y|≤2 * ((t : ℝ) + 1) * e := by
        rcases m with ⟨rfl, z⟩|⟨rfl, z⟩
        · rw [delta, delta] at z; linarith only [dg, z]
        · rw [min_comm x b, min_comm x y, delta, delta, abs_sub_comm b x, abs_sub_comm y x] at z
          linarith only [dg, z]
      push_cast; refine ⟨gap, ?_⟩; apply max_le
      all_goals rcases m with ⟨l, _⟩|⟨l, _⟩ <;>
        linarith only [gap, (abs_le.mp gap).1, (abs_le.mp gap).2, le_max_left a b,
          le_max_right a b, mg, l, abs_nonneg (x - y)]
  let den := (n : ℝ) * (n + 1)
  have dp : 0<den := by dsimp [den]; positivity
  constructor
  · rintro ⟨_, _, a, b, prev, m⟩; apply (div_le_iff₀ dp).2; dsimp [den]
    have h := (bound _ _ _ prev).2; rcases m with ⟨l, _⟩|⟨l, _⟩ <;>
      linarith only [l, h, le_max_left a b, le_max_right a b]
  · intro enough; let p := 1 / den; have pp : 0<p := one_div_pos.mpr dp
    let f := fun j : ℕ => (j : ℝ) * (j + 1) * p
    have endpt : f n=1 := by change den * (1 / den)=1; field_simp
    have inc j : f (j + 1)=f j + 2 * ((j : ℝ) + 1) * p := by dsimp [f]; push_cast; ring
    have mono : Monotone f := monotone_nat_of_le_succ fun j => by
      rw [inc]; exact le_add_of_nonneg_right (by positivity)
    have range j (le : j≤n) : f j ∈ Set.Icc 0 1 :=
      ⟨by dsimp [f]; positivity, (mono le).trans_eq endpt⟩
    have build j (le : j≤n) : ∃ z, reaches e j (f j) z ∧ f j - z=2 * j * p := by
      induction j with
      | zero => exact ⟨0,⟨by simp [f], rfl⟩, by simp [f]⟩
      | succ j ih =>
        obtain ⟨z, path, gap⟩ := ih (by omega)
        have near : z≤f j := by have v := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) pp.le; linarith
        have up := mono (Nat.le_succ j)
        refine ⟨f j,⟨range _ le, range _ (by omega), z, f j, swap _ _ _ path, Or.inl ⟨rfl, ?_⟩⟩, ?_⟩
        · rw [min_eq_left near, min_eq_right up, inc]; change p≤e at enough
          linarith only [gap, enough]
        · rw [inc]; push_cast; ring
    obtain ⟨z, path, gap⟩ := build n le_rfl; rw [endpt] at path gap
    have le : z≤1 := by have v := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pp.le; linarith
    refine ⟨⟨zero_le_one, le_rfl⟩,⟨zero_le_one, le_rfl⟩, 1, z, path, Or.inr ⟨rfl, ?_⟩⟩
    rw [min_eq_right le, min_self]; linarith

end MathlibExt.GameTheory.WeakestLinkTransition
