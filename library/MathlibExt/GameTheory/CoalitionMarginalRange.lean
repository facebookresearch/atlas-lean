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

/-! # Marginal credits from partially observed coalition worths -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoalitionMarginalRange

open Finset

/-- **Monotone before-and-after worths.** Index predecessor coalitions by inclusion.
For a designated participant, $x(S)$ is the worth before entry and $y(S)$ the worth after
entry. Each function must be nondecreasing, each must respect its given interval, and
entry may not reduce worth. The definition also applies to any preordered set of contexts.
An exactly observed worth is represented by coincident interval endpoints.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, averages worth increments
at arrival. The incomplete-data completion model is defined here. -/
def Fits {P : Type*} [Preorder P] (l u L U x y : P → ℝ) := Monotone x ∧ Monotone y ∧
  (∀ i, x i ∈ Set.Icc (l i) (u i)) ∧ (∀ i, y i ∈ Set.Icc (L i) (U i)) ∧ ∀ i, x i ≤ y i

/-- **Sharp marginal-credit interval with simultaneous extremizers.** On a finite ordered
family of predecessor contexts, suppose all four bounds are nondecreasing. At each context
the before and after intervals are nonempty, and the after bounds dominate the corresponding
before bounds. For any nonnegative predecessor weights $w_i$, the possible total marginal
credits form a closed interval: sum $w_i\max(0,L_i-u_i)$ for its lower end and
$w_i(U_i-l_i)$ for its upper end. For normalized random-arrival weights these are average
credits. The same two completions work for every weight vector: use before and after values
$(u_i,\max(L_i,u_i))$ or $(l_i,U_i)$. Hence the average is determined exactly if the two
marginal bounds agree at every positive-weight context.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, gives the random-arrival
formula. The sharp range over monotone interval completions is proved here. -/
theorem range {P : Type*} [Preorder P] [Fintype P] (l u L U : P → ℝ)
    (ml : Monotone l) (mu : Monotone u) (mL : Monotone L) (mU : Monotone U)
    (low : ∀ i, l i ≤ u i) (high : ∀ i, L i ≤ U i) (layers : ∀ i, l i ≤ L i ∧ u i ≤ U i)
    (w : P → ℝ) (nw : ∀ i, 0 ≤ w i) :
    let a := fun i => max 0 (L i - u i); let b := fun i => U i - l i
    let score := fun (x y : P → ℝ) => ∑ i, w i * (y i - x i)
    let A := ∑ i, w i * a i; let B := ∑ i, w i * b i
    (∀ r : ℝ, (∃ x y, Fits l u L U x y ∧ score x y=r) ↔ r ∈ Set.Icc A B) ∧
      (A=B ↔ ∀ i, 0 < w i → a i=b i) := by
  classical
  intro a b score A B
  let v := fun i => max (L i) (u i)
  have mv : Monotone v := fun _ _ h => max_le_max (mL h) (mu h)
  have minFit : Fits l u L U u v := ⟨mu, mv, fun i => ⟨low i, le_rfl⟩,
    fun i => ⟨le_max_left .., max_le (high i) (layers i).2⟩, fun i => le_max_right ..⟩
  have maxFit : Fits l u L U l U := ⟨ml, mU, fun i => ⟨le_rfl, low i⟩,
    fun i => ⟨high i, le_rfl⟩, fun i => (layers i).1.trans (high i)⟩
  have av i : v i - u i=a i := by dsimp [v, a]; grind
  have bounds (x y) (f : Fits l u L U x y) i : a i ≤ y i - x i ∧ y i - x i ≤ b i := by
    obtain ⟨_, _, hx, hy, order⟩ := f; dsimp [a, b]
    exact ⟨max_le (sub_nonneg.mpr (order i)) (sub_le_sub (hy i).1 (hx i).2),
      sub_le_sub (hy i).2 (hx i).1⟩
  have ab i : a i ≤ b i := (bounds l U maxFit i).1
  have blend (t s x y : ℝ) (ht : t ∈ Set.Icc 0 1) (hx : s ≤ x) (hy : s ≤ y) :
      s ≤ (1 - t) * x + t * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx),
      mul_nonneg ht.1 (sub_nonneg.mpr hy)]
  constructor
  · intro r; constructor
    · rintro ⟨x, y, f, rfl⟩
      exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounds x y f i).1 (nw i),
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounds x y f i).2 (nw i)⟩
    · rintro ⟨lo, hi⟩
      by_cases eq : A=B
      · have e : A=r := le_antisymm lo (eq ▸ hi)
        exact ⟨u, v, minFit, by dsimp [score]; simp_rw [av]; exact e⟩
      have pos := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) eq)
      let t := (r - A) / (B - A)
      have ht : t ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr lo) pos.le,
        (div_le_one pos).2 (sub_le_sub_right hi A)⟩
      let M := fun (x y : P → ℝ) i => (1 - t) * x i + t * y i
      have order {f g : P → ℝ} (hf : Monotone f) (hg : Monotone g) : Monotone (M f g) :=
        fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (hf h) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (hg h) ht.1)
      have box (s S x y : ℝ) (hx : x ∈ Set.Icc s S) (hy : y ∈ Set.Icc s S) :
          (1 - t) * x + t * y ∈ Set.Icc s S := by
        refine ⟨blend t s x y ht hx.1 hy.1, ?_⟩
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2),
          mul_nonneg ht.1 (sub_nonneg.mpr hy.2)]
      refine ⟨M u l, M v U,⟨order mu ml, order mv mU,
        fun i => box _ _ _ _ (minFit.2.2.1 i) (maxFit.2.2.1 i),
        fun i => box _ _ _ _ (minFit.2.2.2.1 i) (maxFit.2.2.2.1 i), fun i => ?_⟩, ?_⟩
      · exact add_le_add (mul_le_mul_of_nonneg_left (minFit.2.2.2.2 i) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (maxFit.2.2.2.2 i) ht.1)
      · have row i : w i * (M v U i - M u l i)=(1 - t) * (w i * a i) + t * (w i * b i) := by
          dsimp [M, b]; rw [← av]; ring
        dsimp only [score]; simp_rw [row, sum_add_distrib,← mul_sum]; change (1 - t) * A + t * B=r
        linarith [div_mul_cancel₀ (r - A) pos.ne']
  · constructor
    · intro eq
      have zero : (∑ i, w i * (b i - a i))=0 := by simp_rw [mul_sub, sum_sub_distrib]; linarith
      have nn i := mul_nonneg (nw i) (sub_nonneg.mpr (ab i))
      have each := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).1 zero
      intro i pos; have e := (mul_eq_zero.mp (each i (mem_univ _))).resolve_left pos.ne'
      exact (sub_eq_zero.mp e).symm
    · intro h; apply sum_congr rfl; intro i _; rcases (nw i).eq_or_lt with k|k
      · simp [← k]
      · rw [h i k]

end MathlibExt.GameTheory.CoalitionMarginalRange
