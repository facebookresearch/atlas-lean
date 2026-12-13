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

/-! # Designing crossovers in divisible procurement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SourcingCrossoverLadder
open Finset

/-- **Bill for splitting an order among active suppliers.** A finite roster $S$ of
used suppliers charges nonnegative setup fees $f_i$ and nonnegative coefficients $v_i$
times the square of each delivered quantity $x_i$. Each active supplier ships a
strictly positive real amount. Only quantities in the active roster count; there is
no restriction to single sourcing and no price discount for activating a second firm.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns the
comparison of feasible choices. The setup and variable cost terms are defined here. -/
def bill (f v x : ℕ → ℝ) (S : Finset ℕ) := ∑ i ∈ S, (f i + v i * (x i) ^ 2)

/-- **A prescribed ladder of demand thresholds can replace the entire supplier list.**
For any $n$ nonnegative and a positive demand bound $B$, prescribe $n$ positive,
nondecreasing thresholds at most $B$, indexed from zero. There are $n+1$ suppliers
with positive setup fees and positive quadratic coefficients. For every demand in
$(0,B]$, compare all exact deliveries split into positive amounts among active firms.
A feasible order is cheapest precisely when it uses one supplier $j$, every threshold
before $j$ is at most the demand, and every threshold from $j$ on is at least the
demand. In particular for strictly increasing thresholds the only tied best plans at
a threshold buy everything from one or the other adjacent supplier; no split ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
actions. The switching pattern with unrestricted splitting is constructed here. -/
theorem crossovers (n : ℕ) (B : ℝ) (bound : 0 < B) (t : ℕ → ℝ)
    (cuts : ∀ i < n, 0 < t i ∧ t i ≤ B) (order : MonotoneOn t (range n)) :
    ∃ f v : ℕ → ℝ, (∀ i≤n, 0<f i ∧ 0<v i) ∧ ∀ d ∈ Set.Ioc (0 : ℝ) B,
      let ok := fun (S : Finset ℕ) (x : ℕ → ℝ) => S ⊆ range (n + 1) ∧
        (∀ i ∈ S, 0<x i) ∧ (∑ i ∈ S, x i)=d
      ∀ S x, ok S x → ((∀ T y, ok T y → bill f v x S≤bill f v y T) ↔
        ∃ j, S={j} ∧ (∀ i < j, t i≤d) ∧ ∀ i, j ≤ i → i < n → d≤t i) := by
  classical
  let K := 1 + ((n : ℝ) + 1) * B ^ 2
  let f := fun i => K+∑ a ∈ range i, (t a) ^ 2
  let v := fun i : ℕ => (n : ℝ) + 1 - i
  have kp : 0<K := by dsimp [K]; positivity
  have fk i : K≤f i := le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))
  have vp i (hi : i≤n) : 0<v i := by
    dsimp [v]; have z : (i : ℝ)≤n := by exact_mod_cast hi
    linarith only [z]
  refine ⟨f, v, fun i hi => ⟨kp.trans_le (fk i), vp i hi⟩, ?_⟩
  intro d hd ok S x legal; let C := fun i => f i + v i * d ^ 2
  have step i : C (i + 1) - C i=(t i) ^ 2 - d ^ 2 := by
    dsimp [C, f, v]; rw [sum_range_succ]; push_cast; ring
  have two T y (h : ok T y) (big : 2≤T.card) : C 0<bill f v y T := by
    have low := sum_le_sum (s := T) (fun i hi =>
      (fk i).trans (le_add_of_nonneg_right (mul_nonneg
        (vp i (by simpa using h.1 hi)).le (sq_nonneg (y i)))))
    have z : (2 : ℝ)≤T.card := by exact_mod_cast big
    simp only [sum_const, nsmul_eq_mul] at low; dsimp [bill]; apply lt_of_lt_of_le _ low
    have sq : d ^ 2≤B ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd.2)
        (show 0≤B + d by linarith only [bound, hd.1])]
    have a := mul_nonneg (show 0≤(n : ℝ) + 1 by positivity) (sub_nonneg.mpr sq)
    have b := mul_nonneg kp.le (sub_nonneg.mpr z); dsimp [C, f, v]
    simp only [add_zero, Nat.cast_zero, sub_zero]; dsimp [K] at *; nlinarith only [a, b]
  have pure i (hi : i≤n) : ok {i} (fun _ => d) := by simpa [ok, hd.1] using hi
  have single T y (h : ok T y) (small : T.card<2) : ∃ i, T={i} := by
    apply card_eq_one.mp; have ne : T.Nonempty := by
      by_contra! no; have z := h.2.2; rw [no, sum_empty] at z; linarith only [hd.1, z]
    have z := card_pos.mpr ne; omega
  have val i y (h : ok {i} y) : bill f v y {i}=C i := by
    have q : y i=d := by simpa using h.2.2
    simp [bill, C, q]
  have smooth j (hj : j≤n) (left : ∀ i < j, t i≤d) (right : ∀ i, j ≤ i → i<n → d≤t i)
      i (hi : i≤n) : C j≤C i := by
    rcases le_or_gt j i with lo|lo
    · have chain (k : ℕ) (hk : j + k≤n) : C j≤C (j + k) := by
        induction k with
        | zero => simp
        | succ k ih =>
          have g := right (j + k) (by omega) (by omega)
          have m := mul_nonneg (sub_nonneg.mpr g) (show 0≤t (j + k) + d by linarith only [hd.1, g])
          apply (ih (by omega)).trans; change C (j + k)≤C ((j + k) + 1)
          nlinarith only [m, step (j + k)]
      have e : j + (i - j)=i := by omega
      simpa only [e] using chain (i - j) (by omega)
    · have slope a (ha : a<j) : C (a + 1)≤C a := by
        have g := left a ha; have ap := (cuts a (by omega)).1
        nlinarith only [step a, mul_nonneg (sub_nonneg.mpr g)
          (show 0≤d + t a by linarith only [hd.1, ap])]
      have chain (k : ℕ) (hk : i + k≤j) : C (i + k)≤C i := by
        induction k with
        | zero => simp
        | succ k ih => exact (slope (i + k) (by omega)).trans (ih (by omega))
      have e : i + (j - i)=j := by omega
      simpa only [e] using chain (j - i) (by omega)
  constructor
  · intro best; have small : S.card<2 := by
      by_contra! big; have w := best {0} _ (pure 0 (by omega))
      rw [val _ _ (pure 0 (by omega))] at w
      exact (two _ _ legal big).not_ge w
    obtain ⟨j, rfl⟩ := single _ _ legal small
    have jn : j≤n := by simpa using legal.1 (mem_singleton_self j)
    have low i (hi : i≤n) := best {i} _ (pure i hi)
    have opt i (hi : i≤n) : C j≤C i := by
      simpa only [val _ _ legal, val _ _ (pure i hi)] using low i hi
    refine ⟨j, rfl, ?_, ?_⟩
    · intro i ij; let k := j - 1; have succ : k + 1=j := by dsimp [k]; omega
      have nk : k<n := by omega
      have m := order (mem_range.mpr (by omega : i<n)) (mem_range.mpr nk) (by omega : i≤k)
      have c := step k; rw [succ] at c; by_contra! no
      have g := no.trans_le m
      nlinarith only [c, opt k (by omega),
        mul_pos (sub_pos.mpr g) (show 0<t k + d by linarith only [g, hd.1])]
    · intro i ji lim; have jlim : j<n := by omega
      have m := order (mem_range.mpr jlim) (mem_range.mpr lim) ji; by_contra! no
      have g := m.trans_lt no
      nlinarith only [step j, opt (j + 1) (by omega),
        mul_pos (sub_pos.mpr g) (add_pos hd.1 (cuts j jlim).1)]
  · rintro ⟨j, rfl, left, right⟩ T y h
    have jn : j≤n := by simpa using legal.1 (mem_singleton_self j)
    rw [val j x legal]; rcases le_or_gt 2 T.card with big|small
    · exact (smooth j jn left right 0 (by omega)).trans (two _ _ h big).le
    · obtain ⟨i, rfl⟩ := single _ _ h small; rw [val i y h]
      exact smooth j jn left right i (by simpa using h.1 (mem_singleton_self i))

end MathlibExt.GameTheory.SourcingCrossoverLadder
