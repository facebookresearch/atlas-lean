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

/-! # Capped contributions to a funded public project -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CappedPivotPool

open Finset

/-- **Total pivotal payment of a contribution pool.** Fix a public project whose total
reported benefit exceeds or equals its cost. Write $s$ for the excess of all benefits over
cost, including outsiders. The pool distributes a fixed contribution among its members,
without changing this excess. A member reporting $x_i$ pays $\max(0,x_i-s)$, and the pool
pays the sum. All reports and the excess are nonnegative in this interpretation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, pp. 271–272, gives the public project
and its pivotal payments. The pool objective is defined here. -/
def bill {I : Type*} [Fintype I] (s : ℝ) (x : I → ℝ) := ∑ i, max 0 (x i - s)

private theorem interpolate {I : Type*} [Fintype I] (l u : I → ℝ) (ord : ∀ i, l i ≤ u i)
    (A : ℝ) (low : (∑ i, l i) ≤ A) (high : A ≤ ∑ i, u i) :
    ∃ x : I → ℝ, (∀ i, x i ∈ Set.Icc (l i) (u i)) ∧ (∑ i, x i)=A := by
  let L := ∑ i, l i; let U := ∑ i, u i
  by_cases e : L=U
  · exact ⟨l, fun i => ⟨le_rfl, ord i⟩, le_antisymm low (high.trans e.ge)⟩
  have lt : L < U := lt_of_le_of_ne (low.trans high) e
  let t := (A - L) / (U - L)
  have pos : 0 ≤ t := div_nonneg (sub_nonneg.mpr low) (sub_pos.mpr lt).le
  have cap : t ≤ 1 := (div_le_one (sub_pos.mpr lt)).2 (sub_le_sub_right high _)
  refine ⟨fun i => l i + t * (u i - l i), fun i => ⟨?_, ?_⟩, ?_⟩
  · linarith [mul_nonneg pos (sub_nonneg.mpr (ord i))]
  · linarith [mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr (ord i))]
  · rw [sum_add_distrib,← mul_sum, sum_sub_distrib]; change L + t * (U - L)=A
    rw [div_mul_cancel₀ _ (sub_pos.mpr lt).ne']; ring

/-- **Minimum pool bill under participant-specific caps.** Let each of finitely many
members be able to report any real amount from zero through $u_i≥0$. Their required total
is $A$ between zero and the sum of the caps. For a funded project of surplus $s≥0$, put
$k_i=\min(u_i,s)$ and $K=\sum_i k_i$. The least total pivotal charge is
$\max(0,A-K)$. If $A≤K$, a feasible report attains it precisely when no member exceeds
its $k_i$; if $A≥K$, precisely when every member reaches its $k_i$. At the boundary all
members must report exactly $k_i$. The empty pool is allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, pp. 271–272, concerns individual
public-project payments. The constrained pooled minimum and equality cases are proved here. -/
theorem minimum {I : Type*} [Fintype I] (u : I → ℝ) (A s : ℝ) (nu : ∀ i, 0 ≤ u i)
    (ns : 0 ≤ s) (na : 0 ≤ A) (room : A ≤ ∑ i, u i) : let k := fun i => min (u i) s
    let K := ∑ i, k i; let fit := fun x : I → ℝ => (∀ i, x i ∈ Set.Icc 0 (u i)) ∧ (∑ i, x i)=A
    IsLeast {z : ℝ | ∃ x, fit x ∧ bill s x=z} (max 0 (A - K)) ∧
      ∀ x, fit x → (A ≤ K → (bill s x=max 0 (A - K) ↔ ∀ i, x i ≤ k i)) ∧
        (K ≤ A → (bill s x=max 0 (A - K) ↔ ∀ i, k i ≤ x i)) := by
  intro k K fit
  have kk i : 0 ≤ k i := le_min (nu i) ns
  have ku i : k i ≤ u i := min_le_left ..
  have ks i : k i ≤ s := min_le_right ..
  have data (x) (f : fit x) : bill s x=A - (∑ i, min (x i) (k i)) := by
    rw [← f.2,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    dsimp [k]; rw [← min_assoc, min_eq_left (f.1 i).2]; grind
  have bounds (x) (f : fit x) : max 0 (A - K) ≤ bill s x := by
    refine max_le (sum_nonneg fun i _ => le_max_left ..) ?_
    change A - K ≤ bill s x; rw [data x f]
    exact sub_le_sub_left (sum_le_sum fun i _ => min_le_right (x i) (k i)) A
  have zero (x) (f : fit x) : bill s x=0 ↔ ∀ i, x i ≤ k i := by
    dsimp [bill]; rw [sum_eq_zero_iff_of_nonneg (fun i _ => le_max_left ..)]
    simp only [mem_univ, true_implies]; constructor
    · intro h i; exact le_min (f.1 i).2 (by have z := h i; grind)
    · intro h i; exact max_eq_left (sub_nonpos.mpr ((h i).trans (ks i)))
  have large (x) (f : fit x) : bill s x=A - K ↔ ∀ i, k i ≤ x i := by
    rw [data x f]; constructor
    · intro eq; have z : (∑ i, (k i - min (x i) (k i)))=0 := by rw [sum_sub_distrib]; linarith
      have nn i : 0 ≤ k i - min (x i) (k i) := sub_nonneg.mpr (min_le_right ..)
      have each := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).1 z
      intro i; have w := each i (mem_univ i); grind
    · intro h; simp_rw [min_eq_right (h _)]; rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases le_total A K with le|le
    · obtain ⟨x, xx, total⟩ := interpolate (fun _ => 0) k kk A (by simpa using na) le
      have f : fit x := ⟨fun i => ⟨(xx i).1, (xx i).2.trans (ku i)⟩, total⟩
      exact ⟨x, f, by rw [max_eq_left (sub_nonpos.mpr le)]; exact (zero x f).2 fun i => (xx i).2⟩
    · obtain ⟨x, xx, total⟩ := interpolate k u ku A le room
      have f : fit x := ⟨fun i => ⟨(kk i).trans (xx i).1, (xx i).2⟩, total⟩
      exact ⟨x, f, by rw [max_eq_right (sub_nonneg.mpr le)]; exact (large x f).2 fun i => (xx i).1⟩
  · rintro _ ⟨x, f, rfl⟩; exact bounds x f
  · intro x f; constructor
    · intro le; rw [max_eq_left (sub_nonpos.mpr le)]; exact zero x f
    · intro le; rw [max_eq_right (sub_nonneg.mpr le)]; exact large x f

end MathlibExt.GameTheory.CappedPivotPool
