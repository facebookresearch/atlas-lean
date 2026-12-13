/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Guarantee pledges that survive a single absence -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GuaranteePledgeCeiling
open Finset

/-- **Cover available when one guarantor cannot pay.** Members post nonnegative
cash limits. When the named member is unavailable the pool can call on every other
member up to its own posted pledge. The total posted budget includes the unavailable
member; cash that can actually be called excludes it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares joint
and individual resources. The capped guarantee arrangement is specified here. -/
def cover {I : Type*} [Fintype I] (x : I → ℝ) (i : I) := (∑ j, x j) - x i

/-- **Equalizing the largest pledges uniquely minimizes the budget for single-absence cover.**
Let finitely many guarantors have nonnegative individual caps. Choose a nonnegative
ceiling reached by at least two distinct caps. Truncate each cap at that ceiling;
the insured amount is the sum of truncated caps less the ceiling. For every real
budget the minimum needed to guarantee this amount after any single absence is
the sum of the truncated caps, and only that schedule attains the minimum. If the
ceiling rises by a nonnegative amount without passing any cap strictly above it,
total posting grows by that increment times the number of caps strictly above the
old ceiling. If some cap still reaches the new ceiling, the exact least remaining
cover grows by one fewer increments and is attained by an absence at the ceiling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns joint value.
The uniqueness and the cost of marginal insurance are derived here. -/
theorem reserve {I : Type*} [Fintype I] (c : I → ℝ) (caps : ∀ i, 0 ≤ c i)
    (t : ℝ) (nn : 0 ≤ t) (active : ∃ i j : I, i ≠ j ∧ t ≤ c i ∧ t ≤ c j) :
    let w := fun s i => min (c i) s; let T := fun s => ∑ i, w s i; let K := fun s => T s - s
    let safe := fun x : I → ℝ => ∀ i, x i ∈ Set.Icc 0 (c i) ∧ K t≤cover x i
    (∀ B : ℝ, (∃ x, safe x ∧ (∑ i, x i)≤B) ↔ T t≤B) ∧
      (∀ x, safe x → ((∑ i, x i)=T t ↔ x=w t)) ∧
      ∀ e≥0, (∀ i, t<c i → t + e≤c i) → let m := ∑ i, if t<c i then (1 : ℝ) else 0
        T (t + e)=T t + m * e ∧ ((∃ i, t + e≤c i) →
          IsLeast (Set.range (cover (w (t + e)))) (K t + (m - 1) * e)) := by
  classical
  intro w T K safe; obtain ⟨a, b, ne, aa, bb⟩ := active
  have ok : safe (w t) := fun i => ⟨⟨le_min (caps i) nn, min_le_left ..⟩,
    sub_le_sub_left (min_le_right (c i) t) _⟩
  have unique x (hx : safe x) (cheap : (∑ i, x i)≤T t) : x=w t := by
    have le i : x i≤w t i := by
      have v := (hx i).2; dsimp [K, cover] at v; apply le_min (hx i).1.2; linarith only [v, cheap]
    let gap := fun i => w t i - x i
    have pos i : 0≤gap i := sub_nonneg.mpr (le i)
    have sumGap : ∑ i, gap i=T t - (∑ i, x i) := by dsimp [gap, T]; rw [sum_sub_distrib]
    have clear i (high : t≤c i) j (other : j≠i) : gap j=0 := by
      have m := (hx i).2; dsimp [cover, K] at m
      have one : w t i=t := min_eq_right high
      have total := sum_erase_add univ gap (mem_univ i); rw [sumGap] at total
      have h := single_le_sum (fun j (_ : j ∈ univ.erase i) => pos j)
        (mem_erase.mpr ⟨other, mem_univ j⟩)
      have e : gap i=t - x i := by dsimp [gap]; rw [one]
      exact le_antisymm (by linarith only [h, total, e, m]) (pos j)
    funext j; have z : gap j=0 := by
      by_cases eq : j=a; exacts [clear b bb j (eq ▸ ne), clear a aa j eq]
    exact (sub_eq_zero.mp z).symm
  refine ⟨?_, ?_, ?_⟩
  · intro B; constructor
    · rintro ⟨x, h, small⟩; by_contra no; have same := unique x h (small.trans (le_of_not_ge no))
      rw [same] at small; exact no small
    · exact fun enough => ⟨w t, ok, enough⟩
  · intro x hx; exact ⟨fun e => unique x hx e.le, fun e => e ▸ rfl⟩
  · intro e ep stay m
    have atom i : w (t + e) i=w t i + (if t<c i then (1 : ℝ) else 0) * e := by
      by_cases hot : t<c i
      · simp [w, hot, min_eq_right (stay i hot), min_eq_right hot.le]
      · have l := le_of_not_gt hot; have r : c i≤t + e := l.trans (le_add_of_nonneg_right ep)
        simp [w, hot, min_eq_left l, min_eq_left r]
    have delta : T (t + e)=T t + m * e := by
      dsimp [T, m]; simp_rw [atom]; rw [sum_add_distrib, sum_mul]
    refine ⟨delta, ?_⟩; rintro ⟨i, hi⟩
    have inc : K t + (m - 1) * e=K (t + e) := by dsimp [K]; rw [delta]; ring
    rw [inc]; refine ⟨⟨i, ?_⟩, ?_⟩
    · change T (t + e) - min (c i) (t + e)=T (t + e) - (t + e); rw [min_eq_right hi]
    · rintro z ⟨j, rfl⟩; exact sub_le_sub_left (min_le_right (c j) (t + e)) _

end MathlibExt.GameTheory.GuaranteePledgeCeiling
