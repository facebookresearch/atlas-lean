/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.BoruvkaHalving
import MathlibExt.Probability.WignerSemicircle.WalkBounds

/-!
# A sixteenth moment estimate

In the moment expansion a tuple either has an entry occurring just once,
or uses at most eight distinct entries. We count the latter tuples with
`MathlibExt.Probability.WignerSemicircle.card_filter_card_image_le`.
-/

public section

open Finset

namespace MathlibExt.NumberTheory.SquarefreeBinomial

variable {α : Type} [Fintype α]

omit [Fintype α] in
/-- Apply `boruvka_halving` to a choice of one representative per value. -/
private lemma isolated [DecidableEq α] {f : Fin 16 → α} (h : 8 < (univ.image f).card) :
    ∃ i, ∀ j, j ≠ i → f j ≠ f i := by
  by_contra! hn
  let g := Function.invFun f ∘ f
  have hg := boruvka_halving g (by
    intro i
    obtain ⟨j, hj, he⟩ := hn i
    exact ⟨j, hj, congrArg (Function.invFun f) he⟩)
  have hs : univ.image f ⊆ (univ.image g).image f := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨g i, mem_image_of_mem g hi, Function.invFun_eq ⟨i, rfl⟩⟩
  have hc := (card_le_card hs).trans card_image_le
  rw [Fintype.card_fin] at hg
  omega

/-- The bound from `MathlibExt.Probability.WignerSemicircle.card_filter_card_image_le`
with 16 arguments and at most eight values, relabeled by a finite equivalence. -/
private lemma few_values (α : Type) [Fintype α] [DecidableEq α] :
    (univ.filter (fun f : Fin 16 → α => (univ.image f).card ≤ 8)).card ≤
      Fintype.card α ^ 8 * (2 ^ 8 * 8 ^ 16) := by
  cases isEmpty_or_nonempty α
  · simp
  let e := Fintype.equivFin α
  have h := MathlibExt.Probability.WignerSemicircle.card_filter_card_image_le 16 (Fintype.card α) 8
  refine le_trans ?_ (h.trans ?_)
  · apply card_le_card_of_injOn (fun f => e ∘ f)
    · intro f hf
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      dsimp only
      rw [← image_image, card_image_of_injective _ e.injective]
      exact (mem_filter.mp hf).2
    · intro f _ g _ he
      exact funext fun i => e.injective (congrFun he i)
  · have hp := Fintype.card_pos (α := α)
    calc
      _ ≤ (Fintype.card α * 2) ^ 8 * 8 ^ 16 := by gcongr; omega
      _ = _ := by ring

/-- Let `w` be a family indexed by a finite type, bounded in absolute value
by three. Suppose that for any 16-tuple having a singleton entry the sum
of the corresponding products over `n < N` is at most `E ≥ 0`. Then the
sixteenth moment is bounded by the total of these errors and a term for
tuples with at most eight values. -/
theorem tuple_moment (w : α → ℕ → ℝ) (N : ℕ) {E : ℝ} (he : 0 ≤ E)
    (hw : ∀ i n, |w i n| ≤ 3)
    (hs : ∀ f : Fin 16 → α, ∀ i, (∀ j, j ≠ i → f j ≠ f i) →
      ∑ n ∈ range N, ∏ j, w (f j) n ≤ E) :
    ∑ n ∈ range N, (∑ i, w i n) ^ 16 ≤
      (Fintype.card α : ℝ) ^ 16 * E +
        ((Fintype.card α : ℝ) ^ 8 * (2 ^ 8 * 8 ^ 16)) * (N * (3 : ℝ) ^ 16) := by
  classical
  let F (f : Fin 16 → α) := ∑ n ∈ range N, ∏ i, w (f i) n
  let good (f : Fin 16 → α) := (univ.image f).card ≤ 8
  have h (f : Fin 16 → α) (_ : f ∈ univ) :
      F f ≤ E + if good f then N * (3 : ℝ) ^ 16 else 0 := by
    split
    · refine le_add_of_nonneg_of_le he ?_
      rw [← card_range N, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun n _ => (le_abs_self _).trans ?_
      rw [abs_prod]
      simpa using Finset.prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg (w (f i) n))
        (fun i _ => hw (f i) n)
    next hn =>
      obtain ⟨i, hi⟩ := isolated (f := f) (lt_of_not_ge hn)
      rw [add_zero]
      exact hs f i hi
  simp_rw [Fintype.sum_pow (fun i => w i _) 16]
  rw [sum_comm]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast few_values α

end MathlibExt.NumberTheory.SquarefreeBinomial
