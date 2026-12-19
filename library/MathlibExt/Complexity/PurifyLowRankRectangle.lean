/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Matrix Submodule Protocol

/-- **Removing sparse errors in a communication matrix.** Let a zero-one matrix have finite
row and column sets and real rank at most $r$. If the total number of ones is at most
$1/(4r)$ of its area for $r>0$, there are at least half of the rows and half of the columns
whose Cartesian product contains no ones. The inequality below also permits $r=0$, in
which case the hypothesis on the number of ones is vacuous.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
S. Lovett, [*Communication is bounded by root of rank*](https://arxiv.org/abs/1306.1877v2),
October 2013, Claim 4.1, p. 6, gives a monochromatic subrectangle of at least one eighth of
the area for a sign matrix of rank r whose mean on the rectangle is at least 1−1/(2r). The
separate half-size row and column bounds for sparse zero-one matrices, including rank zero,
are proved here. -/
theorem purify_low_rank_rectangle {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (r : ℕ) (rank : (commMatrix ℝ f).rank ≤ r)
    (sparse : 4 * r * (∑ x, (univ.filter fun y => f x y).card) ≤ Fintype.card X * Fintype.card Y) :
    ∃ A : Finset X, ∃ B : Finset Y, Fintype.card X ≤ 2 * A.card ∧ Fintype.card Y ≤ 2 * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, f x y = false := by
  classical
  let E (x : X) := univ.filter fun y => f x y = true
  let A := univ.filter fun x => 2*r*(E x).card ≤ Fintype.card Y
  have rows : Fintype.card X ≤ 2 * A.card := by
    by_contra! bad
    have sz := card_compl_add_card A
    have ne : Aᶜ.Nonempty := card_pos.mp (by omega)
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => show Fintype.card Y < 2*r*(E x).card from
      Nat.lt_of_not_le fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩))
    simp only [sum_const,nsmul_eq_mul, ← mul_sum] at strict
    have le := sum_le_univ_sum_of_nonneg (s := Aᶜ) (f := fun x => (E x).card)
      (fun _ => Nat.zero_le _)
    change 4*r*(∑ x, (E x).card) ≤ _ at sparse
    have bigger : Fintype.card X ≤ 2*Aᶜ.card := by omega
    nlinarith [Nat.mul_le_mul_right (Fintype.card Y) bigger,Nat.mul_le_mul_left (4*r) le]
  let M := (commMatrix ℝ f).submatrix (Subtype.val : A → X) id
  have dim : M.rank ≤ r := (Matrix.rank_submatrix_le _ _ _).trans rank
  have ex := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.row)
  rw [← M.rank_eq_finrank_span_row] at ex
  obtain ⟨basis,hb,span,_⟩ := ex
  choose pick hp using hb
  let removed := univ.biUnion fun i => E (pick i).val
  have maxrow (i) : 2*r*(E (pick i).val).card ≤ Fintype.card Y :=
    (mem_filter.mp (pick i).property).2
  have cols : Fintype.card Y ≤ 2 * removedᶜ.card := by
    have sz := card_compl_add_card removed
    have le : removed.card ≤ ∑ i, (E (pick i).val).card := card_biUnion_le
    have count := sum_le_sum (s := univ) (fun i _ => maxrow i)
    simp only [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at count
    by_cases h : r = 0
    · have rd : M.rank = 0 := by omega
      have empty : removed = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro y hy
        obtain ⟨i,_,_⟩ := mem_biUnion.mp hy; have := i.isLt; omega
      simp only [empty,compl_empty,card_univ]; omega
    · have scale := Nat.mul_le_mul_left (2*r) le
      have ub := Nat.mul_le_mul_right (Fintype.card Y) dim
      have h' : r*(2*removed.card) ≤ r*Fintype.card Y := by nlinarith only [scale,count,ub]
      have := Nat.le_of_mul_le_mul_left h' (Nat.pos_of_ne_zero h); omega
  refine ⟨A,removedᶜ,rows,cols,?_⟩
  intro x hx y hy; let a : A := ⟨x,hx⟩
  have hy' (i) : basis i y = 0 := by
    rw [← hp i]; change (if f (pick i).val y then (1:ℝ) else 0) = 0
    have no : ¬ f (pick i).val y = true := fun h => mem_compl.mp hy
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    simp [no]
  have inc : M.row a ∈ Submodule.span ℝ (Set.range basis) := by
    rw [span]; exact subset_span ⟨a,rfl⟩
  have vanish : ∀ z ∈ Submodule.span ℝ (Set.range basis), z y = 0 := by
    intro z hz; induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; exact hy' i
    | zero => rfl
    | add _ _ _ _ ih jh => simp [ih,jh]
    | smul _ _ _ ih => simp [ih]
  have eq := vanish _ inc; change (if f x y then (1:ℝ) else 0) = 0 at eq
  cases h : f x y <;> simp_all

end MathlibExt.Computability.CommunicationComplexity
