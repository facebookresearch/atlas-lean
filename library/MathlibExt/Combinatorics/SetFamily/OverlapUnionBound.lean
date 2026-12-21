/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Finite unions controlled by the number of pair overlaps -/

@[expose] public section

namespace Finset
namespace OverlapBound

variable {α : Type*} [DecidableEq α]

/-- **Pair-overlap count for an indexed family of sets.** For a finite list of finite sets,
add the cardinalities of the intersections of all pairs in different list positions, counting
each unordered pair of positions once. Equal sets in different positions remain distinct
members of the family. The empty family and a one-set family have count zero.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 18.34, pp. 376–377,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the pair-intersection sum. -/
def pairOverlap : List (Finset α) → ℕ
  | [] => 0
  | S :: A => (A.map fun T => (S ∩ T).card).sum + pairOverlap A

private def hits (x : α) : List (Finset α) → ℕ
  | [] => 0
  | S :: A => (if x ∈ S then 1 else 0) + hits x A

private theorem sum_hits (U : Finset α) (A : List (Finset α)) :
    ∑ x ∈ U, hits x A = (A.map fun T => (U ∩ T).card).sum := by
  induction A with
  | nil => simp [hits]
  | cons S A ih => simp [hits, Finset.sum_add_distrib, ih]

private theorem mass_on (U : Finset α) (A : List (Finset α)) (h : ∀ S ∈ A, S ⊆ U) :
    ∑ x ∈ U, hits x A = (A.map card).sum := by
  rw [sum_hits]; congr 1
  exact List.map_congr_left fun S hS => by simp [inter_eq_right.mpr (h S hS)]

private theorem square_hits (U : Finset α) (A : List (Finset α)) (h : ∀ S ∈ A, S ⊆ U) :
    ∑ x ∈ U, (hits x A)^2 = (A.map card).sum + 2 * pairOverlap A := by
  induction A with
  | nil => simp [hits, pairOverlap]
  | cons S A ih =>
    have hs : S ⊆ U := h S (by simp)
    specialize ih (fun T hT => h T (by simp [hT]))
    have expand (x : α) : (hits x (S::A))^2 = (hits x A)^2 +
        2 * (if x ∈ S then hits x A else 0) + (if x ∈ S then 1 else 0) := by
      by_cases hx : x ∈ S <;> simp [hits, hx]; ring
    simp_rw [expand]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ih, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hs, sum_hits]
    simp [inter_eq_right.mpr hs, pairOverlap]; omega

/-- **A union lower bound from the first two incidence counts.** Take a finite list of finite
sets, let $u$ be the cardinality of their union, $m$ the sum of their individual cardinalities,
and $p$ the total intersection size over unordered pairs of distinct positions. Then
$m^2\le u(m+2p)$. No assumption about triples or about distinctness of sets is needed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 18.34, pp. 376–377,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the union estimate under bounded
overlap. The division-free second-moment form is proved here. -/
theorem mass_sq_le_union_mul (A : List (Finset α)) :
    (A.map Finset.card).sum ^ 2 ≤ (A.toFinset.biUnion id).card *
      ((A.map Finset.card).sum + 2 * pairOverlap A) := by
  let U := A.toFinset.biUnion id
  have h : ∀ S ∈ A, S ⊆ U := fun S hS x hx => mem_biUnion.mpr ⟨S, List.mem_toFinset.mpr hS, hx⟩
  have hcs := sum_mul_sq_le_sq_mul_sq U (fun _ => 1) (fun x => hits x A)
  simpa [mass_on U A h, square_hits U A h] using hcs

/-- **Bounded pair intersections force a large union.** In a finite list of finite sets,
write $u$ for union size, $m$ for total size before deduplication and $p$ for the sum of
intersection sizes over pairs of different list positions. If $p\le Cm$ for a natural
number $C$, then $m\le(2C+1)u$. In particular $m\le4Cu$ when $C\ge1$. The first inequality
also covers $C=0$, including empty families.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 18.34, pp. 376–377,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the factor $4C$ when $C>0$.
The sharper $2C+1$ bound is proved here. -/
theorem mass_le_of_overlap_le (A : List (Finset α)) (C : ℕ)
    (h : pairOverlap A ≤ C * (A.map Finset.card).sum) :
    (A.map Finset.card).sum ≤ (2*C+1) * (A.toFinset.biUnion id).card ∧
      (0 < C → (A.map Finset.card).sum ≤ 4*C*(A.toFinset.biUnion id).card) := by
  let m := (A.map Finset.card).sum
  let u := (A.toFinset.biUnion id).card
  change m ≤ (2*C+1)*u ∧ (0 < C → m ≤ 4*C*u)
  change pairOverlap A ≤ C*m at h
  have core : m^2 ≤ u*(m+2*pairOverlap A) := mass_sq_le_union_mul A
  have bound : m ≤ (2*C+1)*u := by
    by_cases hm : m = 0
    · simp [hm]
    · apply Nat.le_of_mul_le_mul_right (a := m)
      · calc m*m = m^2 := by ring
             _ ≤ u*(m+2*pairOverlap A) := core
             _ ≤ u*(m+2*(C*m)) := Nat.mul_le_mul_left _ (by omega)
             _ = (2*C+1)*u*m := by ring
      · omega
  exact ⟨bound, fun hc => bound.trans (Nat.mul_le_mul_right u (by omega))⟩

end OverlapBound
end Finset
