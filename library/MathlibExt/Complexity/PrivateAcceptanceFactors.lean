/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.NewmanPrivateCoins
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol Matrix

/-- **Nonnegative factors for a private-coin acceptance table.**
Consider a binary communication tree with arbitrary row inputs, finitely many column inputs,
and two finite private seed sets. The seeds are drawn independently and uniformly. Its
acceptance table has a nonnegative real factorization with at most $2^d$ intermediate
indices, where $d$ is worst-case tree depth. In particular the ordinary real matrix rank is
at most $2^d$. The entries are successive seed averages of the acceptance indicator; if a
seed set is empty that average is zero.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
Y. Faenza, S. Fiorini, R. Grappe and H. R. Tiwary, [*Extended formulations, nonnegative
factorizations, and randomized communication protocols*](https://arxiv.org/abs/1105.4127v3),
May 2013, Theorem 2, p. 7, bounds the nonnegative rank of a finite matrix computed in
expectation by two to the protocol-cost power. Here the output is an acceptance bit, the
private seeds are finite and independent, and the construction also permits arbitrary row
input types. The stated factorization and ordinary rank bound are proved here. -/
theorem private_acceptance_factors {X Y A B : Type*} [Fintype A] [Fintype B] [Fintype Y]
    (p : Protocol (X × A) (Y × B)) :
    let M : Matrix X Y ℝ := fun x y => 𝔼 a, 𝔼 b, if p.eval (x,a) (y,b) then (1:ℝ) else 0
    (∃ (r : ℕ) (U : Matrix X (Fin r) ℝ) (V : Matrix (Fin r) Y ℝ),
      r ≤ 2^p.depth ∧ (∀ x i, 0 ≤ U x i) ∧ (∀ i y, 0 ≤ V i y) ∧ M = U*V) ∧
      M.rank ≤ 2^p.depth := by
  classical
  intro M
  let L := p.leaves
  let R (x : X × A) (t : L) : ℝ := if ∃ y, p.transcript x y=t.val then 1 else 0
  let C (t : L) (y : Y × B) : ℝ := if ∃ x, p.transcript x y=t.val ∧ p.eval x y=true then 1 else 0
  have part x y : (if p.eval x y then (1:ℝ) else 0) = ∑ t : L, R x t*C t y := by
    let u : L := ⟨p.transcript x y,p.transcript_mem_leaves x y⟩
    rw [sum_eq_single u]
    · have row : ∃ v, p.transcript x v = u.val := ⟨y,rfl⟩
      have col : (∃ v, p.transcript v y=u.val ∧ p.eval v y=true) ↔ p.eval x y=true := by
        constructor
        · rintro ⟨v,e,h⟩; exact (p.eval_eq_of_transcript_eq e).symm.trans h
        · exact fun h => ⟨x,rfl,h⟩
      simp only [R,C,ite_eq_left row,col,one_mul]
    · intro t _ ne; dsimp only [R,C]; split
      · rename_i rv; split
        · rename_i cv; obtain ⟨w,hw,_⟩ := cv
          exact (ne (Subtype.ext ((p.transcript_eq_iff _ _ _).mpr ⟨rv,w,hw⟩).symm)).elim
        · simp
      · simp
    · simp
  let e := Fintype.equivFin L
  let U : Matrix X (Fin (Fintype.card L)) ℝ := fun x i => 𝔼 a, R (x,a) (e.symm i)
  let V : Matrix (Fin (Fintype.card L)) Y ℝ := fun i y => 𝔼 b, C (e.symm i) (y,b)
  have factor : M=U*V := by
    ext x y; dsimp only [M,Matrix.mul_apply]; simp_rw [part,expect_sum_comm, ← mul_expect,
      ← expect_mul]; exact Fintype.sum_equiv e _ _ (fun _ => by simp [U,V])
  have count : Fintype.card L ≤ 2^p.depth := by simpa [L] using p.card_leaves_le
  refine ⟨⟨_,U,V,count,?_,?_,factor⟩,?_⟩
  · intro x i; apply expect_nonneg; intro a _; dsimp [R]; split <;> norm_num
  · intro i y; apply expect_nonneg; intro b _; dsimp [C]; split <;> norm_num
  · rw [factor]
    exact (rank_mul_le_left _ _).trans (U.rank_le_card_width.trans (by simpa using count))

end MathlibExt.Computability.CommunicationComplexity
