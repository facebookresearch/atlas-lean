/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private lemma fourth_one {A : Type*} [Fintype A] [Nonempty A] (X Y : A → ℝ) (u v : ℝ)
    (eq : ∀ k : ℕ, k ≤ 3 → (𝔼 a, X a^k) = 𝔼 a, Y a^k) :
    (𝔼 a, (u+v*Y a)^4)-(𝔼 a, (u+v*X a)^4) = v^4*((𝔼 a,Y a^4)-(𝔼 a,X a^4)) := by
  have expand t : (u+v*t)^4 = u^4 + (4*u^3*v)*t^1 + (6*u^2*v^2)*t^2 +
      (4*u*v^3)*t^3 + v^4*t^4 := by ring
  simp only [expand,expect_add_distrib, ← mul_expect,Fintype.expect_const,eq 1 (by decide),
    eq 2 (by decide),eq 3 (by decide)]; ring

/-- **Exact fourth-moment change along a multilinear replacement sequence.**
Let a real score on $n$ coordinates be affine in each coordinate separately. Independently
at each position sample a uniform seed from a finite nonempty alphabet. Two real generators
at that position have matching moments through order three. Replace the generators from
left to right. The change in the score's fourth moment is the sum, over positions, of the
new minus old fourth input moment times the mean fourth power of the score's slope in that
coordinate, evaluated with earlier generators new and later generators old. In particular
matching fourth moments make the full fourth moments agree; no boundedness or symmetry
of the generated values is required beyond finiteness of the seed alphabet.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The Basic Invariance Principle and (11.29)–(11.30), pp. 359–361, use
coordinate replacement and matching moments to bound smooth-test errors. The exact signed
fourth-moment identity for the finite replacement sequence is proved here. -/
theorem fourth_moment_replacement {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (X Y : Fin n → A → ℝ) (F : (Fin n → ℝ) → ℝ)
    (aff : ∀ x i t, F (Function.update x i t) = F (Function.update x i 0) +
      (F (Function.update x i 1) - F (Function.update x i 0)) * t)
    (eq : ∀ i (k : ℕ), k ≤ 3 → (𝔼 a, X i a ^ k) = 𝔼 a, Y i a ^ k) :
    let H := fun (t : ℕ) (w : Fin n → A) (i : Fin n) => if i.val<t then Y i (w i) else X i (w i)
    let slope := fun (i : Fin n) w =>
      F (Function.update (H i w) i 1) - F (Function.update (H i w) i 0)
    (𝔼 w : Fin n → A, F (fun i => Y i (w i))^4)-(𝔼 w : Fin n → A, F (fun i => X i (w i))^4) =
      ∑ i : Fin n, ((𝔼 a,Y i a^4)-(𝔼 a,X i a^4))*(𝔼 w,slope i w^4) := by
  classical
  intro H slope
  let M t := 𝔼 w, F (H t w)^4
  have step (i : Fin n) : M (i.val+1)-M i.val =
      ((𝔼 a,Y i a^4)-(𝔼 a,X i a^4))*(𝔼 w,slope i w^4) := by
    let e := Equiv.piSplitAt i (fun _ : Fin n => A)
    let base (w : (j : {j : Fin n // j ≠ i}) → A) := H i.val (e.symm (Classical.arbitrary A,w))
    have view (w) (a : A) (t : ℕ) (caseT : t=i.val ∨ t=i.val+1) :
        H t (e.symm (a,w)) = Function.update (base w) i (if i.val<t then Y i a else X i a) := by
      funext j; by_cases h : j=i
      · subst j; simp [H,e,Equiv.piSplitAt]
      · have cond : j.val<t ↔ j.val<i.val := by
          rcases caseT with rfl|rfl <;> have := Fin.val_ne_of_ne h <;> omega
        simp [base,H,e,Equiv.piSplitAt,h,cond]
    have integrate (G : (Fin n → A) → ℝ) : (𝔼 w,G w) = 𝔼 w, 𝔼 a, G (e.symm (a,w)) := by
      rw [← Fintype.expect_equiv e.symm (fun p => G (e.symm p)) G (fun _ => rfl),
        ← univ_product_univ,expect_product,expect_comm]
    dsimp only [M]
    rw [integrate (fun w => F (H (i.val+1) w)^4),integrate (fun w => F (H i.val w)^4),
      integrate (fun w => slope i w^4), ← expect_sub_distrib, mul_expect]
    apply expect_congr rfl; intro w _
    simp only [slope,view _ _ _ (Or.inl rfl),view _ _ _ (Or.inr rfl),Nat.lt_irrefl,
      Nat.lt_succ_self,ite_true,ite_false,Function.update_idem,Fintype.expect_const]
    let u := F (Function.update (base w) i 0)
    let v := F (Function.update (base w) i 1)-u
    have eval (t : ℝ) : F (Function.update (base w) i t) = u+v*t := aff (base w) i t
    calc _ = (𝔼 a, (u+v*Y i a)^4)-(𝔼 a,(u+v*X i a)^4) := by simp only [← eval]
         _ = _ := (fourth_one _ _ u v (eq i)).trans (mul_comm ..)
  have ends : (∑ i : Fin n, (M (i.val+1)-M i.val)) = M n-M 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => M (k+1)-M k),sum_range_sub]
  simp_rw [← step]; rw [ends]; simp [M,H]

end MathlibExt.Complexity
