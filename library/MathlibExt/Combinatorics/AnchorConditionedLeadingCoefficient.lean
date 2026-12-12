/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Conditional output support for exact-degree polynomial hashing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, polynomial evaluation families, pp. 72–73. Vadhan uses bounded-degree polynomial
evaluations for independence. The exact-degree exclusion and transport after fixing anchors are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AnchorConditionedLeadingCoefficient
open Polynomial Finset
variable {F : Type*} [Field F]

/-- **Anchor-preserving one-parameter hash extensions.** Start with an interpolating
polynomial and add a scalar multiple of the product of one monic linear factor for each
anchored key. This leaves every stored anchor value unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, polynomial evaluation families, pp. 72–73. Vadhan uses field polynomials to define
address families. The anchor-adapted parametrization is defined here. -/
noncomputable def extend (s : Finset F) (h : F[X]) (a : F) :=
  h+C a*(∏ t ∈ s, (X-C t))

/-- **Excluding zero leading coefficient removes exactly one possible next address.**
Over a field take a finite anchor set, an interpolant of degree strictly below its size,
and a key outside that set. Every continuation of degree at most the number of anchors is
specified uniquely by a scalar. Its degree is exactly the number of anchors iff the scalar
is nonzero. Thus exact-degree continuations attain each next address once, except the
interpolant address. A second new address is fixed by an explicit affine relation to the first.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, polynomial evaluation families, pp. 72–73. Vadhan samples bounded-degree hash
polynomials. The conditional exact-degree exclusion and the relation between fresh addresses are
proved here. -/
theorem classify (s : Finset F) (h : F[X]) (small : h.degree < s.card) (x : F) (fresh : x ∉ s) :
    let v := fun y : F ↦ ∏ t ∈ s, (y-t)
    (∀ g : F[X],g.degree ≤ s.card → (∀ t ∈ s,g.eval t=h.eval t) → ∃! a,extend s h a=g) ∧
      (∀ a,(extend s h a).degree=s.card ↔ a≠0) ∧
      (∀ y : F,(∃! a,a≠0 ∧ (extend s h a).eval x=y) ↔ y≠h.eval x) ∧
      (∀ a y,(extend s h a).eval y=h.eval y+((extend s h a).eval x-h.eval x)*v y/v x) := by
  classical
  intro v; let M : F[X] := ∏ t ∈ s, (X-C t)
  have deg : M.degree=s.card := by simp [M,Polynomial.degree_prod,degree_X_sub_C]
  have ev a y : (extend s h a).eval y=h.eval y+a*v y := by simp [extend,v,eval_prod]
  have nz : v x≠0 := by
    apply prod_ne_zero_iff.mpr; intro t ht; exact sub_ne_zero.mpr (fun eq ↦ fresh (eq.symm ▸ ht))
  have anchor t (mem : t∈s) : v t=0 := prod_eq_zero mem (sub_self t)
  have degree a (ne : a≠0) : (extend s h a).degree=s.card := by
    change (h+C a*M).degree=_; rw [degree_add_eq_right_of_degree_lt,degree_C_mul ne,deg]
    rwa [degree_C_mul ne,deg]
  have bound a : (extend s h a).degree ≤ s.card := by
    by_cases eq : a=0; · simpa [eq,extend] using small.le
    exact (degree a eq).le
  have param (y a : F) : (extend s h a).eval x=y ↔ a=(y-h.eval x)/v x := by
    rw [ev,eq_div_iff nz]; constructor <;> intro e <;> linear_combination e
  refine ⟨?_,?_,?_,?_⟩
  · intro g limit fits; let a := (g.eval x-h.eval x)/v x
    have atX := (param (g.eval x) a).mpr rfl; refine ⟨a,?_,?_⟩
    · apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (insert x s)
      · apply lt_of_le_of_lt (degree_sub_le _ _); apply lt_of_le_of_lt (max_le (bound _) limit)
        rw [card_insert_of_notMem fresh]; exact_mod_cast Nat.lt_succ_self s.card
      · intro t mem; rcases mem_insert.mp mem with rfl|ht; · exact atX
        rw [ev,anchor t ht,mul_zero,add_zero,fits _ ht]
    · intro b eq; exact (param _ b).mp (congrArg (fun f : F[X] ↦ f.eval x) eq)
  · intro a; constructor; swap; · exact degree a
    intro z rfl; apply small.ne; simpa [extend] using z
  · intro y; constructor
    · rintro ⟨a,⟨ne,eq⟩,_⟩ rfl; apply ne; simpa using (param _ _).mp eq
    · intro ne; let a := (y-h.eval x)/v x
      exact ⟨a,⟨div_ne_zero (sub_ne_zero.mpr ne) nz,(param _ _).mpr rfl⟩,
        fun b hb ↦ (param _ _).mp hb.2⟩
  · intro a y; rw [ev,ev]; field_simp [nz]; ring

end MathlibExt.Combinatorics.AnchorConditionedLeadingCoefficient
