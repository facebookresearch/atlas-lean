/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Powers of a coproduct map with a nilpotent diagonal

Suppose a coprojection followed by an endomorphism has a diagonal term and
a single term lowering an integer degree by one. If the diagonal term cubed
vanishes and the summands below degree zero are zero, the endomorphism is
nilpotent on each coprojection. The bound is three times one more than the
nonnegative degree.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v w

namespace CategoryTheory.Limits.Cofan

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I : Type w} {V : I → C}

/-- The diagonal and one neighboring term give an actual finite support
witness on the chosen coprojection. -/
theorem inj_comp_hasTwoTermSupport (c : Cofan V) (e : End c.pt) {i j : I}
    (a : V i ⟶ V i) (b : V i ⟶ V j)
    (h : c.inj i ≫ e.asHom = a ≫ c.inj i + b ≫ c.inj j) :
    ∃ (m : ℕ) (idx : Fin m → I) (f : ∀ k : Fin m, V i ⟶ V (idx k)),
      c.inj i ≫ e.asHom = ∑ k, f k ≫ c.inj (idx k) := by
  let idx : Fin 2 → I := Fin.cases i (fun _ => j)
  let f : ∀ k : Fin 2, V i ⟶ V (idx k) :=
    Fin.cases (motive := fun k => V i ⟶ V (idx k)) a (fun _ => b)
  refine ⟨2, idx, f, ?_⟩
  rw [Fin.sum_univ_two]
  exact h

/-- At a fixed source summand, after its lower neighbor has died under a
power of the endomorphism, each further step acts by the diagonal term.
Three further steps kill that source summand. -/
theorem inj_comp_pow_eq_zero_of_diagonalCube_and_lower
    (c : Cofan V) (e : End c.pt) (degree : I → ℤ) (lower : I → I)
    (hLower : ∀ i, degree (lower i) = degree i - 1)
    (hBelow : ∀ i, degree i < 0 → IsZero (V i))
    (a : ∀ i, V i ⟶ V i) (b : ∀ i, V i ⟶ V (lower i))
    (hCube : ∀ i, a i ≫ a i ≫ a i = 0)
    (hRead : ∀ i, c.inj i ≫ e.asHom = a i ≫ c.inj i + b i ≫ c.inj (lower i))
    (i : I) : c.inj i ≫ (e ^ (3 * ((degree i).toNat + 1))).asHom = 0 := by
  suffices h : ∀ (n : ℕ) (j : I), degree j < (n : ℤ) →
      c.inj j ≫ (e ^ (3 * n)).asHom = 0 by
    exact h ((degree i).toNat + 1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    exact (hBelow j hj).eq_of_src _ _
  | succ n ih =>
    intro j hj
    have hLowerDegree : degree (lower j) < (n : ℤ) := by
      rw [hLower]
      omega
    have hKilled : c.inj (lower j) ≫ (e ^ (3 * n)).asHom = 0 :=
      ih (lower j) hLowerDegree
    have hShift (k : ℕ) : c.inj (lower j) ≫ (e ^ (3 * n + k)).asHom = 0 := by
      have hPow : e ^ (3 * n + k) = e ^ k * e ^ (3 * n) := by
        rw [← pow_add, Nat.add_comm k (3 * n)]
      rw [hPow, End.mul_asHom, ← Category.assoc, hKilled, zero_comp]
    have hStep (k : ℕ) :
        c.inj j ≫ (e ^ (3 * n + k + 1)).asHom =
          a j ≫ c.inj j ≫ (e ^ (3 * n + k)).asHom := by
      rw [pow_succ, End.mul_asHom, ← Category.assoc, hRead j, Preadditive.add_comp]
      simp only [Category.assoc, hShift k, comp_zero, add_zero]
    rw [Nat.mul_succ]
    calc
      _ = a j ≫ c.inj j ≫ (e ^ (3 * n + 2)).asHom := hStep 2
      _ = (a j ≫ a j ≫ a j) ≫ c.inj j ≫ (e ^ (3 * n)).asHom := by
        rw [hStep 1, hStep 0]
        simp only [Category.assoc, Nat.add_zero]
      _ = 0 := by rw [hCube j, zero_comp]

end CategoryTheory.Limits.Cofan
