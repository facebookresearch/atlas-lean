/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Cells
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic

/-!
# The signed rectangles in the finite projective product grid
-/

public section
namespace CellularHomology.ProjectiveProduct
variable {m n : ℕ}

inductive Arrow (m n : ℕ)
  | vertical (i : Lone m) (q : Fin (n / 2))
  | horizontal (p : Fin (m / 2)) (j : Lone n)
  | first (p : Fin (m / 2)) (q : Fin (n / 2))
  | second (p : Fin (m / 2)) (q : Fin (n / 2))
  deriving DecidableEq, Fintype

inductive Position (m n : ℕ)
  | single (i : Lone m) (j : Lone n)
  | lower (a : Arrow m n)
  | upper (a : Arrow m n)
  deriving DecidableEq, Fintype

@[expose]
def pairLabels : Position m n ≃
    (Lone m ⊕ (Fin (m / 2) ⊕ Fin (m / 2))) × (Lone n ⊕ (Fin (n / 2) ⊕ Fin (n / 2))) where
  toFun
    | .single i j => (.inl i, .inl j)
    | .lower (.vertical i q) => (.inl i, .inr (.inl q))
    | .upper (.vertical i q) => (.inl i, .inr (.inr q))
    | .lower (.horizontal p j) => (.inr (.inl p), .inl j)
    | .upper (.horizontal p j) => (.inr (.inr p), .inl j)
    | .lower (.first p q) => (.inr (.inl p), .inr (.inl q))
    | .upper (.first p q) => (.inr (.inr p), .inr (.inl q))
    | .lower (.second p q) => (.inr (.inl p), .inr (.inr q))
    | .upper (.second p q) => (.inr (.inr p), .inr (.inr q))
  invFun
    | (.inl i, .inl j) => .single i j
    | (.inl i, .inr (.inl q)) => .lower (.vertical i q)
    | (.inl i, .inr (.inr q)) => .upper (.vertical i q)
    | (.inr (.inl p), .inl j) => .lower (.horizontal p j)
    | (.inr (.inr p), .inl j) => .upper (.horizontal p j)
    | (.inr (.inl p), .inr (.inl q)) => .lower (.first p q)
    | (.inr (.inr p), .inr (.inl q)) => .upper (.first p q)
    | (.inr (.inl p), .inr (.inr q)) => .lower (.second p q)
    | (.inr (.inr p), .inr (.inr q)) => .upper (.second p q)
  left_inv := by rintro (⟨i,j⟩ | a | a) <;> first | rfl | cases a <;> rfl
  right_inv := by rintro ⟨i | (p | p), j | (q | q)⟩ <;> rfl

@[expose]
noncomputable def bidegree : Position m n ≃ Fin (m + 1) × Fin (n + 1) :=
  pairLabels.trans ((factor m).prodCongr (factor n))

@[expose]
def start : Arrow m n → ℕ
  | .vertical i q => i.val.val + (low q).val
  | .horizontal p j => (low p).val + j.val.val
  | .first p q => (low p).val + (low q).val
  | .second p q => (low p).val + (high q).val

@[expose]
def weight : Position m n → ℕ
  | .single i j => i.val.val + j.val.val
  | .lower a => start a
  | .upper a => start a + 1

/-- **The product blocks preserve every bidegree of the finite projective cell grid.**
Single cells, vertical and horizontal pairs, and the four corners of each pair-by-pair square
index the entire rectangle $0\le i\le m$, $0\le j\le n$. A label's weight is $i+j$ at its
corresponding bidegree.

Source: Derived here for the cellular computation posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 1, printed p. 280. -/
lemma weight_bidegree (p : Position m n) : weight p = (bidegree p).1.val + (bidegree p).2.val := by
  rcases p with ⟨i,j⟩ | a | a
  · simp [bidegree, pairLabels, factor_apply, factorCell, weight]
  all_goals cases a <;> simp [bidegree, pairLabels, factor_apply, factorCell, weight, start,
    low, high] <;> omega

noncomputable def level (d : ℕ) : {p : Position m n // weight p = d} ≃
    {b : Fin (m + 1) × Fin (n + 1) // b.1.val + b.2.val = d} :=
  bidegree.subtypeEquiv fun x => by rw [weight_bidegree]

lemma level_val (d : ℕ) (z : {z : Position m n // weight z = d}) :
    (level d z).val = bidegree z.val := by rfl

end CellularHomology.ProjectiveProduct
