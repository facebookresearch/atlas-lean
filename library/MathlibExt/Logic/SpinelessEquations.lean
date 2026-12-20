/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Simple and spineless equations

A simple equation over a commutative residuated lattice has the product of its variables
on the left and a finite nonempty join of monomials on the right. Its syntax is a finite
set of natural exponent columns. Monoidal substitutions act on the columns by matrix
multiplication over the naturals; equality of columns removes repeated joinands.

## References

* N. Galatos and G. St. John, *Most simple extensions of FLₑ are undecidable*, The Journal of
  Symbolic Logic 87 (2022), 1156–1200, https://doi.org/10.1017/jsl.2021.46, §5 (simple equations,
  p. 1166; Definitions 5.2–5.3; expansive equations in §5.3 before Corollary 5.8, p. 1173)
  (not read; unverified).
-/

@[expose] public section

namespace SubstructuralLogic

/-- A simple equation `x₁ ⋯ xₙ ≤ ⋁_{d ∈ D} x₁^(d₁) ⋯ xₙ^(dₙ)` in `n > 0` variables, given by its
finite nonempty set `D` of exponent vectors (`rhs`), in which every variable has a nonzero
exponent in some vector; the zero vector stands for the unit joinand `1`. -/
structure SimpleEquation (n : ℕ) where
  /-- The number of variables is positive. -/
  positive : 0 < n
  /-- Finite set of exponent vectors indexing the right-hand joinands. -/
  rhs : Finset (Fin n → ℕ)
  /-- The right-hand join is nonempty. -/
  nonempty : rhs.Nonempty
  /-- Every variable appears with positive exponent in at least one right-hand joinand. -/
  occurs (i : Fin n) : ∃ d ∈ rhs, d i ≠ 0

namespace SimpleEquation

variable {n k : ℕ}

/-- `E` holds in `R` if `∏ i, x i ≤ ⋁_{d ∈ E.rhs} ∏ i, x i ^ d i` for every `x : Fin n → R`.
Here `R` is any commutative monoid with a join-semilattice order, and no compatibility between
the two is assumed, so this covers commutative residuated lattices. -/
def Holds (R : Type*) [CommMonoid R] [SemilatticeSup R] (E : SimpleEquation n) : Prop :=
  ∀ x : Fin n → R, (∏ i, x i) ≤ E.rhs.sup' E.nonempty fun d ↦ ∏ i, x i ^ d i

/-- In `k > 0` variables, the basic equation `x^f ≤ ⋁_{v ∈ V} x^v` is spinal when `f` has all
positive entries, `f ∉ V`, and the nonzero vectors of `V` are listed by `spine : Fin k → Fin k → ℕ`
with positive pivots `0 < spine i i` and zeros below the pivot (`spine i j = 0` for `i < j`);
a separate zero vector (representing `1`) is optional. -/
def Spinal (f : Fin k → ℕ) (V : Finset (Fin k → ℕ)) : Prop :=
  0 < k ∧ (∀ j, 0 < f j) ∧ f ∉ V ∧ ∃ spine : Fin k → Fin k → ℕ,
    (∀ i, 0 < spine i i) ∧ (∀ i j, i < j → spine i j = 0) ∧
      V.erase 0 = Finset.univ.image spine

/-- A simple equation is prespinal when replacing its variables by monomials gives a spinal
basic equation. Each matrix column is the exponent vector of one replacement monomial. -/
def Prespinal (E : SimpleEquation n) : Prop :=
  ∃ (k : ℕ) (σ : Matrix (Fin k) (Fin n) ℕ), Spinal (σ.mulVec 1) (E.rhs.image σ.mulVec)

/-- A simple equation is spineless if it is not prespinal, that is, it admits no monoidal
substitution with a spinal image. -/
def Spineless (E : SimpleEquation n) : Prop := ¬ E.Prespinal

/-- A simple equation is expansive if some substitution of powers of one variable `x` for its
variables gives `x^m ≤ ⋁_{d ∈ rhs} x^(m_d)` with `m ≥ 1` and every `m_d > m`. -/
def Expansive (E : SimpleEquation n) : Prop :=
  ∃ σ : Matrix (Fin 1) (Fin n) ℕ, 0 < σ.mulVec 1 0 ∧ ∀ d ∈ E.rhs, σ.mulVec 1 0 < σ.mulVec d 0

/-- A simple equation whose left product `x₁ ⋯ xₙ` is one of its joinands (the all-ones vector
lies in `E.rhs`) holds in every commutative monoid with a join-semilattice order. -/
theorem holds_of_one_mem {R : Type*} [CommMonoid R] [SemilatticeSup R] (E : SimpleEquation n)
    (h : (1 : Fin n → ℕ) ∈ E.rhs) : E.Holds R := by
  intro x
  simpa using Finset.le_sup' (fun d : Fin n → ℕ ↦ ∏ i, x i ^ d i) h

/-- A simple equation whose left product `x₁ ⋯ xₙ` is one of its joinands (the all-ones vector
lies in `E.rhs`) is spineless. -/
theorem spineless_of_one_mem (E : SimpleEquation n) (h : (1 : Fin n → ℕ) ∈ E.rhs) :
    E.Spineless := by
  rintro ⟨k, σ, _, _, hnot, _⟩
  exact hnot (Finset.mem_image_of_mem σ.mulVec h)

/-- A simple equation is prespinal if it is itself spinal, that is, if `Spinal 1 E.rhs` holds. -/
theorem prespinal_of_spinal (E : SimpleEquation n) (h : Spinal 1 E.rhs) : E.Prespinal := by
  refine ⟨n, 1, ?_⟩
  have hid : (1 : Matrix (Fin n) (Fin n) ℕ).mulVec = id := funext Matrix.one_mulVec
  simpa [hid] using h

end SimpleEquation
end SubstructuralLogic
