/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Group.Lattice

/-!
# Coefficient semifields and geometric type

A coefficient semifield uses an auxiliary sum on a multiplicative group `P`. In contrast,
`MonoidAlgebra ℤ P` and `MonoidAlgebra ℕ P` use formal sums with integer and nonnegative
integer coefficients respectively. Their multiplication distributes over these formal sums.
-/

open Multiplicative

namespace TropicalCoefficients

@[expose] public section

/-- The auxiliary addition of a coefficient semifield on the abelian group `P`.
It need not have an additive identity. -/
structure Auxiliary (P : Type*) [CommGroup P] where
  /-- The auxiliary sum, distinct from formal addition in the group ring. -/
  plus : P → P → P
  /-- Auxiliary addition is commutative. -/
  comm : ∀ a b, plus a b = plus b a
  /-- Auxiliary addition is associative. -/
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  /-- Group multiplication distributes over auxiliary addition. -/
  distrib : ∀ a b c, a * plus b c = plus (a * b) (a * c)

/-- A cluster algebra has **geometric type** when its coefficient semifield is tropical:
there are finitely many generators such that each group element is a monomial in them with
unique integer exponents, and auxiliary addition takes the minimum in each coordinate.

Source: [Kyungyong Lee and Ralf Schiffler, *Positivity for cluster algebras*
(arXiv:1306.2415v3, 11 October 2014, §2, equation (1), pp. 3–4, and Conjecture 2.6,
p. 5 for the coefficient convention)][lee2014positivity] (not read; unverified).

Source: [Kyungyong Lee and Ralf Schiffler, *Positivity for cluster algebras*
(Annals of Mathematics (2) 182 (2015), no. 1, 73–125)][lee2015positivity] (not read; unverified). -/
def geometric {P : Type*} [CommGroup P] (s : Auxiliary P) : Prop :=
  ∃ m : ℕ, ∃ u : Fin m → P,
    Function.Bijective (fun a : Fin m → ℤ => ∏ j, u j ^ a j) ∧
    ∀ a b : Fin m → ℤ, s.plus (∏ j, u j ^ a j) (∏ j, u j ^ b j) =
      ∏ j, u j ^ min (a j) (b j)

/-- The tropical coefficient semifield of rank `m`: multiply by adding exponent vectors
and take their pointwise infimum for the auxiliary sum. -/
def tropical (m : ℕ) : Auxiliary (Multiplicative (Fin m → ℤ)) where
  plus a b := ofAdd (a.toAdd ⊓ b.toAdd)
  comm a b := congrArg ofAdd (inf_comm a.toAdd b.toAdd)
  assoc a b c := congrArg ofAdd (inf_assoc a.toAdd b.toAdd c.toAdd)
  distrib a b c := by
    apply toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, add_inf]

/-- The `j`th generator has exponent one at index `j` and zero at every other index. -/
abbrev generators {m : ℕ} (j : Fin m) : Multiplicative (Fin m → ℤ) := ofAdd (Pi.single j 1)

/-- The monomial with integer exponent vector `a` represents `a` in the multiplicative group.
This is `Finset.univ_sum_single` in multiplicative notation, using `Pi.single_zsmul`. -/
theorem monomial {m : ℕ} (a : Fin m → ℤ) : ∏ j, generators j ^ a j = ofAdd a := by
  apply toAdd.injective
  simp only [toAdd_prod, toAdd_zpow, generators, toAdd_ofAdd, ← Pi.single_zsmul]
  simpa [zsmul_eq_mul] using Finset.univ_sum_single a

/-- The rank `m` tropical model is of geometric type, with the displayed minimum rule for its
coordinate generators. In the formal sums over any abelian group `P`, basis elements multiply
by the group law (`map_mul` for `MonoidAlgebra.of`). Nonnegative multiplicities add at each
group element by `MonoidAlgebra.coeff_add`. -/
theorem rules (m : ℕ) (P : Type*) [CommGroup P] :
    geometric (tropical m) ∧
    (∀ a b : Fin m → ℤ, (tropical m).plus (∏ j, generators j ^ a j) (∏ j, generators j ^ b j) =
      ∏ j, generators j ^ min (a j) (b j)) ∧
    (∀ p q : P, MonoidAlgebra.of ℤ P p * MonoidAlgebra.of ℤ P q = MonoidAlgebra.of ℤ P (p * q)) ∧
    (∀ p q : P, MonoidAlgebra.of ℕ P p * MonoidAlgebra.of ℕ P q = MonoidAlgebra.of ℕ P (p * q)) ∧
    ∀ f g : MonoidAlgebra ℕ P, ∀ p, (f + g).coeff p = f.coeff p + g.coeff p := by
  have h (a b : Fin m → ℤ) :
      (tropical m).plus (∏ j, generators j ^ a j) (∏ j, generators j ^ b j) =
        ∏ j, generators j ^ min (a j) (b j) := by
    rw [monomial, monomial, monomial (fun j => min (a j) (b j))]
    rfl
  have e : (fun a : Fin m → ℤ => ∏ j, generators j ^ a j) = ofAdd := funext monomial
  exact ⟨⟨m, generators, by rw [e]; exact ofAdd.bijective, h⟩, h,
    fun p q => (map_mul (MonoidAlgebra.of ℤ P) p q).symm,
    fun p q => (map_mul (MonoidAlgebra.of ℕ P) p q).symm,
    fun f g p => by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]⟩

end

end TropicalCoefficients
