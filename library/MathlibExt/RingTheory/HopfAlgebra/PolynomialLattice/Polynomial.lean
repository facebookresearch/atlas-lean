/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Homogeneous lattices and primitive addition in the rational polynomial ring
-/

public noncomputable section
open Polynomial AddSubgroup
namespace PolynomialLattice

-- The variables of the iterated polynomial ring are the two tensor factors (outer first).
def delta (f : ℚ[X]) : ℚ[X][X] := taylor (X : ℚ[X]) (f.map C)
lemma delta_X : delta X = X + C X := by simp [delta]
lemma delta_read (f : ℚ[X]) (i j : ℕ) : ((delta f).coeff i).coeff j =
    ((i + j).choose i : ℚ) * f.coeff (i + j) := by
  simp [delta, taylor_coeff, eval_map, eval₂_C_X, hasseDeriv_coeff, Nat.add_comm j i]

@[expose]
def lattice (r : ℕ → ℚ) : AddSubgroup ℚ[X] where
  carrier := {f | ∀ i, f.coeff i ∈ zmultiples (r i)}
  zero_mem' i := by simp
  add_mem' hx hy i := by simpa using (zmultiples (r i)).add_mem (hx i) (hy i)
  neg_mem' hx i := by simpa using (zmultiples (r i)).neg_mem (hx i)

@[expose]
def square (r : ℕ → ℚ) : AddSubgroup ℚ[X][X] where
  carrier := {f | ∀ i j, (f.coeff i).coeff j ∈ zmultiples (r i * r j)}
  zero_mem' i j := by simp
  add_mem' hx hy i j := by simpa using (zmultiples (r i * r j)).add_mem (hx i j) (hy i j)
  neg_mem' hx i j := by simpa using (zmultiples (r i * r j)).neg_mem (hx i j)

lemma monomial_mem (r : ℕ → ℚ) (n : ℕ) (a : ℚ) :
    monomial n a ∈ lattice r ↔ a ∈ zmultiples (r n) := by
  constructor
  · intro h; simpa only [coeff_monomial_same] using h n
  · intro h j; by_cases e : n = j
    · subst j; simpa only [coeff_monomial_same] using h
    · simp [e]

@[expose]
def generator (r : ℕ → ℚ) (i : ℕ) : lattice r :=
  ⟨monomial i (r i), (monomial_mem ..).mpr (mem_zmultiples _)⟩

structure Closed (r : ℕ → ℚ) : Prop where
  mul : ∀ f ∈ lattice r, ∀ g ∈ lattice r, f * g ∈ lattice r
  comul : ∀ f ∈ lattice r, delta f ∈ square r

/-- **Product and primitive coproduct closure of a marked homogeneous polynomial lattice.**
Let its degree-$n$ part be $\mathbb Z r_n x^n$ inside $\mathbb Q[x]$. It is closed under
multiplication and under $f(x)\mapsto f(x+y)$ into the bivariate lattice exactly when
$r_i r_j\in\mathbb Z r_{i+j}$ and $\binom{i+j}{i}r_{i+j}\in\mathbb Z r_i r_j$ for all $i,j$.

Source: Derived here for the classification posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma closed_iff (r : ℕ → ℚ) : Closed r ↔
    (∀ i j, r i * r j ∈ zmultiples (r (i + j))) ∧
    (∀ i j, ((i + j).choose i : ℚ) * r (i + j) ∈ zmultiples (r i * r j)) := by
  have gen (n : ℕ) : monomial n (r n) ∈ lattice r := (monomial_mem ..).mpr (mem_zmultiples _)
  constructor
  · intro h; constructor
    · intro i j; have e := h.mul _ (gen i) _ (gen j)
      rwa [monomial_mul_monomial, monomial_mem] at e
    · intro i j; have e := h.comul _ (gen (i + j)) i j
      rwa [delta_read, coeff_monomial_same] at e
  · rintro ⟨hm,hc⟩; constructor
    · intro f hf g hg n; rw [coeff_mul]; apply AddSubgroup.sum_mem; rintro ⟨i,j⟩ hij
      obtain ⟨a,ha⟩ := mem_zmultiples_iff.mp (hf i)
      obtain ⟨b,hb⟩ := mem_zmultiples_iff.mp (hg j)
      have hn : i + j = n := Finset.mem_antidiagonal.mp hij
      subst n; rw [← ha, ← hb, smul_mul_assoc, mul_smul_comm]
      exact (zmultiples _).zsmul_mem ((zmultiples _).zsmul_mem (hm i j) _) _
    · intro f hf i j; rw [delta_read]
      obtain ⟨a,ha⟩ := mem_zmultiples_iff.mp (hf (i + j))
      rw [← ha, mul_smul_comm]; exact (zmultiples _).zsmul_mem (hc i j) a

end PolynomialLattice
