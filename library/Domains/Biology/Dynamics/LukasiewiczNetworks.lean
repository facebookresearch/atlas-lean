/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Łukasiewicz operations on multivalued networks

A gene of a multivalued network takes one of the $m + 1$ levels
$X_m = \{0, 1/m, \dots, (m-1)/m, 1\}$. Following García Galofre, Pérez Millán, Galarza Rial,
Laubenbacher and Dickenstein, update rules are built from the Łukasiewicz negation
$\neg x = 1 - x$, the truncated sum $x \oplus y = \min\{1, x + y\}$ and the truncated product
$x \odot y = \max\{0, x + y - 1\}$.

Networks whose update rules are truncated products of literals and a constant ($\odot$-neg
functions) are encoded by their exponents, and every function $X_m^n \to X_m$ is an expression
in $\odot$, $\neg$ and constants. Such an expression is turned into a $\odot$-neg network with
one extra gene per negated product, whose fixed points correspond bijectively, under projection
to the original genes, to those of the original network.

## Implementation notes

The level $k/m$ is stored as its numerator $k \in \{0, \dots, m\}$ (`MVChain.num`), so all
operations are computable and become integer formulas; `MVChain.toRat_neg_add_mul` recovers the
rational formulas. The truncated product is the multiplication of a commutative monoid with unit
$1$ in which $0$ is absorbing, and the truncated sum is the addition of an additive commutative
monoid with unit $0$, so iterated products and powers are Mathlib's `∏` and `^`, with $x^0 = 1$.
The negation is the plain function `MVChain.neg`.

The depth `MVExpr.depth` counts the negated products $\neg(e_1 \odot e_2)$ of an expression.
The reduction `MVExpr.exists_odotNeg_network` gives each such subexpression its own auxiliary
gene, whose update rule is the product after its inner negated products have been replaced by
their auxiliary genes; a double negation is kept as a literal, since $\neg\neg x = x$.

## Main results

* `MVChain.toRat_prod`: the closed form of an iterated truncated product.
* `MVChain.mul_eq_neg_add_neg`, `MVChain.add_eq_neg_mul_neg`: the De Morgan laws.
* `MVChain.toBool_mul_add_neg`: the Boolean case $m = 1$.
* `MVExpr.exists_eval_eq`: functional completeness of $\odot$, $\neg$ and constants.
* `odotNeg_canonical_form`, `pow_mul_const_sharp`: the canonical form of $\odot$-neg functions and
  the sharpness of its exponent bound.
* `WiringDiagram.eq_of_network_eq`: a canonical wiring diagram is determined by its network.
* `MVExpr.exists_odotNeg_network`: reduction to a $\odot$-neg network whose fixed points
  correspond bijectively to those of the original network.

## References

* [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
  *Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
  (§1–§3)][garciagalofre2025beyond]
-/

@[expose] public section

namespace Domains.Biology.Dynamics.LukasiewiczNetworks

/-- **The level set of a multivalued network.** For a natural number $m$, an element of
$X_m = \{0, 1/m, 2/m, \dots, 1\}$ (the $m + 1$ fractions $k/m$ with $0 \le k \le m$) is
recorded by its numerator $k \in \{0, \dots, m\}$. For $m = 0$ there is a single element, the
numerator $0$.

Source: introduced here, for the level set $X_m$ of [J. García Galofre, M. Pérez Millán,
A. Galarza Rial, R. Laubenbacher and A. Dickenstein, *Beyond Boolean networks: new tools for the
steady state analysis of multivalued networks* (§1, (1), p. 2; §2, p. 4)][garciagalofre2025beyond],
which is defined there as the set of fractions with denominator $m$ in $[0, 1]$. -/
@[ext]
structure MVChain (m : ℕ) where
  /-- The numerator $k$ of the level $k/m$. -/
  num : Fin (m + 1)
deriving DecidableEq

namespace MVChain

variable {m : ℕ}

instance instFintype : Fintype (MVChain m) :=
  Fintype.ofEquiv (Fin (m + 1)) ⟨fun k => ⟨k⟩, fun x => x.num, fun _ => rfl, fun _ => rfl⟩

/-- **Level of a multivalued network as a rational number.** The element of $X_m$ with numerator
$k$ is the rational number $k/m$, with $k/0$ read as $0$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: introduced here, for the levels of [J. García Galofre, M. Pérez Millán, A. Galarza Rial,
R. Laubenbacher and A. Dickenstein, *Beyond Boolean networks: new tools for the steady state
analysis of multivalued networks* (§1, (1), p. 2)][garciagalofre2025beyond], which are the
rational numbers $k/m$ there. -/
def toRat (x : MVChain m) : ℚ := (x.num : ℕ) / m

/-- **Łukasiewicz negation on a level set.** On $X_m$, the negation sends the level with numerator
$k$ to the level with numerator $m - k$; for $m \ge 1$ this is $\neg x = 1 - x$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Definition 1, (2), p. 4)][garciagalofre2025beyond], where it is defined on the set $X_m$ of
fractions with denominator $m$ in $[0, 1]$. -/
def neg (x : MVChain m) : MVChain m := ⟨x.num.rev⟩

instance instZero : Zero (MVChain m) := ⟨⟨0⟩⟩

instance instOne : One (MVChain m) := ⟨⟨Fin.last m⟩⟩

/-- **Truncated product on a level set.** On $X_m$, the product of the levels $k/m$ and $l/m$
is $\max\{0, k + l - m\}/m$, that is, $x \odot y = \max\{0, x + y - 1\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Definition 1, (4), p. 4)][garciagalofre2025beyond], where it is defined on the set $X_m$ of
fractions with denominator $m$ in $[0, 1]$. -/
instance instMul : Mul (MVChain m) :=
  ⟨fun x y => ⟨⟨(x.num : ℕ) + y.num - m, by omega⟩⟩⟩

/-- **Truncated sum on a level set.** On $X_m$, the sum of the levels $k/m$ and $l/m$ is
$\min\{m, k + l\}/m$, that is, $x \oplus y = \min\{1, x + y\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Definition 1, (3), p. 4)][garciagalofre2025beyond], where it is defined on the set $X_m$ of
fractions with denominator $m$ in $[0, 1]$. -/
instance instAdd : Add (MVChain m) :=
  ⟨fun x y => ⟨⟨min m ((x.num : ℕ) + y.num), by omega⟩⟩⟩

@[simp] lemma num_zero : ((0 : MVChain m).num : ℕ) = 0 := rfl

@[simp] lemma num_one : ((1 : MVChain m).num : ℕ) = m := rfl

@[simp] lemma num_neg (x : MVChain m) : ((neg x).num : ℕ) = m - x.num := by
  simp [neg, Fin.val_rev]

@[simp] lemma num_mul (x y : MVChain m) : ((x * y).num : ℕ) = x.num + y.num - m := rfl

@[simp] lemma num_add (x y : MVChain m) : ((x + y).num : ℕ) = min m (x.num + y.num) := rfl

lemma num_le (x : MVChain m) : (x.num : ℕ) ≤ m := Nat.lt_succ_iff.mp x.num.isLt

lemma ext_num {x y : MVChain m} (h : (x.num : ℕ) = y.num) : x = y :=
  MVChain.ext (Fin.ext h)

-- The truncated product: a commutative monoid with unit `1` in which `0` is absorbing.
instance instCommMonoidWithZero : CommMonoidWithZero (MVChain m) where
  mul_assoc x y z := ext_num (by simp only [num_mul]; omega)
  one_mul x := ext_num (by have := num_le x; simp only [num_mul, num_one]; omega)
  mul_one x := ext_num (by have := num_le x; simp only [num_mul, num_one]; omega)
  mul_comm x y := ext_num (by simp only [num_mul]; omega)
  zero_mul x := ext_num (by have := num_le x; simp only [num_mul, num_zero]; omega)
  mul_zero x := ext_num (by have := num_le x; simp only [num_mul, num_zero]; omega)

-- The truncated sum: an additive commutative monoid with unit `0`.
instance instAddCommMonoid : AddCommMonoid (MVChain m) where
  add_assoc x y z := ext_num (by simp only [num_add]; omega)
  zero_add x := ext_num (by have := num_le x; simp only [num_add, num_zero]; omega)
  add_zero x := ext_num (by have := num_le x; simp only [num_add, num_zero]; omega)
  add_comm x y := ext_num (by simp only [num_add]; omega)
  nsmul := nsmulRec

/-- **Associativity and commutativity of the truncated operations.** The truncated product
$x \odot y = \max\{0, x + y - 1\}$ and the truncated sum $x \oplus y = \min\{1, x + y\}$ on
$X_m$ are both associative and commutative: for all levels $x, y, z$, we have
$(x \odot y) \odot z = x \odot (y \odot z)$, $x \odot y = y \odot x$,
$(x \oplus y) \oplus z = x \oplus (y \oplus z)$, as well as $x \oplus y = y \oplus x$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Proposition 4(ii), p. 5)][garciagalofre2025beyond], stated there for $m \ge 1$. -/
theorem mul_add_assoc_comm (x y z : MVChain m) :
    x * y * z = x * (y * z) ∧ x * y = y * x ∧ x + y + z = x + (y + z) ∧ x + y = y + x :=
  ⟨mul_assoc x y z, mul_comm x y, add_assoc x y z, add_comm x y⟩

-- The numerator of a product of levels with numerators `k₁, …, kᵣ` is
-- `max 0 (k₁ + … + kᵣ - (r - 1) m)`.
theorem num_prod {ι : Type*} (s : Finset ι) (a : ι → MVChain m) :
    ((∏ i ∈ s, a i).num : ℕ) = (∑ i ∈ s, ((a i).num : ℕ)) + m - s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj, num_mul, ih,
      Nat.succ_mul]
    have := num_le (a j)
    omega

lemma num_pow (x : MVChain m) (k : ℕ) : ((x ^ k).num : ℕ) = m - k * (m - x.num) := by
  have h := num_prod (Finset.univ : Finset (Fin k)) (fun _ => x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    smul_eq_mul] at h
  rw [h, Nat.mul_sub]
  have := num_le x
  have : k * x.num ≤ k * m := Nat.mul_le_mul_left _ this
  omega

/-- **Closed form of an iterated truncated product.** For $m \ge 1$ and levels
$a_1, \dots, a_r \in X_m$, where $x \odot y = \max\{0, x + y - 1\}$ is the truncated product,
$a_1 \odot \dots \odot a_r = \max\{0, a_1 + \dots + a_r - (r - 1)\}$, with the empty product
equal to $1$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Proposition 4(iii), p. 5)][garciagalofre2025beyond], which states it there for products of
$n \ge 1$ levels; the empty product is derived here. -/
theorem toRat_prod (hm : m ≠ 0) {r : ℕ} (a : Fin r → MVChain m) :
    toRat (∏ k, a k) = max 0 (∑ k, toRat (a k) - (r - 1)) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have key : ((∏ k, a k).num : ℕ) = (∑ k, ((a k).num : ℕ)) + m - r * m := by
    simpa using num_prod Finset.univ a
  have hS : ∑ k, toRat (a k) = ((∑ k, ((a k).num : ℕ) : ℕ) : ℚ) / m := by
    simp only [toRat, Nat.cast_sum, Finset.sum_div]
  have e : ((∑ k, ((a k).num : ℕ) : ℕ) : ℚ) / m - (r - 1) =
      (((∑ k, ((a k).num : ℕ) : ℕ) : ℚ) + m - r * m) / m := by
    field_simp
    ring
  rw [hS, e]
  simp only [toRat, key]
  rcases le_total ((∑ k, ((a k).num : ℕ)) + m) (r * m) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, eq_comm, max_eq_left_iff]
    apply div_nonpos_of_nonpos_of_nonneg _ hm'.le
    have : (((∑ k, ((a k).num : ℕ)) + m : ℕ) : ℚ) ≤ ((r * m : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this ⊢
    linarith
  · rw [Nat.cast_sub h, max_eq_right]
    · push_cast
      ring
    · apply div_nonneg _ hm'.le
      have : ((r * m : ℕ) : ℚ) ≤ (((∑ k, ((a k).num : ℕ)) + m : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at this ⊢
      linarith

/-- **Truncated operations as rational formulas.** For $m \ge 1$ and $x, y \in X_m$, read as
rational numbers, the negation, the truncated sum and the truncated product take the values
$1 - x$, $\min\{1, x + y\}$ and $\max\{0, x + y - 1\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Definition 1, (2)–(4), p. 4)][garciagalofre2025beyond]. -/
theorem toRat_neg_add_mul (hm : m ≠ 0) (x y : MVChain m) :
    toRat (neg x) = 1 - toRat x ∧ toRat (x + y) = min 1 (toRat x + toRat y) ∧
      toRat (x * y) = max 0 (toRat x + toRat y - 1) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hx := num_le x
  have hy := num_le y
  refine ⟨?_, ?_, ?_⟩
  · simp only [toRat, num_neg, Nat.cast_sub hx]
    field_simp
  · simp only [toRat, num_add]
    rcases le_total m ((x.num : ℕ) + y.num) with h | h
    · rw [min_eq_left h, min_eq_left, div_self hm'.ne']
      rw [← add_div, le_div_iff₀ hm', one_mul]
      exact_mod_cast h
    · rw [min_eq_right h, min_eq_right, Nat.cast_add, add_div]
      rw [← add_div, div_le_one₀ hm']
      exact_mod_cast h
  · simp only [toRat, num_mul]
    rcases le_total m ((x.num : ℕ) + y.num) with h | h
    · rw [Nat.cast_sub h, max_eq_right, Nat.cast_add]
      · field_simp
      · rw [show (x.num : ℕ) / (m : ℚ) + y.num / m - 1 = ((x.num : ℕ) + y.num - m) / m by
          field_simp]
        apply div_nonneg _ hm'.le
        have : (m : ℚ) ≤ ((x.num : ℕ) + y.num : ℕ) := by exact_mod_cast h
        push_cast at this
        linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, eq_comm, max_eq_left_iff]
      rw [show (x.num : ℕ) / (m : ℚ) + y.num / m - 1 = ((x.num : ℕ) + y.num - m) / m by
          field_simp]
      apply div_nonpos_of_nonpos_of_nonneg _ hm'.le
      have : (((x.num : ℕ) + y.num : ℕ) : ℚ) ≤ m := by exact_mod_cast h
      push_cast at this
      linarith

/-- **De Morgan law for the truncated product.** For all $x, y \in X_m$,
$x \odot y = \neg(\neg x \oplus \neg y)$, where $\neg x = 1 - x$, $x \oplus y = \min\{1, x + y\}$
and $x \odot y = \max\{0, x + y - 1\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Remark 3, (5), p. 5)][garciagalofre2025beyond], stated there for $m \ge 1$. -/
theorem mul_eq_neg_add_neg (x y : MVChain m) : x * y = neg (neg x + neg y) :=
  ext_num (by have := num_le x; have := num_le y; simp; omega)

/-- **De Morgan law for the truncated sum.** For all $x, y \in X_m$,
$x \oplus y = \neg(\neg x \odot \neg y)$, where $\neg x = 1 - x$, $x \oplus y = \min\{1, x + y\}$
and $x \odot y = \max\{0, x + y - 1\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Remark 3, (6), p. 5)][garciagalofre2025beyond], stated there for $m \ge 1$. -/
theorem add_eq_neg_mul_neg (x y : MVChain m) : x + y = neg (neg x * neg y) :=
  ext_num (by have := num_le x; have := num_le y; simp; omega)

@[simp] lemma neg_neg (x : MVChain m) : neg (neg x) = x :=
  ext_num (by have := num_le x; simp; omega)

/-- **Truth value of a Boolean level.** For $m = 1$, the level $1$ of $X_1 = \{0, 1\}$ is read
as true and the level $0$ as false.

Source: introduced here, for the reading of the two values $0$ and $1$ of a Boolean network as off
and on in [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and
A. Dickenstein, *Beyond Boolean networks: new tools for the steady state analysis of multivalued
networks* (§1, p. 1)][garciagalofre2025beyond]. -/
def toBool (x : MVChain 1) : Bool := decide ((x.num : ℕ) = 1)

/-- **Boolean case of the Łukasiewicz operations.** For $m = 1$, so that $X_1 = \{0, 1\}$ with
$1$ read as true and $0$ as false, the truncated product $x \odot y = \max\{0, x + y - 1\}$, the
truncated sum $x \oplus y = \min\{1, x + y\}$ and the negation $\neg x = 1 - x$ are the Boolean
conjunction, disjunction and negation.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(§1, p. 2)][garciagalofre2025beyond]. -/
theorem toBool_mul_add_neg (x y : MVChain 1) :
    toBool (x * y) = (toBool x && toBool y) ∧ toBool (x + y) = (toBool x || toBool y) ∧
      toBool (neg x) = !toBool x := by
  revert x y
  decide

/-- The level with numerator $\min\{k, m\}$. -/
private def ofNum (k : ℕ) : MVChain m := ⟨⟨min k m, by omega⟩⟩

@[simp] private lemma num_ofNum (k : ℕ) : ((ofNum k : MVChain m).num : ℕ) = min k m := rfl

-- The distance `m - k` of a product from the top level is the truncated sum of the distances of
-- its factors.
lemma sub_num_prod {ι : Type*} (s : Finset ι) (a : ι → MVChain m) :
    m - ((∏ i ∈ s, a i).num : ℕ) = min m (∑ i ∈ s, (m - ((a i).num : ℕ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, num_mul]
    have := num_le (a j)
    have := num_le (∏ i ∈ s, a i)
    omega

lemma sub_num_pow (x : MVChain m) (k : ℕ) :
    m - ((x ^ k).num : ℕ) = min m (k * (m - x.num)) := by
  rw [num_pow]
  omega

private lemma min_sum_min {ι : Type*} (s : Finset ι) (t : ι → ℕ) :
    min m (∑ i ∈ s, min m (t i)) = min m (∑ i ∈ s, t i) := by
  by_cases h : ∃ i ∈ s, m ≤ t i
  · obtain ⟨i, hi, hti⟩ := h
    have h₁ := Finset.single_le_sum (f := fun j => min m (t j)) (fun _ _ => Nat.zero_le _) hi
    have h₂ := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) hi
    omega
  · push Not at h
    rw [Finset.sum_congr rfl fun i hi => min_eq_right (h i hi).le]

end MVChain

open MVChain

variable {m n : ℕ}

/-- **$\odot$-neg function with given exponents.** For exponents $p_j, q_j \in \mathbb{N}$ and a
constant $c/m \in X_m$, the function $f : X_m^n \to X_m$ given by
$f(x) = \bigodot_{j} x_j^{p_j} \odot \bigodot_{j} (\neg x_j)^{q_j} \odot \tfrac{c}{m}$, where
$\odot$ is the truncated product $x \odot y = \max\{0, x + y - 1\}$, $\neg x = 1 - x$,
$x^p$ is the $p$-fold truncated product of $x$ with $x^0 = 1$, and $j$ ranges over
$\{1, \dots, n\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: introduced here, for the $\odot$-neg functions of [J. García Galofre, M. Pérez Millán,
A. Galarza Rial, R. Laubenbacher and A. Dickenstein, *Beyond Boolean networks: new tools for the
steady state analysis of multivalued networks* (Definition 17, p. 9)][garciagalofre2025beyond],
which are written there as products over index sets $A$ and $B$ (the indices with $p_j \ge 1$
and with $q_j \ge 1$), with the powers $x^k$ of Definition 6, (8), p. 5, defined there for
positive integers $k$. -/
def odotNeg (p q : Fin n → ℕ) (c : MVChain m) (x : Fin n → MVChain m) : MVChain m :=
  (∏ j, x j ^ p j) * (∏ j, neg (x j) ^ q j) * c

/-- **$\odot$-neg function.** A function $f : X_m^n \to X_m$ is a $\odot$-neg function when
$f(x) = \bigodot_{j} x_j^{p_j} \odot \bigodot_{j} (\neg x_j)^{q_j} \odot \tfrac{c}{m}$ for
some exponents $p_j, q_j \in \mathbb{N}$ and some $c \in \{0, \dots, m\}$; here $\odot$ is the
truncated product $x \odot y = \max\{0, x + y - 1\}$, $\neg x = 1 - x$, $x^p$ is the $p$-fold
truncated product of $x$ with $x^0 = 1$, and $j$ ranges over $\{1, \dots, n\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: introduced here, for the $\odot$-neg functions of [J. García Galofre, M. Pérez Millán,
A. Galarza Rial, R. Laubenbacher and A. Dickenstein, *Beyond Boolean networks: new tools for the
steady state analysis of multivalued networks* (Definition 17, p. 9)][garciagalofre2025beyond],
which are written there as products over index sets $A$ and $B$, with the powers $x^k$ of
Definition 6, (8), p. 5, defined there for positive integers $k$. -/
def IsOdotNeg (f : (Fin n → MVChain m) → MVChain m) : Prop :=
  ∃ (p q : Fin n → ℕ) (c : MVChain m), f = odotNeg p q c

-- The numerator of a ⊙-neg function: `max 0 (c - ∑ j, (p j * (m - k j) + q j * k j))` at the
-- point with numerators `k j`.
lemma num_odotNeg (p q : Fin n → ℕ) (c : MVChain m) (x : Fin n → MVChain m) :
    ((odotNeg p q c x).num : ℕ) =
      c.num - ∑ j, (p j * (m - (x j).num) + q j * (x j).num) := by
  have hc := num_le c
  have h1 := sub_num_prod Finset.univ (fun j => x j ^ p j)
  have h2 := sub_num_prod Finset.univ (fun j => neg (x j) ^ q j)
  simp only [sub_num_pow, num_neg] at h1 h2
  rw [min_sum_min] at h1 h2
  have e : ∀ j, m - (m - ((x j).num : ℕ)) = (x j).num := fun j => by have := num_le (x j); omega
  simp only [e] at h2
  have hp := num_le (∏ j, x j ^ p j)
  have hq := num_le (∏ j, neg (x j) ^ q j)
  simp only [odotNeg, num_mul]
  rw [Finset.sum_add_distrib]
  omega

/-- Truncated subtraction is unchanged when the subtracted terms change only where both values
already reach the bound. -/
private lemma tsub_sum_eq_of_le {c : ℕ} (t t' : Fin n → ℕ)
    (h : ∀ j, t' j ≤ t j ∧ (t' j = t j ∨ c ≤ t' j)) : c - ∑ j, t' j = c - ∑ j, t j := by
  by_cases he : ∀ j, t' j = t j
  · simp [he]
  · push Not at he
    obtain ⟨j, hj⟩ := he
    have hcj : c ≤ t' j := ((h j).2.resolve_left hj)
    have h1 : t' j ≤ ∑ i, t' i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ i, t' i ≤ ∑ i, t i := Finset.sum_le_sum fun i _ => (h i).1
    omega

private lemma min_mul_le (p c d : ℕ) :
    min p c * d ≤ p * d ∧ (min p c * d = p * d ∨ c ≤ min p c * d) := by
  rcases le_total p c with h | h
  · simp [min_eq_left h]
  · rw [min_eq_right h]
    refine ⟨Nat.mul_le_mul_right _ h, ?_⟩
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hd]
    · exact Or.inr (Nat.le_mul_of_pos_right c hd)

-- Exponents above the constant do not matter: capping every exponent at the numerator `c` of the
-- constant gives the same function.
theorem odotNeg_min (p q : Fin n → ℕ) (c : MVChain m) :
    odotNeg (fun j => min (p j) c.num) (fun j => min (q j) c.num) c = odotNeg p q c := by
  funext x
  apply ext_num
  rw [num_odotNeg, num_odotNeg]
  apply tsub_sum_eq_of_le
  intro j
  obtain ⟨a1, a2⟩ := min_mul_le (p j) c.num (m - (x j).num)
  obtain ⟨b1, b2⟩ := min_mul_le (q j) c.num (x j).num
  refine ⟨Nat.add_le_add a1 b1, ?_⟩
  omega

/-- A $\odot$-neg function with a common index in its two index sets, or with constant $0$, vanishes
identically. -/
private lemma odotNeg_eq_zero_of {p q : Fin n → ℕ} {c : MVChain m}
    (h : c = 0 ∨ ∃ j, p j ≠ 0 ∧ q j ≠ 0) : odotNeg p q c = fun _ => 0 := by
  funext x
  apply ext_num
  rw [num_odotNeg, num_zero]
  rcases h with rfl | ⟨j, hp, hq⟩
  · simp
  · have hj : m ≤ p j * (m - (x j).num) + q j * (x j).num := by
      have := num_le (x j)
      have h1 : 1 * (m - ((x j).num : ℕ)) ≤ p j * (m - (x j).num) :=
        Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr hp)
      have h2 : 1 * ((x j).num : ℕ) ≤ q j * (x j).num :=
        Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr hq)
      omega
    have := Finset.single_le_sum (f := fun i => p i * (m - ((x i).num : ℕ)) + q i * (x i).num)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    have := num_le c
    omega

/-- The point with value $0$ at the indices where $q_j \ge 1$ and value $1$ elsewhere, changed
to the level with numerator $v$ at the index $l$. -/
private def probe (q : Fin n → ℕ) (l : Fin n) (v : ℕ) : Fin n → MVChain m :=
  Function.update (fun j => if q j = 0 then 1 else 0) l (ofNum v)

/-- At a probe, a $\odot$-neg function with disjoint index sets loses only the terms of the changed
index and of the indices where the two choices of index sets disagree. -/
private lemma num_odotNeg_probe (q p' q' : Fin n → ℕ) (c : MVChain m) (l : Fin n) (v : ℕ)
    (hv : v ≤ m) :
    ((odotNeg p' q' c (probe (m := m) q l v)).num : ℕ) =
      c.num - ((p' l * (m - v) + q' l * v) +
        ∑ j ∈ Finset.univ.erase l, (if q j = 0 then q' j * m else p' j * m)) := by
  rw [num_odotNeg, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  congr 2
  · simp [probe, min_eq_left hv]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjl : j ≠ l := Finset.ne_of_mem_erase hj
    by_cases hq : q j = 0 <;> simp [probe, hjl, hq]

private lemma num_odotNeg_base (q p' q' : Fin n → ℕ) (c : MVChain m) :
    ((odotNeg p' q' c (fun j => if q j = 0 then 1 else 0)).num : ℕ) =
      c.num - ∑ j, (if q j = 0 then q' j * m else p' j * m) := by
  rw [num_odotNeg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hq : q j = 0 <;> simp [hq]

private lemma pos_of_ne_zero {c : MVChain m} (hc : c ≠ 0) : 0 < (c.num : ℕ) := by
  rcases Nat.eq_zero_or_pos (c.num : ℕ) with h | h
  · exact absurd (ext_num (by simpa using h)) hc
  · exact h

/-- Uniqueness of the canonical data of a nonzero $\odot$-neg function. -/
private lemma canonical_unique {p q p' q' : Fin n → ℕ} {c c' : MVChain m}
    (hc : c ≠ 0) (hd : ∀ j, p j = 0 ∨ q j = 0) (hb : ∀ j, p j ≤ c.num ∧ q j ≤ c.num)
    (hb' : ∀ j, p' j ≤ c'.num ∧ q' j ≤ c'.num)
    (he : odotNeg p' q' c' = odotNeg p q c) : p' = p ∧ q' = q ∧ c' = c := by
  have hc0 := pos_of_ne_zero hc
  have hcm := num_le c
  have hcm' := num_le c'
  -- the terms of the unprimed data vanish at its base point
  have hz : ∀ j, (if q j = 0 then q j * m else p j * m) = 0 := fun j => by
    by_cases hq : q j = 0
    · simp [hq]
    · simp [hq, (hd j).resolve_right hq]
  -- step 1: at the base point both functions take the value of the constant
  have hbase := congrArg
    (fun f => ((f (fun j => if q j = 0 then (1 : MVChain m) else 0)).num : ℕ)) he
  simp only [num_odotNeg_base] at hbase
  rw [Finset.sum_eq_zero (fun j _ => hz j), Nat.sub_zero] at hbase
  have hS : ∑ j, (if q j = 0 then q' j * m else p' j * m) < m := by omega
  have hz' : ∀ j, (if q j = 0 then q' j * m else p' j * m) = 0 := fun j => by
    have hle := Finset.single_le_sum (f := fun j => if q j = 0 then q' j * m else p' j * m)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    by_cases hq : q j = 0
    · simp only [hq, ↓reduceIte] at hle ⊢
      rcases Nat.eq_zero_or_pos (q' j) with h | h
      · simp [h]
      · have := Nat.le_mul_of_pos_left m h
        omega
    · simp only [hq, ↓reduceIte] at hle ⊢
      rcases Nat.eq_zero_or_pos (p' j) with h | h
      · simp [h]
      · have := Nat.le_mul_of_pos_left m h
        omega
  have hm : 0 < m := by omega
  rw [Finset.sum_eq_zero (fun j _ => hz' j), Nat.sub_zero] at hbase
  have hcc : c' = c := ext_num hbase
  subst hcc
  have hq0 : ∀ j, q j = 0 → q' j = 0 := fun j hq => by
    have := hz' j
    simp only [hq, ↓reduceIte, mul_eq_zero] at this
    omega
  have hp0 : ∀ j, q j ≠ 0 → p' j = 0 := fun j hq => by
    have := hz' j
    simp only [hq, ↓reduceIte, mul_eq_zero] at this
    omega
  -- step 2: probes at one index recover its exponents
  have hprobe : ∀ l v, v ≤ m → c'.num - (p' l * (m - v) + q' l * v) =
      c'.num - (p l * (m - v) + q l * v) := fun l v hv => by
    have := congrArg (fun f => ((f (probe (m := m) q l v)).num : ℕ)) he
    simp only [num_odotNeg_probe _ _ _ _ _ _ hv] at this
    rw [Finset.sum_eq_zero (fun j _ => hz j), Finset.sum_eq_zero (fun j _ => hz' j)] at this
    simpa only [Nat.add_zero] using this
  refine ⟨funext fun l => ?_, funext fun l => ?_, rfl⟩
  · by_cases hq : q l = 0
    · have h := hprobe l (m - 1) (Nat.sub_le _ _)
      rw [hq, hq0 l hq] at h
      have := (hb l).1
      have := (hb' l).1
      simp only [Nat.sub_sub_self (Nat.one_le_iff_ne_zero.mpr hm.ne'), mul_one, zero_mul,
        Nat.add_zero] at h
      omega
    · rw [hp0 l hq, (hd l).resolve_right hq]
  · by_cases hq : q l = 0
    · rw [hq, hq0 l hq]
    · have h := hprobe l 1 hm
      rw [(hd l).resolve_right hq, hp0 l hq] at h
      have := (hb l).2
      have := (hb' l).2
      simp only [zero_mul, mul_one, Nat.zero_add] at h
      omega

/-- **Canonical form of $\odot$-neg functions.** Let
$f(x) = \bigodot_{j} x_j^{p_j} \odot \bigodot_{j} (\neg x_j)^{q_j} \odot \tfrac{c}{m}$ be a
$\odot$-neg function on $X_m^n$, where $\odot$ is the truncated product
$x \odot y = \max\{0, x + y - 1\}$, $\neg x = 1 - x$, $x^p$ is the $p$-fold truncated product of
$x$ with $x^0 = 1$, $p_j, q_j \in \mathbb{N}$, $c \in \{0, \dots, m\}$ and $j$ ranges over
$\{1, \dots, n\}$. Then either $f$ is identically $0$, or $c \ne 0$, no index has both
$p_j \ge 1$ and $q_j \ge 1$, and
$f(x) = \bigodot_{j} x_j^{\min\{p_j, c\}} \odot \bigodot_{j} (\neg x_j)^{\min\{q_j, c\}} \odot
\tfrac{c}{m}$. In the second case, the capped exponents $\min\{p_j, c\}$, $\min\{q_j, c\}$ and the
constant $c/m$ are the only exponents $p'_j, q'_j \in \mathbb{N}$ and constant $c'/m \in X_m$
with every exponent at most $c'$ that give $f$ in this form.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Theorem 20, (15)–(16), pp. 10–11; Proposition 19, p. 10)][garciagalofre2025beyond], which
states it there for $m \ge 1$, with the uniqueness among such expressions whose index sets are
also disjoint. -/
theorem odotNeg_canonical_form (p q : Fin n → ℕ) (c : MVChain m) :
    odotNeg p q c = (fun _ => 0) ∨
      (c ≠ 0 ∧ (∀ j, p j = 0 ∨ q j = 0) ∧
        odotNeg p q c = odotNeg (fun j => min (p j) c.num) (fun j => min (q j) c.num) c ∧
        ∀ (p' q' : Fin n → ℕ) (c' : MVChain m), (∀ j, p' j ≤ c'.num ∧ q' j ≤ c'.num) →
          odotNeg p' q' c' = odotNeg p q c →
            p' = (fun j => min (p j) c.num) ∧ q' = (fun j => min (q j) c.num) ∧ c' = c) := by
  by_cases h : c = 0 ∨ ∃ j, p j ≠ 0 ∧ q j ≠ 0
  · exact Or.inl (odotNeg_eq_zero_of h)
  · push Not at h
    obtain ⟨hc, hd⟩ := h
    have hd' : ∀ j, p j = 0 ∨ q j = 0 := fun j => by
      by_cases hp : p j = 0
      · exact Or.inl hp
      · exact Or.inr (hd j hp)
    refine Or.inr ⟨hc, hd', (odotNeg_min p q c).symm, fun p' q' c' hb'' he => ?_⟩
    rw [← odotNeg_min p q c] at he
    refine canonical_unique hc (fun j => ?_) (fun j => ⟨min_le_right _ _, min_le_right _ _⟩)
      hb'' he
    rcases hd' j with h | h <;> simp [h]

/-- **The exponent bound of the canonical form is sharp.** For $m \ge 1$ and a nonzero constant
$c/m \in X_m$, the level $x = (m - 1)/m$ satisfies $x^{c - 1} \odot \tfrac{c}{m} = \tfrac1m$
and $x^{c} \odot \tfrac{c}{m} = 0$, where $\odot$ is the truncated product
$x \odot y = \max\{0, x + y - 1\}$ and $x^p$ is the $p$-fold truncated product of $x$ with
$x^0 = 1$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Proposition 19 and its proof, p. 10)][garciagalofre2025beyond]. -/
theorem pow_mul_const_sharp (c : MVChain m) (hc : c ≠ 0) :
    (((⟨⟨m - 1, by omega⟩⟩ : MVChain m) ^ ((c.num : ℕ) - 1) * c).num : ℕ) = 1 ∧
      (((⟨⟨m - 1, by omega⟩⟩ : MVChain m) ^ (c.num : ℕ) * c).num : ℕ) = 0 := by
  have hc0 := pos_of_ne_zero hc
  have hcm := num_le c
  simp only [num_mul, num_pow]
  have h1 : m - (m - 1) = 1 := by omega
  rw [h1, mul_one, mul_one]
  omega

/-- **Signed wiring diagram for $\odot$-neg networks.** A signed, weighted graph on the genes
$1, \dots, n$ and a constant node $C$: for each target gene $k$, an activating edge from gene $i$
to $k$ of weight $p_{ki} \ge 1$, an inhibitory edge from gene $j$ to $k$ of weight
$q_{kj} \ge 1$, and an edge from $C$ to $k$ labelled by a level $c_k/m \in X_m$. A weight
$0$ means that the edge is absent.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: introduced here, for the wiring diagrams of $\odot$-neg networks of [J. García Galofre,
M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein, *Beyond Boolean networks:
new tools for the steady state analysis of multivalued networks* (§3, pp. 9–10, after
Definition 17)][garciagalofre2025beyond], which are drawn there as labelled graphs with vertex
set $\{1, \dots, n, C\}$. -/
structure WiringDiagram (m n : ℕ) where
  /-- The weight $p_{ki}$ of the activating edge from gene $i$ to gene $k$. -/
  act : Fin n → Fin n → ℕ
  /-- The weight $q_{kj}$ of the inhibitory edge from gene $j$ to gene $k$. -/
  inh : Fin n → Fin n → ℕ
  /-- The level $c_k/m$ on the edge from the constant node to gene $k$. -/
  const : Fin n → MVChain m

/-- **$\odot$-neg network of a wiring diagram.** The map $F : X_m^n \to X_m^n$ whose coordinate
$k$ is $F_k(x) = \bigodot_{i} x_i^{p_{ki}} \odot \bigodot_{j} (\neg x_j)^{q_{kj}} \odot
\tfrac{c_k}{m}$, where $p_{ki}$ and $q_{kj}$ are the weights of the activating and inhibitory
edges into gene $k$ (weight $0$ for an absent edge), $c_k/m$ is the label of the edge from the
constant node, $\odot$ is the truncated product $x \odot y = \max\{0, x + y - 1\}$,
$\neg x = 1 - x$, $x^p$ is the $p$-fold truncated product of $x$ with $x^0 = 1$, and $i, j$
range over $\{1, \dots, n\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(§3, pp. 9–10, after Definition 17)][garciagalofre2025beyond], where the coordinates are
written with the powers $x^k$ of Definition 6, (8), p. 5, defined there for positive integers
$k$. -/
def WiringDiagram.network (D : WiringDiagram m n) (x : Fin n → MVChain m) : Fin n → MVChain m :=
  fun k => odotNeg (D.act k) (D.inh k) (D.const k) x

/-- **A canonical wiring diagram is determined by its network.** Call a wiring diagram
canonical when, for every gene $k$, either its constant label is $0$ and no edge enters $k$,
or its constant label $c_k/m$ is nonzero, no gene sends both an activating and an inhibitory
edge to $k$, and every edge weight into $k$ is at most $c_k$. Two canonical wiring diagrams
on $n$ genes over $X_m$ with the same $\odot$-neg network $F : X_m^n \to X_m^n$ are equal.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: derived here, from the uniqueness of the canonical form in [J. García Galofre,
M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein, *Beyond Boolean networks:
new tools for the steady state analysis of multivalued networks* (Theorem 20,
pp. 10–11)][garciagalofre2025beyond]; the correspondence between wiring diagrams and $\odot$-neg
networks is described in words there (§3, p. 9). -/
theorem WiringDiagram.eq_of_network_eq {D D' : WiringDiagram m n}
    (hD : ∀ k, (D.const k = 0 ∧ D.act k = 0 ∧ D.inh k = 0) ∨
      (D.const k ≠ 0 ∧ (∀ j, D.act k j = 0 ∨ D.inh k j = 0) ∧
        ∀ j, D.act k j ≤ (D.const k).num ∧ D.inh k j ≤ (D.const k).num))
    (hD' : ∀ k, (D'.const k = 0 ∧ D'.act k = 0 ∧ D'.inh k = 0) ∨
      (D'.const k ≠ 0 ∧ (∀ j, D'.act k j = 0 ∨ D'.inh k j = 0) ∧
        ∀ j, D'.act k j ≤ (D'.const k).num ∧ D'.inh k j ≤ (D'.const k).num))
    (h : D.network = D'.network) : D = D' := by
  have hk : ∀ k, odotNeg (D'.act k) (D'.inh k) (D'.const k) =
      odotNeg (D.act k) (D.inh k) (D.const k) := fun k =>
    funext fun x => (congrFun (congrFun h x) k).symm
  -- a nonzero canonical row does not vanish at its base point
  have hne : ∀ (p q : Fin n → ℕ) (c : MVChain m), c ≠ 0 → (∀ j, p j = 0 ∨ q j = 0) →
      odotNeg p q c ≠ fun _ => 0 := fun p q c hc hd he => by
    have := congrArg (fun f => ((f (fun j => if q j = 0 then (1 : MVChain m) else 0)).num : ℕ))
      he
    simp only [num_odotNeg_base, num_zero] at this
    rw [Finset.sum_eq_zero fun j _ => by
      rcases hd j with h | h <;> by_cases hq : q j = 0 <;> simp [h, hq]] at this
    have := pos_of_ne_zero hc
    omega
  have hz : ∀ (c : MVChain m), odotNeg (0 : Fin n → ℕ) 0 c = fun _ => c := fun c => by
    funext x
    simp [odotNeg]
  have hrow : ∀ k, D.act k = D'.act k ∧ D.inh k = D'.inh k ∧ D.const k = D'.const k := by
    intro k
    rcases hD k with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      rcases hD' k with ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩
    · exact ⟨h1.trans h1'.symm, h2.trans h2'.symm, h0.trans h0'.symm⟩
    · exact absurd ((hk k).trans (by rw [h1, h2, h0, hz])) (hne _ _ _ h0' h1')
    · exact absurd ((hk k).symm.trans (by rw [h1', h2', h0', hz])) (hne _ _ _ h0 h1)
    · obtain ⟨a, b, c⟩ := canonical_unique h0 h1 h2 h2' (hk k)
      exact ⟨a.symm, b.symm, c.symm⟩
  cases D
  cases D'
  simp only [WiringDiagram.mk.injEq]
  exact ⟨funext fun k => (hrow k).1, funext fun k => (hrow k).2.1, funext fun k => (hrow k).2.2⟩

/-- **Expression in $\odot$, $\neg$ and constants.** A term built from the variables $x_1, \dots,
x_n$ and the constants $c/m \in X_m$ with the negation $\neg$ and the truncated product $\odot$,
read on $X_m$ as $\neg x = 1 - x$ and $x \odot y = \max\{0, x + y - 1\}$. Here $m$ is a natural
number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the level set has a single
element, which is both $0$ and $1$.

Source: introduced here, for the expressions in $\odot$, $\neg$ and constant functions of
[J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Theorem 11, p. 6; Definition 21, p. 11)][garciagalofre2025beyond]. -/
inductive MVExpr (n m : ℕ) : Type
  /-- The variable $x_i$. -/
  | var (i : Fin n) : MVExpr n m
  /-- The constant $c/m$. -/
  | const (c : MVChain m) : MVExpr n m
  /-- The negation $\neg e$. -/
  | neg (e : MVExpr n m) : MVExpr n m
  /-- The truncated product $e_1 \odot e_2$. -/
  | odot (e₁ e₂ : MVExpr n m) : MVExpr n m

/-- **Value of an expression in $\odot$, $\neg$ and constants.** At $x \in X_m^n$, a variable $x_i$
takes the value $x_i$, a constant $c/m$ the value $c/m$, $\neg e$ the value $1 - v$ and $e_1 \odot
e_2$ the value $\max\{0, v_1 + v_2 - 1\}$, where $v$, $v_1$, $v_2$ are the values of $e$, $e_1$,
$e_2$. Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Definition 1, (2) and (4), p. 4)][garciagalofre2025beyond]. -/
def MVExpr.eval : MVExpr n m → (Fin n → MVChain m) → MVChain m
  | .var i, x => x i
  | .const c, _ => c
  | .neg e, x => MVChain.neg (e.eval x)
  | .odot e₁ e₂, x => e₁.eval x * e₂.eval x

/-- Functions given by some expression. -/
private def Expressible (f : (Fin n → MVChain m) → MVChain m) : Prop :=
  ∃ e : MVExpr n m, e.eval = f

private lemma Expressible.const (c : MVChain m) : Expressible (n := n) fun _ => c :=
  ⟨.const c, rfl⟩

private lemma Expressible.neg {f : (Fin n → MVChain m) → MVChain m} (hf : Expressible f) :
    Expressible fun x => MVChain.neg (f x) := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨.neg e, rfl⟩

private lemma Expressible.mul {f g : (Fin n → MVChain m) → MVChain m} (hf : Expressible f)
    (hg : Expressible g) : Expressible fun x => f x * g x := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e', rfl⟩ := hg
  exact ⟨.odot e e', rfl⟩

private lemma Expressible.add {f g : (Fin n → MVChain m) → MVChain m} (hf : Expressible f)
    (hg : Expressible g) : Expressible fun x => f x + g x := by
  simp only [add_eq_neg_mul_neg]
  exact (hf.neg.mul hg.neg).neg

private lemma Expressible.pow {f : (Fin n → MVChain m) → MVChain m} (hf : Expressible f)
    (k : ℕ) : Expressible fun x => f x ^ k := by
  induction k with
  | zero => simpa using Expressible.const 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

private lemma Expressible.sum {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → MVChain m) → MVChain m} (hf : ∀ i, Expressible (f i)) :
    Expressible fun x => ∑ i ∈ s, f i x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ Expressible (fun _ _ => Expressible.add) (Expressible.const 0)
    fun i _ => hf i

private lemma Expressible.prod {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → MVChain m) → MVChain m} (hf : ∀ i, Expressible (f i)) :
    Expressible fun x => ∏ i ∈ s, f i x := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ Expressible (fun _ _ => Expressible.mul) (Expressible.const 1)
    fun i _ => hf i

private lemma num_pow_self (z : MVChain m) :
    ((z ^ m).num : ℕ) = if (z.num : ℕ) = m then m else 0 := by
  rw [num_pow]
  have := num_le z
  split_ifs with h
  · rw [h]
    simp
  · have h1 : 1 ≤ m - (z.num : ℕ) := by omega
    have := Nat.mul_le_mul_left m h1
    omega

/-- The indicator of the level $a$: $(y \oplus \neg a)^m \odot (\neg y \oplus a)^m$. -/
private lemma indicator_eq (a y : MVChain m) :
    (y + MVChain.neg a) ^ m * (MVChain.neg y + a) ^ m = if y = a then 1 else 0 := by
  apply ext_num
  have ha := num_le a
  have hy := num_le y
  rw [num_mul, num_pow_self, num_pow_self, num_add, num_add, num_neg, num_neg,
    apply_ite (fun z : MVChain m => (z.num : ℕ)), num_one, num_zero]
  have hiff : y = a ↔ (y.num : ℕ) = a.num := ⟨fun h => h ▸ rfl, ext_num⟩
  simp only [hiff]
  split_ifs <;> omega

private lemma Expressible.var (i : Fin n) : Expressible (m := m) fun x => x i := ⟨.var i, rfl⟩

/-- **Functional completeness of $\odot$, $\neg$ and constants.** For every $n \in \mathbb{N}$ and
every natural number $m$, the one-level case $m = 0$ included, every function $f : X_m^n \to X_m$ is
the value of some expression built from the variables $x_1, \dots, x_n$ and constants $c/m \in X_m$
with the negation $\neg x = 1 - x$ and the truncated product $x \odot y = \max\{0, x + y - 1\}$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the level
set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Theorem 11, p. 6)][garciagalofre2025beyond], stated there for $m \ge 1$. -/
theorem MVExpr.exists_eval_eq (f : (Fin n → MVChain m) → MVChain m) :
    ∃ e : MVExpr n m, e.eval = f := by
  classical
  have hδ : ∀ a : Fin n → MVChain m, Expressible fun x =>
      ∏ i, (x i + MVChain.neg (a i)) ^ m * (MVChain.neg (x i) + a i) ^ m := fun a =>
    Expressible.prod _ fun i =>
      (((Expressible.var i).add (Expressible.const _)).pow m).mul
        (((Expressible.var i).neg.add (Expressible.const _)).pow m)
  have hsum := Expressible.sum (Finset.univ : Finset (Fin n → MVChain m))
    (f := fun a x => f a * ∏ i, (x i + MVChain.neg (a i)) ^ m * (MVChain.neg (x i) + a i) ^ m)
    fun a => (Expressible.const (f a)).mul (hδ a)
  obtain ⟨e, he⟩ := hsum
  refine ⟨e, he.trans (funext fun x => ?_)⟩
  simp only [indicator_eq]
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ hax
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ a i := by
      by_contra h
      push Not at h
      exact hax (funext h).symm
    have h0 : (∏ j, if x j = a j then (1 : MVChain m) else 0) = 0 :=
      Finset.prod_eq_zero (f := fun j => if x j = a j then (1 : MVChain m) else 0)
        (Finset.mem_univ i) (by split_ifs with h; exacts [absurd h hi, rfl])
    rw [h0, mul_zero]
  · simp

/-- **Depth of an expression in $\odot$, $\neg$ and constants.** For an expression built from
variables and constants of $X_m$ with the negation $\neg$ and the truncated product $\odot$, the
number of places where a negation is applied to a truncated product, that is, the number of
subexpressions of the form $\neg(e_1 \odot e_2)$, counted with multiplicity. Here $m$ is a natural
number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the level set has a single
element, which is both $0$ and $1$.

Source: introduced here, for the depth $\mu(f)$ of [J. García Galofre, M. Pérez Millán,
A. Galarza Rial, R. Laubenbacher and A. Dickenstein, *Beyond Boolean networks: new tools for the
steady state analysis of multivalued networks* (Definition 21 and Algorithm 1,
p. 11)][garciagalofre2025beyond], which is defined there as the number of new variables that
Algorithm 1 introduces, one for each negated product of two or more factors. -/
def MVExpr.depth : MVExpr n m → ℕ
  | .var _ => 0
  | .const _ => 0
  | .neg (.odot e₁ e₂) => e₁.depth + e₂.depth + 1
  | .neg e => e.depth
  | .odot e₁ e₂ => e₁.depth + e₂.depth

/-- $\odot$-neg functions with variables indexed by any finite type. -/
private def odotNegG {V : Type} [Fintype V] (p q : V → ℕ) (c : MVChain m) (x : V → MVChain m) :
    MVChain m :=
  (∏ j, x j ^ p j) * (∏ j, MVChain.neg (x j) ^ q j) * c

private def IsOdotNegG {V : Type} [Fintype V] (f : (V → MVChain m) → MVChain m) : Prop :=
  ∃ (p q : V → ℕ) (c : MVChain m), f = odotNegG p q c

/-- Constants, variables and negated variables. -/
private def IsLiteral {V : Type} (f : (V → MVChain m) → MVChain m) : Prop :=
  (∃ c, f = fun _ => c) ∨ (∃ v, f = fun y => y v) ∨ (∃ v, f = fun y => MVChain.neg (y v))

private lemma IsLiteral.neg {V : Type} {f : (V → MVChain m) → MVChain m} (hf : IsLiteral f) :
    IsLiteral fun y => MVChain.neg (f y) := by
  rcases hf with ⟨c, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact Or.inl ⟨MVChain.neg c, rfl⟩
  · exact Or.inr (Or.inr ⟨v, rfl⟩)
  · exact Or.inr (Or.inl ⟨v, by simp⟩)

private lemma IsLiteral.comp {V V' : Type} {f : (V → MVChain m) → MVChain m} (hf : IsLiteral f)
    (ι : V → V') : IsLiteral fun y : V' → MVChain m => f (y ∘ ι) := by
  rcases hf with ⟨c, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr (Or.inl ⟨ι v, rfl⟩)
  · exact Or.inr (Or.inr ⟨ι v, rfl⟩)

private lemma IsLiteral.isOdotNegG {V : Type} [Fintype V]
    {f : (V → MVChain m) → MVChain m} (hf : IsLiteral f) : IsOdotNegG f := by
  classical
  rcases hf with ⟨c, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact ⟨0, 0, c, funext fun x => by simp [odotNegG]⟩
  · exact ⟨fun j => if j = v then 1 else 0, 0, 1, funext fun x => by
      simp [odotNegG]⟩
  · exact ⟨0, fun j => if j = v then 1 else 0, 1, funext fun x => by
      simp [odotNegG]⟩

private lemma isLiteral_var {V : Type} (v : V) : IsLiteral (m := m) fun y => y v :=
  Or.inr (Or.inl ⟨v, rfl⟩)

private lemma isLiteral_const {V : Type} (c : MVChain m) : IsLiteral (V := V) fun _ => c :=
  Or.inl ⟨c, rfl⟩

private lemma isLiteral_negVar {V : Type} (v : V) :
    IsLiteral (m := m) fun y => MVChain.neg (y v) :=
  Or.inr (Or.inr ⟨v, rfl⟩)

private lemma IsOdotNegG.mul {V : Type} [Fintype V] {f g : (V → MVChain m) → MVChain m}
    (hf : IsOdotNegG f) (hg : IsOdotNegG g) : IsOdotNegG fun y => f y * g y := by
  obtain ⟨p, q, c, rfl⟩ := hf
  obtain ⟨p', q', c', rfl⟩ := hg
  refine ⟨p + p', q + q', c * c', funext fun x => ?_⟩
  simp only [odotNegG, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ac_rfl

private lemma IsOdotNegG.comp {V V' : Type} [Fintype V] [Fintype V']
    {f : (V → MVChain m) → MVChain m} (hf : IsOdotNegG f) (ι : V → V') :
    IsOdotNegG fun y : V' → MVChain m => f (y ∘ ι) := by
  classical
  obtain ⟨p, q, c, rfl⟩ := hf
  refine ⟨fun w => ∑ v ∈ Finset.univ.filter (fun v => ι v = w), p v,
    fun w => ∑ v ∈ Finset.univ.filter (fun v => ι v = w), q v, c, funext fun y => ?_⟩
  have key : ∀ (r : V → ℕ) (z : V' → MVChain m),
      ∏ w, z w ^ (∑ v ∈ Finset.univ.filter (fun v => ι v = w), r v) = ∏ v, z (ι v) ^ r v :=
    fun r z => by
      rw [← Finset.prod_fiberwise Finset.univ ι (fun v => z (ι v) ^ r v)]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
  simp only [odotNegG, Function.comp_apply]
  rw [key p y, key q (fun w => MVChain.neg (y w))]

/-- A realization of an expression: auxiliary variables `W` with $\odot$-neg update rules `aux`
whose equations have the unique solution `U x`, and a $\odot$-neg rule `main` (a literal when the
expression is not a product) that agrees with the expression once the auxiliary variables take
their values `U x`. -/
private def Realizes (e : MVExpr n m) (W : Type) [Fintype W]
    (main : (Fin n ⊕ W → MVChain m) → MVChain m) (aux : W → (Fin n ⊕ W → MVChain m) → MVChain m)
    (U : (Fin n → MVChain m) → W → MVChain m) : Prop :=
  Fintype.card W ≤ e.depth ∧ IsOdotNegG main ∧
    ((∀ e₁ e₂, e ≠ .odot e₁ e₂) → IsLiteral main) ∧ (∀ w, IsOdotNegG (aux w)) ∧
    (∀ x w, U x w = aux w (Sum.elim x (U x))) ∧
    (∀ x u, (∀ w, u w = aux w (Sum.elim x u)) → u = U x) ∧
    (∀ x, main (Sum.elim x (U x)) = e.eval x)

private lemma exists_realizes (e : MVExpr n m) :
    ∃ (W : Type) (_ : Fintype W) (main : (Fin n ⊕ W → MVChain m) → MVChain m)
      (aux : W → (Fin n ⊕ W → MVChain m) → MVChain m) (U : (Fin n → MVChain m) → W → MVChain m),
      Realizes e W main aux U := by
  classical
  induction e with
  | var i =>
    refine ⟨Empty, inferInstance, fun y => y (.inl i), fun w => w.elim, fun _ w => w.elim,
      by simp [MVExpr.depth], (isLiteral_var (Sum.inl i)).isOdotNegG,
      fun _ => isLiteral_var (Sum.inl i), fun w => w.elim, fun _ w => w.elim,
      fun _ _ _ => funext fun w => w.elim, fun _ => rfl⟩
  | const c =>
    refine ⟨Empty, inferInstance, fun _ => c, fun w => w.elim, fun _ w => w.elim,
      by simp [MVExpr.depth], (isLiteral_const c).isOdotNegG,
      fun _ => isLiteral_const c, fun w => w.elim, fun _ w => w.elim,
      fun _ _ _ => funext fun w => w.elim, fun _ => rfl⟩
  | odot e₁ e₂ ih₁ ih₂ =>
    obtain ⟨W₁, _, main₁, aux₁, U₁, hc₁, hm₁, -, ha₁, hU₁, hu₁, he₁⟩ := ih₁
    obtain ⟨W₂, _, main₂, aux₂, U₂, hc₂, hm₂, -, ha₂, hU₂, hu₂, he₂⟩ := ih₂
    let l₁ : Fin n ⊕ W₁ → Fin n ⊕ (W₁ ⊕ W₂) := Sum.map id .inl
    let l₂ : Fin n ⊕ W₂ → Fin n ⊕ (W₁ ⊕ W₂) := Sum.map id .inr
    have hl₁ : ∀ (x : Fin n → MVChain m) (u : W₁ ⊕ W₂ → MVChain m),
        Sum.elim x u ∘ l₁ = Sum.elim x (u ∘ .inl) := fun x u => by
      funext v; cases v <;> rfl
    have hl₂ : ∀ (x : Fin n → MVChain m) (u : W₁ ⊕ W₂ → MVChain m),
        Sum.elim x u ∘ l₂ = Sum.elim x (u ∘ .inr) := fun x u => by
      funext v; cases v <;> rfl
    refine ⟨W₁ ⊕ W₂, inferInstance, fun y => main₁ (y ∘ l₁) * main₂ (y ∘ l₂),
      Sum.elim (fun w y => aux₁ w (y ∘ l₁)) (fun w y => aux₂ w (y ∘ l₂)),
      fun x => Sum.elim (U₁ x) (U₂ x), ?_, (hm₁.comp l₁).mul (hm₂.comp l₂),
      fun h => absurd rfl (h e₁ e₂), ?_, ?_, ?_, fun x => ?_⟩
    · simp only [Fintype.card_sum, MVExpr.depth]
      omega
    · rintro (w | w)
      · exact (ha₁ w).comp l₁
      · exact (ha₂ w).comp l₂
    · intro x w
      cases w with
      | inl w => simpa [hl₁] using hU₁ x w
      | inr w => simpa [hl₂] using hU₂ x w
    · intro x u hu
      have h₁ : u ∘ .inl = U₁ x := hu₁ x _ fun w => by simpa [hl₁] using hu (.inl w)
      have h₂ : u ∘ .inr = U₂ x := hu₂ x _ fun w => by simpa [hl₂] using hu (.inr w)
      funext w
      cases w with
      | inl w => exact congrFun h₁ w
      | inr w => exact congrFun h₂ w
    · have a₁ := hl₁ x (Sum.elim (U₁ x) (U₂ x))
      have a₂ := hl₂ x (Sum.elim (U₁ x) (U₂ x))
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at a₁ a₂
      simp only [MVExpr.eval, ← he₁, ← he₂, a₁, a₂]
  | neg e ih =>
    obtain ⟨W, _, main, aux, U, hc, hm, hl, ha, hU, hu, he⟩ := ih
    by_cases hprod : ∃ e₁ e₂, e = .odot e₁ e₂
    · obtain ⟨e₁, e₂, rfl⟩ := hprod
      -- a new variable for the negated product
      let l : Fin n ⊕ W → Fin n ⊕ Option W := Sum.map id some
      have hl' : ∀ (x : Fin n → MVChain m) (u : Option W → MVChain m),
          Sum.elim x u ∘ l = Sum.elim x (u ∘ some) := fun x u => by
        funext v; cases v <;> rfl
      refine ⟨Option W, inferInstance, fun y => MVChain.neg (y (.inr none)),
        fun o y => o.elim (main (y ∘ l)) fun w => aux w (y ∘ l),
        fun x o => o.elim (main (Sum.elim x (U x))) (U x), ?_,
        (isLiteral_negVar (Sum.inr none)).isOdotNegG,
        fun _ => isLiteral_negVar (Sum.inr none), ?_, ?_, ?_, fun x => ?_⟩
      · simp only [Fintype.card_option, MVExpr.depth] at hc ⊢
        omega
      · rintro (_ | w)
        · exact hm.comp l
        · exact (ha w).comp l
      · intro x o
        have hx : Sum.elim x (fun o => o.elim (main (Sum.elim x (U x))) (U x)) ∘ l =
            Sum.elim x (U x) := by rw [hl']; rfl
        cases o with
        | none =>
          change main (Sum.elim x (U x)) = main ((Sum.elim x fun o =>
            o.elim (main (Sum.elim x (U x))) (U x)) ∘ l)
          rw [hx]
        | some w =>
          change U x w = aux w ((Sum.elim x fun o => o.elim (main (Sum.elim x (U x))) (U x)) ∘ l)
          rw [hx]
          exact hU x w
      · intro x u hu'
        have hs : u ∘ some = U x := hu x _ fun w => by simpa [hl'] using hu' (some w)
        funext o
        cases o with
        | none =>
          have := hu' none
          simp only [Option.elim, hl', hs] at this
          exact this
        | some w => exact congrFun hs w
      · simp only [Option.elim, MVExpr.eval]
        rw [he x]
        rfl
    · push Not at hprod
      have hlit := hl hprod
      refine ⟨W, inferInstance, fun y => MVChain.neg (main y), aux, U, ?_, hlit.neg.isOdotNegG,
        fun _ => hlit.neg, ha, hU, hu, fun x => by simp [MVExpr.eval, he x]⟩
      cases e with
      | odot e₁ e₂ => exact absurd rfl (hprod e₁ e₂)
      | _ => simpa [MVExpr.depth] using hc

/-- **Reduction of a multivalued network to a $\odot$-neg network.** Let
$F : X_m^{n_1} \to X_m^{n_1}$ be a network whose coordinates are given by expressions
$t_1, \dots, t_{n_1}$ built from the variables, constants $c/m \in X_m$, the negation
$\neg x = 1 - x$ and the truncated product $x \odot y = \max\{0, x + y - 1\}$, and let
$\mu(F)$ be the total number of subexpressions of the form $\neg(e_1 \odot e_2)$ in these
expressions. Then there are $k \le \mu(F)$, a network $\overline{F} : X_m^{n_1 + k} \to
X_m^{n_1 + k}$ each of whose coordinates is a $\odot$-neg function, and a map
$U : X_m^{n_1} \to X_m^{k}$ such that the first $n_1$ coordinates of
$\overline{F}(x, U(x))$ are $F(x)$ for every $x \in X_m^{n_1}$, and keeping only the first
$n_1$ coordinates maps the fixed points of $\overline{F}$ bijectively onto the fixed points of
$F$. Here a coordinate of $\overline{F}$ is a $\odot$-neg function when it has the form
$y \mapsto \bigodot_{j} y_j^{p_j} \odot \bigodot_{j} (\neg y_j)^{q_j} \odot \tfrac{c}{m}$ with
$j$ ranging over $\{1, \dots, n_1 + k\}$, $p_j, q_j \in \mathbb{N}$, $c \in \{0, \dots, m\}$,
and powers taken as iterated truncated products with $y_j^0 = 1$.
Here $m$ is a natural number and $X_m = \{0, 1/m, \dots, 1\}$ for $m \ge 1$; for $m = 0$ the
level set has a single element, which is both $0$ and $1$.

Source: [J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher and A. Dickenstein,
*Beyond Boolean networks: new tools for the steady state analysis of multivalued networks*
(Theorem 26 and (17)–(18), p. 12; proof, p. 13)][garciagalofre2025beyond], which states it
there for $m \ge 1$, for the network $\overline{F}$ that Algorithm 1 (p. 11) builds and for the
map $U$ defined by the recursion (17). -/
theorem MVExpr.exists_odotNeg_network {n₁ : ℕ} (t : Fin n₁ → MVExpr n₁ m) :
    ∃ (k : ℕ) (G : (Fin (n₁ + k) → MVChain m) → Fin (n₁ + k) → MVChain m)
      (U : (Fin n₁ → MVChain m) → Fin k → MVChain m),
      k ≤ ∑ i, (t i).depth ∧ (∀ j, IsOdotNeg fun y => G y j) ∧
      (∀ x i, G (Fin.append x (U x)) (Fin.castAdd k i) = (t i).eval x) ∧
      Set.BijOn (fun y i => y (Fin.castAdd k i)) {y | Function.IsFixedPt G y}
        {x | Function.IsFixedPt (fun x i => (t i).eval x) x} := by
  classical
  choose W hW main aux U hR using fun i => exists_realizes (t i)
  let _ : ∀ i, Fintype (W i) := hW
  -- the network on the original variables and all auxiliary variables
  let lift : (i : Fin n₁) → Fin n₁ ⊕ W i → Fin n₁ ⊕ (Σ i, W i) := fun i => Sum.map id (Sigma.mk i)
  have hlift : ∀ (z : Fin n₁ ⊕ (Σ i, W i) → MVChain m) i,
      z ∘ lift i = Sum.elim (z ∘ .inl) fun w => z (.inr ⟨i, w⟩) := fun z i => by
    funext v; cases v <;> rfl
  let G₀ : (Fin n₁ ⊕ (Σ i, W i) → MVChain m) → Fin n₁ ⊕ (Σ i, W i) → MVChain m :=
    fun z v => Sum.elim (fun i => main i (z ∘ lift i)) (fun s => aux s.1 s.2 (z ∘ lift s.1)) v
  let U₀ : (Fin n₁ → MVChain m) → (Σ i, W i) → MVChain m := fun x s => U s.1 x s.2
  have hz₀ : ∀ x i, Sum.elim x (U₀ x) ∘ lift i = Sum.elim x (U i x) := fun x i => by
    rw [hlift]; rfl
  have hG₀ : ∀ x i, G₀ (Sum.elim x (U₀ x)) (.inl i) = (t i).eval x := fun x i => by
    change main i (Sum.elim x (U₀ x) ∘ lift i) = _
    rw [hz₀]
    exact (hR i).2.2.2.2.2.2 x
  -- fixed points of the extended network
  have hfix₀ : ∀ z : Fin n₁ ⊕ (Σ i, W i) → MVChain m, (∀ v, G₀ z v = z v) ↔
      ((∀ i, (fun w => z (.inr ⟨i, w⟩)) = U i (z ∘ .inl)) ∧
        ∀ i, (t i).eval (z ∘ .inl) = z (.inl i)) := fun z => by
    constructor
    · intro hz
      have hu : ∀ i, (fun w => z (.inr ⟨i, w⟩)) = U i (z ∘ .inl) := fun i =>
        (hR i).2.2.2.2.2.1 _ _ fun w => by
          have := hz (.inr ⟨i, w⟩)
          simp only [G₀, Sum.elim_inr, hlift] at this
          exact this.symm
      refine ⟨hu, fun i => ?_⟩
      have := hz (.inl i)
      simp only [G₀, Sum.elim_inl, hlift, hu] at this
      rw [← this, ← (hR i).2.2.2.2.2.2]
    · rintro ⟨hu, hx⟩ (i | ⟨i, w⟩)
      · simp only [G₀, Sum.elim_inl, hlift, hu]
        rw [(hR i).2.2.2.2.2.2, hx]
      · simp only [G₀, Sum.elim_inr, hlift, hu]
        rw [← (hR i).2.2.2.2.1, ← hu]
  -- transport to `Fin (n₁ + k)`
  let k := Fintype.card (Σ i, W i)
  let eW : (Σ i, W i) ≃ Fin k := Fintype.equivFin _
  let E : Fin n₁ ⊕ (Σ i, W i) ≃ Fin (n₁ + k) :=
    (Equiv.sumCongr (Equiv.refl _) eW).trans finSumFinEquiv
  have hEl : ∀ i, E (.inl i) = Fin.castAdd k i := fun i => rfl
  have hEr : ∀ s, E (.inr s) = Fin.natAdd n₁ (eW s) := fun s => rfl
  let G : (Fin (n₁ + k) → MVChain m) → Fin (n₁ + k) → MVChain m :=
    fun y j => G₀ (y ∘ E) (E.symm j)
  let Ux : (Fin n₁ → MVChain m) → Fin k → MVChain m := fun x => U₀ x ∘ eW.symm
  have happ : ∀ x, Fin.append x (Ux x) ∘ E = Sum.elim x (U₀ x) := fun x => by
    funext v
    cases v with
    | inl i => simp [hEl]
    | inr s => simp [hEr, Ux]
  have hfix : ∀ y, Function.IsFixedPt G y ↔ ∀ v, G₀ (y ∘ E) v = (y ∘ E) v := fun y => by
    constructor
    · intro hy v
      have := congrFun hy (E v)
      simpa [G] using this
    · intro hy
      funext j
      have := hy (E.symm j)
      simpa [G] using this
  refine ⟨k, G, Ux, ?_, fun j => ?_, fun x i => ?_, ⟨?_, ?_, ?_⟩⟩
  · simp only [k, Fintype.card_sigma]
    exact Finset.sum_le_sum fun i _ => (hR i).1
  · have hco : IsOdotNegG fun z : Fin n₁ ⊕ (Σ i, W i) → MVChain m => G₀ z (E.symm j) := by
      cases E.symm j with
      | inl i => exact (hR i).2.1.comp (lift i)
      | inr s => exact ((hR s.1).2.2.2.1 s.2).comp (lift s.1)
    obtain ⟨p, q, c, hpqc⟩ := hco.comp E
    exact ⟨p, q, c, hpqc⟩
  · change G₀ (Fin.append x (Ux x) ∘ E) (E.symm (Fin.castAdd k i)) = _
    rw [happ, ← hEl, Equiv.symm_apply_apply, hG₀]
  · intro y hy
    obtain ⟨-, hx⟩ := (hfix₀ _).1 ((hfix y).1 hy)
    funext i
    exact hx i
  · intro y₁ hy₁ y₂ hy₂ hπ
    obtain ⟨hu₁, -⟩ := (hfix₀ _).1 ((hfix y₁).1 hy₁)
    obtain ⟨hu₂, -⟩ := (hfix₀ _).1 ((hfix y₂).1 hy₂)
    have hl : (y₁ ∘ E) ∘ Sum.inl = (y₂ ∘ E) ∘ Sum.inl := by
      funext i
      exact congrFun hπ i
    have hzz : y₁ ∘ E = y₂ ∘ E := by
      funext v
      cases v with
      | inl i => exact congrFun hl i
      | inr s =>
        have h₁ := congrFun (hu₁ s.1) s.2
        have h₂ := congrFun (hu₂ s.1) s.2
        simp only [Function.comp_apply] at h₁ h₂ ⊢
        rw [h₁, h₂, hl]
    funext j
    simpa using congrFun hzz (E.symm j)
  · intro x hx
    refine ⟨Fin.append x (Ux x), (hfix _).2 ?_, ?_⟩
    · rw [happ, hfix₀]
      refine ⟨fun i => rfl, fun i => ?_⟩
      exact congrFun hx i
    · funext i
      simp

end Domains.Biology.Dynamics.LukasiewiczNetworks
