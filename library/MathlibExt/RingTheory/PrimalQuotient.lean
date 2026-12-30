/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Primal ideals with a specified prime

`PrimalQuotient.primal` compares all zero divisors of a quotient with the image of a prime
ideal. Unlike the vertices of the zero-divisor graph, this set includes zero for a proper ideal.
-/

@[expose] public section

namespace PrimalQuotient

variable {R : Type*} [CommRing R]

/-- The zero divisors of the quotient of a commutative ring $R$ by an ideal $I$. A class
belongs if it annihilates some nonzero class. It need not be nonzero itself. -/
def divisors (I : Ideal R) : Set (R ⧸ I) :=
  (nonZeroDivisors (R ⧸ I) : Set (R ⧸ I))ᶜ

/-- For any ideal $I$ of a commutative ring $R$, `divisors I` consists exactly of the classes
$z \in R/I$ with $zw = 0$ for some $w \ne 0$, by `notMem_nonZeroDivisors_iff_left`. -/
theorem divisors_eq (I : Ideal R) : divisors I = {z : R ⧸ I | ∃ w ≠ 0, z * w = 0} := by
  ext z
  change z ∉ nonZeroDivisors (R ⧸ I) ↔ _
  simp only [notMem_nonZeroDivisors_iff_left, Set.nonempty_def, Set.mem_ofPred_eq, and_comm]

/-- **Primal ideal with a specified prime.** Let $R$ be a commutative ring with $1 \ne 0$,
$I$ a nonzero proper ideal, and $Q$ a prime ideal containing $I$. Then $I$ is $Q$-primal if
the zero divisors of $R/I$, including zero, are exactly the classes of elements of $Q$.
The underscored hypotheses restrict the definition to this setting; the equality of sets
itself makes sense without them.

Source: [A. Badawi, *On 2-absorbing ideals of commutative rings* (§2, definition immediately
before Corollary 2.7, p. 421)][badawi2007absorbing] (not read; unverified) -/
def primal [_hR : Nontrivial R] (I Q : Ideal R) (_hi : I ≠ ⊥) (_hp : I ≠ ⊤)
    (_hq : Q.IsPrime) (_hle : I ≤ Q) : Prop :=
  divisors I = Ideal.Quotient.mk I '' (Q : Set R)

/-- **Representative criterion for primality.** In a nontrivial commutative ring, let $I$ be
a nonzero proper ideal and $Q$ a prime ideal containing $I$. The class of $x$ is a zero divisor
exactly when $xy \in I$ for some $y \notin I$, and lies in $Q/I$ exactly when $x \in Q$.
The zero class is a zero divisor. Thus $I$ is $Q$-primal exactly when the two tests agree
for every $x$. The tests use `Ideal.Quotient.eq_zero_iff_mem`, `Ideal.map_eq_image_of_surjective`
and `Ideal.mem_quotient_iff_mem`. Zero membership uses `zero_notMem_nonZeroDivisors`. -/
theorem rules [Nontrivial R] (I Q : Ideal R) (hi : I ≠ ⊥) (hp : I ≠ ⊤)
    (hq : Q.IsPrime) (hle : I ≤ Q) :
    (∀ x : R, Ideal.Quotient.mk I x ∈ divisors I ↔ ∃ y ∉ I, x * y ∈ I) ∧
    (∀ x : R, Ideal.Quotient.mk I x ∈ Ideal.Quotient.mk I '' (Q : Set R) ↔ x ∈ Q) ∧
    (0 : R ⧸ I) ∈ divisors I ∧
    (primal I Q hi hp hq hle ↔ ∀ x : R, (∃ y ∉ I, x * y ∈ I) ↔ x ∈ Q) := by
  have hmk := Ideal.Quotient.mk_surjective (I := I)
  have hdiv (x : R) : Ideal.Quotient.mk I x ∈ divisors I ↔ ∃ y ∉ I, x * y ∈ I := by
    rw [divisors_eq, Set.mem_ofPred_eq, hmk.exists]
    simp only [ne_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have him (x : R) : Ideal.Quotient.mk I x ∈ Ideal.Quotient.mk I '' (Q : Set R) ↔ x ∈ Q := by
    rw [← Ideal.map_eq_image_of_surjective _ hmk]
    exact Ideal.mem_quotient_iff_mem hle
  refine ⟨hdiv, him, ?_, ?_⟩
  · have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hp
    exact zero_notMem_nonZeroDivisors
  · rw [primal, ← Set.preimage_eq_preimage hmk, Set.ext_iff]
    simp only [Set.mem_preimage, hdiv, him]

end PrimalQuotient
