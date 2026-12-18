/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

/-!
# Field operations for linear encoding and syndrome calculation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Propositions 2.3.4–2.3.5, p. 38; The propositions give finite-field upper bounds of orders
nk for encoding and n(n−k) for detection. Here dense dot products over any field are
instrumented to count the additions and multiplications actually charged. -/

public section

namespace Cslib.CodingTheory.LinearCode

open Matrix Finset

variable {F : Type*} [Field F]

private def chargedProduct (a b : F) : F × ℕ := (a * b, 1)

private def chargedAdd (u v : F × ℕ) : F × ℕ := (u.1 + v.1, u.2 + v.2 + 1)

private def chargedDot : (k : ℕ) → (Fin k → F) → (Fin k → F) → F × ℕ
  | 0, _, _ => (0, 0)
  | k + 1, x, y => chargedAdd (chargedProduct (x 0) (y 0))
      (chargedDot k (fun i ↦ x i.succ) (fun i ↦ y i.succ))

private lemma chargedDot_spec (k : ℕ) (x y : Fin k → F) :
    chargedDot k x y = (x ⬝ᵥ y, 2 * k) := by
  induction k with
  | zero => simp [chargedDot, dotProduct]
  | succ k ih =>
    rw [chargedDot, ih]
    simp only [chargedAdd, chargedProduct, Prod.mk.injEq, dotProduct]
    rw [Fin.sum_univ_succ (fun i ↦ x i * y i)]
    exact ⟨rfl, by omega⟩

private def collect {n : ℕ} (rows : Fin n → F × ℕ) : (Fin n → F) × ℕ :=
  (fun i ↦ (rows i).1, ∑ i, (rows i).2)

/-- **Dense encoder with an operation count.** For a field $F$, a $k$-row, $n$-column matrix
$G$ and a message $x\in F^k$, return the vector of column dot products and the number of field
additions and multiplications used. Each dot product accumulates from zero; indexing and
constructing the output vector are not field operations.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Proposition 2.3.4, p. 38; the book bounds generator-matrix encoding by O(nk) field
operations. Here a zero-initialized dot product per column defines a counted encoder, excluding
indexing and output allocation from field arithmetic. -/
def countedEncode {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (x : Fin k → F) : (Fin n → F) × ℕ :=
  collect fun j ↦ chargedDot k x (fun i ↦ G i j)

/-- **Field cost of generator encoding.** For any field $F$, a matrix $G$ with $k$ rows and
$n$ columns and an input $x\in F^k$, the dense encoder computes $xG$ using exactly $2kn$
field operations, counting one for a multiplication or an addition, including additions to zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Proposition 2.3.4, p. 38; the proposition gives the finite-field asymptotic bound. Here
the dense computation agrees with xG and charges exactly 2kn operations over any field, even for
additions into an initially zero accumulator. -/
theorem countedEncode_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (x : Fin k → F) :
    countedEncode G x = (encode G x, 2 * k * n) := by
  apply Prod.ext
  · funext j
    exact congrArg Prod.fst (chargedDot_spec k x fun i ↦ G i j)
  · simp [countedEncode, collect, chargedDot_spec, Nat.mul_comm]

/-- **Dense syndrome with an operation count.** Given a matrix $H$ over a field $F$ with $r$
rows and $n$ columns and a received word $y\in F^n$, compute each row dot product with $y$.
Return the syndrome vector together with the count of field multiplications and additions,
starting every dot product at zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Proposition 2.3.5, p. 38; the proposition bounds error detection using a finite-field
parity-check matrix. Here a dense row-by-row syndrome calculation records a field multiplication
and addition per entry, not a comparison cost. -/
def countedSyndrome {r n : ℕ} (H : Matrix (Fin r) (Fin n) F) (y : Fin n → F) : (Fin r → F) × ℕ :=
  collect fun i ↦ chargedDot n (H i) y

/-- **Cost and acceptance of the parity-check computation.** For a field $F$, an $r$-by-$n$
check matrix $H$ and a received word $y\in F^n$, the dense algorithm returns $Hy$ using $2nr$
field additions and multiplications. Its computed syndrome is zero precisely for words in the
linear code defined by $H$. The cost does not count comparisons with zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Proposition 2.3.5, p. 38; the book gives O(n(n−k)) operations for finite-field code
membership via parity checks. Here r possibly redundant rows cost exactly 2nr field operations
and the computed syndrome vanishes exactly on the kernel, also over infinite fields. -/
theorem countedSyndrome_eq {r n : ℕ} (H : Matrix (Fin r) (Fin n) F) (y : Fin n → F) :
    countedSyndrome H y = (syndrome H y, 2 * n * r) ∧
      ((countedSyndrome H y).1 = 0 ↔ y ∈ ofParityCheck H) := by
  have h : countedSyndrome H y = (syndrome H y, 2 * n * r) := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (chargedDot_spec n (H i) y)
    · simp [countedSyndrome, collect, chargedDot_spec, Nat.mul_comm]
  exact ⟨h, by rw [h]; exact (mem_ofParityCheck (H := H) (c := y)).symm⟩

end Cslib.CodingTheory.LinearCode
