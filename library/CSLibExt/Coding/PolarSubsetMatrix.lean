/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.Colex
public import MathlibExt.InformationTheory.PolarTransform
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Fin

/-!
# The binary polar matrix in ordinary coordinate order

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320, and §16.8, Exercise 16.8, p. 342.
The definition gives the binary recursion and the exercise asks for an explicit self-inverse
matrix. Here the answer is a subset-incidence matrix in ordinary coordinate order.
-/

public section

namespace Cslib.CodingTheory.PolarSubset

open Finset Matrix

private abbrev K := ZMod 2

/-- **Binary address of a subset.**
For $t$ index bits, a subset $A$ of their positions denotes the zero-based integer
$\sum_{i\in A}2^i$. This equivalence with addresses below $2^t$ uses bit zero as the least
significant one and includes the empty address at $t=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320, and §16.8, Exercise 16.8, p. 342.
The exercise asks for an explicit matrix for the recursion. Here rows and columns use
least-significant-bit-first subset addresses, also at depth zero. -/
@[expose] noncomputable def address (t : ℕ) : Finset (Fin t) ≃ Fin (2 ^ t) := by
  let f (A : Finset (Fin t)) : Fin (2 ^ t) := ⟨∑ i ∈ A, 2 ^ i.val, by
    have h := Nat.geomSum_lt (by decide : 2 ≤ 2) (s := A.map Fin.valEmbedding) (n := t) (by
      intro i hi; obtain ⟨a, _, rfl⟩ := mem_map.mp hi; exact a.isLt)
    simpa only [sum_map, Fin.valEmbedding_apply] using h⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).2
  refine ⟨?_, by simp⟩
  intro A B h
  apply Finset.map_injective Fin.valEmbedding
  apply geomSum_injective (by decide : 2 ≤ 2)
  simpa only [sum_map, Fin.valEmbedding_apply] using congrArg Fin.val h

/-- **Numerical value of an address.**
For any subset $A$ of $t$ bit positions, the address sums the ordinary binary place values
$2^i$ of its members.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.8, Exercise 16.8, p. 342. The exercise asks for explicit matrix
coordinates; here the integer address assigned to a subset is the sum of its binary place
values. -/
theorem address_val {t : ℕ} (A : Finset (Fin t)) : (address t A).val = ∑ i ∈ A, 2 ^ i.val := rfl

/-- **Polar matrix in subset coordinates.**
With $t$ binary index positions and entries in $\mathbb F_2$, the coefficient taking input
row $A$ to output column $B$ is one precisely when $B\subseteq A$. The input acts on the left.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320, and §16.8, Exercise 16.8, p. 342.
The book specifies the recursive row action and asks for explicit entries. Here the matrix
entry is the indicator that the column subset is contained in the row subset. -/
@[expose] def subsetMatrix (t : ℕ) : Matrix (Finset (Fin t)) (Finset (Fin t)) (ZMod 2) :=
  fun A B ↦ if B ⊆ A then 1 else 0

/-- **Square of the subset matrix.**
For every $t$, multiplying the binary polar matrix by itself gives the identity. The entry
at $(A,B)$ counts intermediate subsets modulo two. For a strict inclusion their number is a
positive power of two, hence even; the diagonal count is one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.8, Exercise 16.8, p. 342. The exercise asks for self-inversion.
Here the square of the subset matrix is computed over the binary field by counting intermediate
subsets modulo two. -/
theorem subsetMatrix_mul_self (t : ℕ) : subsetMatrix t * subsetMatrix t = 1 := by
  classical
  ext A B
  simp only [Matrix.mul_apply, subsetMatrix, Matrix.one_apply]
  have hprod (C : Finset (Fin t)) :
      (if C ⊆ A then (1 : K) else 0) * (if B ⊆ C then 1 else 0) =
        if C ∈ Icc B A then 1 else 0 := by
    by_cases h : C ⊆ A <;> by_cases j : B ⊆ C <;> simp [h, j, mem_Icc]
  simp_rw [hprod]
  rw [sum_boole]; simp only [filter_mem_eq_inter, univ_inter]
  by_cases h : B ⊆ A
  · rw [card_Icc_finset h, Nat.cast_pow]
    by_cases he : A = B
    · simp [he]
    · have ht := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm he⟩)
      simp [he, show (2 : K) = 0 by decide, show A.card - B.card ≠ 0 by omega]
  · have hBA : ¬B ≤ A := h
    have hne : A ≠ B := fun e ↦ h (e ▸ Subset.rfl)
    simp [Finset.Icc_eq_empty hBA, hne]

/-- **Polar matrix on flat binary words.**
For word length $2^t$, label both matrix axes by the ordinary integers below that length.
Read the set of one-bit positions in each integer using the inverse of `address`; the row and
column ordering is the same.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320, and §16.8, Exercise 16.8, p. 342.
The book defines a row-vector recursion and asks for its matrix. Here both axes are reindexed
by ordinary integers using the same subset address map. -/
noncomputable def polarMatrix (t : ℕ) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2) :=
  (subsetMatrix t).submatrix (address t).symm (address t).symm

/-- **Flat entry formula.**
For subsets $A,B$ of $t$ bit positions, the matrix entry from binary address $A$ to binary
address $B$ tests containment of $B$ in $A$. It does not test the reverse inclusion.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.8, Exercise 16.8, p. 342. The exercise asks for explicit
entries; here the flat matrix at the addresses of A and B tests B⊆A for the input-on-the-left
convention. -/
theorem polarMatrix_entry {t : ℕ} (A B : Finset (Fin t)) :
    polarMatrix t (address t A) (address t B) = if B ⊆ A then 1 else 0 := by
  simp [polarMatrix, subsetMatrix, Matrix.submatrix]

/-- **Entry test using the ordinary binary digits.**
For integers $a,b<2^t$ representing an input row and an output column, the coefficient is one
if each bit set in $b$ is also set at the same position in $a$. No reversal of the $t$ bits is
applied when reading either integer.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.8, Exercise 16.8, p. 342. The exercise asks for an explicit
polar matrix. Here the entry test is expressed using set bits of the two ordinary indices,
without a bit-reversal permutation. -/
theorem polarMatrix_testBit {t : ℕ} (a b : Fin (2 ^ t)) :
    polarMatrix t a b = if ∀ i : Fin t, b.val.testBit i → a.val.testBit i then 1 else 0 := by
  have mem (s : Finset (Fin t)) (i : Fin t) : (address t s).val.testBit i ↔ i ∈ s := by
    have h := toFinset_bitIndices_sum_two_pow (s.map Fin.valEmbedding)
    rw [sum_map] at h
    change (address t s).val.bitIndices.toFinset = s.map Fin.valEmbedding at h
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, h]
    constructor
    · intro hi; obtain ⟨j, hj, he⟩ := mem_map.mp hi
      exact (Fin.ext he : j = i) ▸ hj
    · intro hi; exact mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨A, rfl⟩ := (address t).surjective a
  obtain ⟨B, rfl⟩ := (address t).surjective b
  have hsub : B ⊆ A ↔ ∀ i ∈ B, i ∈ A := ⟨fun h _ hi ↦ h hi, fun h _ hi ↦ h _ hi⟩
  simp only [polarMatrix_entry, mem, hsub]

/-- **Flat polar matrix and its inverse.**
For every length $2^t$ the binary matrix in ordinary index order squares to one and is its
own matrix inverse over $\mathbb F_2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.8, Exercise 16.8, p. 342. The exercise asks to prove the matrix
is self-inverse. Here in flat binary coordinates its square is the identity and hence its
inverse is the matrix itself. -/
theorem polarMatrix_involution (t : ℕ) :
    polarMatrix t * polarMatrix t = 1 ∧ (polarMatrix t)⁻¹ = polarMatrix t := by
  suffices h : polarMatrix t * polarMatrix t = 1 from ⟨h, Matrix.inv_eq_right_inv h⟩
  rw [polarMatrix, Matrix.submatrix_mul_equiv, subsetMatrix_mul_self]
  exact Matrix.submatrix_one_equiv _

/-- **Contiguous half-address equivalence.**
For a depth-$t+1$ word, the selector $b=0$ addresses its first half and $b=1$ its second
half. At within-half address $i<2^t$, the resulting address is $i+b2^t$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320. The source splits the input word
into two halves. Here the address equivalence implements that split by adding b·2^t to a
within-half address. -/
@[expose] abbrev half (t : ℕ) : Fin 2 × Fin (2 ^ t) ≃ Fin (2 ^ (t + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 2 t).symm)

private def extend {t : ℕ} (b : Fin 2) (A : Finset (Fin t)) : Finset (Fin (t + 1)) :=
  if b = 0 then A.map Fin.castSuccEmb else insert (Fin.last t) (A.map Fin.castSuccEmb)

private theorem extend_address {t : ℕ} (b : Fin 2) (A : Finset (Fin t)) :
    address (t + 1) (extend b A) = half t (b, address t A) := by
  apply Fin.ext
  change _ = (address t A).val + 2 ^ t * b.val
  rw [address_val, address_val]
  fin_cases b <;> simp [extend, sum_map, add_comm]

private theorem extend_subset {t : ℕ} (b c : Fin 2) (A B : Finset (Fin t)) :
    extend c B ⊆ extend b A ↔ c ≤ b ∧ B ⊆ A := by
  fin_cases b <;> fin_cases c <;> simp [extend, insert_subset_iff,
    subset_insert_iff_of_notMem, map_subset_map]

/-- **Four blocks at the high-bit split.**
For within-half row $i$ and column $j$, selectors $b,c$ determine the two halves of a matrix
of size $2^{t+1}$. Its upper-right block is zero; each of the other three blocks is the
size-$2^t$ matrix in its original order.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320, and §16.8, Exercise 16.8, p. 342.
The definition gives the recursion and the exercise asks for its matrix. Here the high address
bit yields an upper-right zero block and three copies of the smaller matrix. -/
theorem half_entry (t : ℕ) (b c : Fin 2) (i j : Fin (2 ^ t)) :
    polarMatrix (t + 1) (half t (b, i)) (half t (c, j)) =
      if c ≤ b then polarMatrix t i j else 0 := by
  obtain ⟨A, rfl⟩ := (address t).surjective i
  obtain ⟨B, rfl⟩ := (address t).surjective j
  rw [← extend_address, ← extend_address, polarMatrix_entry, polarMatrix_entry]
  by_cases h : c ≤ b <;> simp [extend_subset, h]

/-- **Recursive polar transform on contiguous halves.**
For a binary word of length $2^t$, stop at length one. Otherwise read $U$ from the lower
addresses and $V$ from the upper addresses. The lower output is the recursive transform of
$U+V$; the upper output uses $V$ alone. Addition is in $\mathbb F_2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320 (the recursion on halves, with
base case at length two). The base case at length one, which returns its input, is in §16.4.2,
Algorithm 16.4.1, p. 321, lines 3–4 (not read; unverified); footnote 7, p. 324, notes that
starting from length one gives the same definition (not read; unverified). -/
@[expose] def transform : (t : ℕ) → (Fin (2 ^ t) → ZMod 2) → Fin (2 ^ t) → ZMod 2
  | 0, z => z
  | t + 1, z => fun j ↦
    let U (i : Fin (2 ^ t)) := z (half t (0, i))
    let V (i : Fin (2 ^ t)) := z (half t (1, i))
    if ((half t).symm j).1 = 0 then transform t (U + V) ((half t).symm j).2
    else transform t V ((half t).symm j).2

/-- **Values in the lower and upper halves.**
For a binary input $z$ with $2^{t+1}$ coordinates, define $U_i=z_i$ and $V_i=z_{2^t+i}$.
The entries at addresses $i$ and $2^t+i$ of the transform are precisely the entries at $i$
of the transforms of $U+V$ and $V$, respectively.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320. -/
theorem transform_halves (t : ℕ) (z : Fin (2 ^ (t + 1)) → ZMod 2) (i : Fin (2 ^ t)) :
    let U (k) := z (half t (0, k))
    let V (k) := z (half t (1, k))
    transform (t + 1) z (half t (0, i)) = transform t (U + V) i ∧
      transform (t + 1) z (half t (1, i)) = transform t V i := by
  simp [transform]

/-- **The entry formula implements the defining recursion.**
For a binary word $z$ of length $2^t$ split into contiguous halves $U,V$, the polar recursion
transforms $U+V$ and $V$ into its two output halves. At length one it fixes its input. This
transform equals row-vector multiplication by the binary matrix having entry one precisely
when all set bits in the column index also occur in the row index, numbering positions from
zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320, and §16.8, Exercise 16.8, p. 342.
The book defines the transform recursively and asks for an explicit matrix description. Here
its ordinary-order subset matrix is proved to act by that recursion, with the length-one base
case of §16.4.2, Algorithm 16.4.1, p. 321 (not read; unverified). -/
theorem transform_eq_vecMul (t : ℕ) (z : Fin (2 ^ t) → ZMod 2) :
    transform t z = z ᵥ* polarMatrix t := by
  induction t with
  | zero =>
    funext j
    have hj : j = 0 := Fin.eq_zero j
    have hA : address 0 ∅ = 0 := Fin.eq_zero _
    change z j = ∑ i : Fin 1, z i * polarMatrix 0 i j
    rw [Fin.sum_univ_one, hj]
    have h := polarMatrix_entry (t := 0) ∅ ∅
    rw [hA] at h; simp [h]
  | succ t ih =>
    funext j
    obtain ⟨⟨b, k⟩, rfl⟩ := (half t).surjective j
    simp only [transform, Equiv.symm_apply_apply]
    change _ = ∑ i, z i * polarMatrix (t + 1) i (half t (b, k))
    rw [← (half t).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [half_entry]
    fin_cases b <;> simp [ih, Matrix.vecMul, dotProduct, add_mul, sum_add_distrib]

/-- **Two-bit action in the Boolean convention.**
At length two, identify false and true with zero and one in the binary field. The row-vector
matrix action then agrees with `InformationTheory.PolarTransform.polarBits` on every input:
the lower output is XOR and the upper output is the retained second bit.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Definition 16.4.1, p. 320. The book gives the two-symbol
binary-field base case. Here the corresponding row-vector action is identified with a Boolean
XOR-and-retain implementation. -/
theorem polarMatrix_pair (u v : Bool) :
    let w := InformationTheory.PolarTransform.polarBits (u, v)
    (![(u.toNat : ZMod 2), (v.toNat : ZMod 2)] : Fin 2 → ZMod 2) ᵥ* polarMatrix 1 =
      ![(w.1.toNat : ZMod 2), (w.2.toNat : ZMod 2)] := by
  dsimp only
  trans transform 1 ![(u.toNat : ZMod 2), (v.toNat : ZMod 2)]
  · exact (transform_eq_vecMul 1 _).symm
  · cases u <;> cases v <;> decide

/-- **The transform undoes itself.**
For every depth $t$ and binary input word $z$ of length $2^t$, two applications of the same
recursive map recover $z$ without reordering its coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.8, Exercise 16.8, p. 342. The exercise asks for self-inversion
of the matrix; here applying the recursive transform twice recovers the flat word at every
depth. -/
theorem transform_twice (t : ℕ) (z : Fin (2 ^ t) → ZMod 2) : transform t (transform t z) = z := by
  rw [transform_eq_vecMul, transform_eq_vecMul, Matrix.vecMul_vecMul, (polarMatrix_involution t).1,
    Matrix.vecMul_one]

end Cslib.CodingTheory.PolarSubset
