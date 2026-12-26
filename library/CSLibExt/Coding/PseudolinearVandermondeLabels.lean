/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Short check columns for pseudolinear message labels

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise asks for existence of
a pseudolinear family with O(kL) check rows. Here basis-packed extension-field powers give
explicit short labels and a kernel distance lower bound; the later list-decoding guarantees are
not proved.
-/

public section

namespace Cslib.CodingTheory.PseudolinearVandermonde

open Module Matrix LinearCode Finset

/-- **Scalar rows for packed powers.**
For extension degree $k$ and $t=L-1$ positive powers ($L\ge1$), one row stores a scalar
constant and each positive power gets a block of $k$ rows. Index `none` is the constant row.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise specifies an O(kL)
redundancy target. Here the row layout is one scalar row and k scalar coordinates for each of
L−1 positive powers. -/
abbrev Rows (k t : ℕ) := Option (Fin t × Fin k)

/-- **Nonzero base-field messages.**
With $k$ base symbols in a message, use each nonzero vector as a column position. Omitting
the zero vector here avoids the weight-one kernel word of an all-zero check column.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154 (check positions). -/
abbrev Position (F : Type*) [Zero F] (k : ℕ) := {m : Fin k → F // m ≠ 0}

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}

/-- **Basis-packed Vandermonde vector.**
Given an $F$-basis $b$ indexed by $k$ coordinates of an extension $E$, encode $a\in E$ as
one scalar one followed by the basis coefficients of $a^1,\ldots,a^t$. This raw vector is
defined even at zero; it is not the separately tagged zero-message label.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise asks for short check
columns and points to a BCH construction. Here the particular column uses a leading one
followed by base coordinates of the positive extension-field powers; its raw value at zero is
not the tagged zero column. -/
@[expose] noncomputable def packed (b : Basis (Fin k) F E) (t : ℕ) (a : E) : Rows k t → F
  | none => 1
  | some (j, h) => b.equivFun (a ^ (j.val + 1)) h

private theorem packed_fin {m t : ℕ} (b : Basis (Fin k) F E) (a : Fin m → E)
    (ha : Function.Injective a) (hm : m ≤ t + 1) :
    LinearIndependent F (fun i ↦ packed b t (a i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h0 : ∑ j, g j = 0 := by simpa [packed, sum_apply] using congrFun hg none
  have hpos (s : Fin t) : ∑ j, g j • (a j) ^ (s.val + 1) = 0 := by
    apply b.equivFun.injective
    rw [map_sum, map_zero]; funext z
    simpa [packed, sum_apply] using congrFun hg (some (s, z))
  have hh : (fun j ↦ algebraMap F E (g j)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha
    intro z
    cases hz : z.val with
    | zero => simpa [hz, ← map_sum] using congrArg (algebraMap F E) h0
    | succ l =>
      have hl : l < t := by have := z.isLt; omega
      simpa only [hz, Algebra.smul_def] using hpos ⟨l, hl⟩
  exact (algebraMap F E).injective (by simpa using congrFun hh i)

/-- **Independence of short families of check columns.**
Over any field extension with the indicated finite basis, choose $m\le t+1$ distinct field
labels, indexed by any finite type. Their packed columns are linearly independent over the
base field. This includes the empty family; no relation among powers over the extension is
assumed. The distinguished zero-message rule is handled separately below.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise asks for a
finite-field family with short checks. Here Vandermonde independence is proved for up to t+1
distinct labels over any extension with the supplied finite basis. -/
theorem packed_independent {ι : Type*} [Fintype ι] (b : Basis (Fin k) F E) {t : ℕ}
    (a : ι → E) (ha : Function.Injective a) (hm : Fintype.card ι ≤ t + 1) :
    LinearIndependent F (fun i ↦ packed b t (a i)) := by
  let e := (Fintype.equivFin ι).symm
  apply (linearIndependent_equiv e).mp
  exact packed_fin b (a ∘ e) (ha.comp e.injective) hm

/-- **Parity-check matrix indexed by nonzero messages.**
Using a basis of $E/F$ of size $k$, interpret the nonzero length-$k$ base word at each column
as an element of $E$. The column contains its packed powers through exponent $t$ and one
scalar head. The scalar row count need not equal the rank of the check matrix.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise uses a parity-check
matrix on nonzero message indices. Here its entries come from packed powers of the
corresponding extension elements; the raw row count is only an upper bound on rank. -/
@[expose] noncomputable def check (b : Basis (Fin k) F E) (t : ℕ) :
    Matrix (Rows k t) (Position F k) F :=
  fun h a ↦ packed b t (b.equivFun.symm a.val) h

/-- **Message label with a separate zero column.**
Over $E/F$ with basis $b$ of size $k$, a base word $m$ of length $k$ selects its parity-check
column when nonzero. Send the zero message instead to the all-zero scalar vector, so that it
is not confused with evaluating the raw Vandermonde vector at the field element zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154 (extended column system). -/
@[expose] noncomputable def label (b : Basis (Fin k) F E) (t : ℕ) (m : Fin k → F) : Rows k t → F :=
  open Classical in if h : m = 0 then 0 else (check b t).col ⟨m, h⟩

/-- **Boundary of the extended label map.**
For every basis of a degree-$k$ extension and $L=t+1$, the extra zero-message label is
identically zero, whereas the scalar head of every ordinary column is one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The book appends a zero column to
its checks. Here the extra label is shown to be zero whereas ordinary columns have a nonzero
scalar head by the particular packing construction. -/
theorem label_boundary (b : Basis (Fin k) F E) (t : ℕ) :
    label b t 0 = 0 ∧ ∀ m : Position F k, label b t m.val none = 1 :=
  ⟨by simp [label], fun m ↦ by simp [label, m.property, check, col, packed]⟩

/-- **Independence for distinct nonzero messages.**
Fix a degree-$k$ extension basis and $L=t+1$. For any finite index type of size at most
$L$, an injective selection of nonzero base words gives base-linearly independent labels.
The appended zero word cannot be included in a linearly independent collection.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. Part (2) asks for the short family.
Here up to L distinct nonzero inputs have independent extended labels by the packed-powers
construction; the appended zero label is excluded from that assertion. -/
theorem labels_independent {ι : Type*} [Fintype ι] (b : Basis (Fin k) F E) {t : ℕ}
    (m : ι → Position F k) (hm : Function.Injective m) (hc : Fintype.card ι ≤ t + 1) :
    LinearIndependent F (fun i ↦ label b t (m i).val) := by
  have he (i) : label b t (m i).val = packed b t (b.equivFun.symm (m i).val) := by
    rw [label, dite_eq_right (m i).property]; rfl
  simp only [he]
  exact packed_independent b (fun i ↦ b.equivFun.symm (m i).val)
      (b.equivFun.symm.injective.comp (Subtype.val_injective.comp hm)) hc

/-- **Kernel code of the nonzero columns.**
With finite $F$ and a degree-$k$ basis of $E/F$, take the base-field linear code of words
whose syndrome under the packed check matrix is zero. Its positions are nonzero base words,
not the full message index type of the pseudolinear encoder.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154 (linear code). -/
@[expose] noncomputable def code [Fintype F] [DecidableEq F] (b : Basis (Fin k) F E) (t : ℕ) :
    LinearCode F (Position F k) := ofParityCheck (check b t)

/-- **Distance certificate for the check kernel.**
For finite $F$, a fixed basis of $E/F$ of size $k$ and $L=t+1$, every nonzero word in the
packed check kernel has Hamming weight at least $L+1$. Minimum distance is in the extended
naturals, so this bound remains true for a zero kernel and even for $L$ above the length.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise describes a
distance-L+1 check-code parameter. Here the kernel is proved to have minimum distance at least
L+1, including infinite distance when it is zero; exact attainment is not claimed. -/
theorem minDist_code [Fintype F] [DecidableEq F] (b : Basis (Fin k) F E) (t : ℕ) :
    (t + 2 : ℕ) ≤ (code b t).minDist := by
  classical
  rw [minDist_eq_minWeight, le_minWeight_iff]; intro w hw hn
  suffices t + 2 ≤ hammingNorm w by exact_mod_cast this
  by_contra! h
  let S := univ.filter (fun j ↦ w j ≠ 0)
  have hcard : Fintype.card S ≤ t + 1 := by rw [Fintype.card_coe]; change hammingNorm w ≤ _; omega
  have li := packed_independent b (fun j : S ↦ b.equivFun.symm j.val.val)
    (b.equivFun.symm.injective.comp (Subtype.val_injective.comp Subtype.val_injective)) hcard
  have hz : ∑ j : S, w j.val • packed b t (b.equivFun.symm j.val.val) = 0 := by
    rw [sum_coe_sort S (fun j ↦ w j • packed b t (b.equivFun.symm j.val)),
      sum_subset (subset_univ S) (fun j _ hn ↦ by
      have he : w j = 0 := by simpa [S] using hn
      rw [he, zero_smul])]
    funext r
    simpa [syndrome, mulVec, dotProduct, check, sum_apply, mul_comm] using
      congrFun (mem_ofParityCheck.mp hw) r
  apply hn; funext j
  by_contra hne
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _, hne⟩
  exact hne ((Fintype.linearIndependent_iff.mp li _ hz) ⟨j, hj⟩)

/-- **Length, scalar row count and kernel codimension.**
For finite $F$ of size $q$, degree $k\ge1$ and $L=t+1$, the check has $q^k-1$ columns and
$1+kt\le kL$ rows. The kernel's codimension is no larger than the row count; equality is
not required. Natural subtraction in the length and codimension clips at zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise asks for redundancy
O(kL). Here q^k−1 nonzero positions and 1+k(L−1)≤kL scalar rows are counted explicitly;
codimension is bounded by, not identified with, that raw row count. -/
theorem parameters [Fintype F] [DecidableEq F] (b : Basis (Fin k) F E) (t : ℕ) (hk : 0 < k) :
    Fintype.card (Position F k) = (Fintype.card F) ^ k - 1 ∧ Fintype.card (Rows k t) = 1 + k * t ∧
      Fintype.card (Position F k) - finrank F (code b t) ≤ 1 + k * t ∧ 1 + k * t ≤ k * (t + 1) := by
  have hl := Fintype.card_subtype_compl (fun x : Fin k → F ↦ x = 0)
  simp only [Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin] at hl
  have hr : Fintype.card (Rows k t) = 1 + k * t := by simp [Rows, Nat.mul_comm, Nat.add_comm]
  refine ⟨hl, hr, ?_, by rw [Nat.mul_add]; omega⟩
  have h := (check b t).rank_le_card_height
  rw [hr] at h
  rw [code, finrank_ofParityCheck]; omega

/-- **Removing redundant scalar checks.**
For a finite base field and degree-$k$ extension basis, the same kernel has a check matrix
with $r$ rows of rank exactly $r$, where $r\le1+kt$. Coordinates are taken in a basis of
the attained syndrome space. Thus $r$ can denote the actual codimension, even if the raw
packed matrix has redundant checks.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The book asks for a short
parity-check presentation. Here coordinates on the actual syndrome image give a full-row-rank
matrix with the same kernel and no more than the original number of rows. -/
theorem full_rank_check [Fintype F] [DecidableEq F] (b : Basis (Fin k) F E) (t : ℕ) :
    ∃ r ≤ 1 + k * t, ∃ H : Matrix (Fin r) (Position F k) F,
      H.rank = r ∧ ofParityCheck H = code b t := by
  classical
  let M := check b t
  let f := M.mulVecLin
  let e := (finBasis F (LinearMap.range f)).equivFun
  let g := e.toLinearMap.comp f.rangeRestrict
  let H := LinearMap.toMatrix' g
  have hg : H.mulVecLin = g := LinearMap.ext (fun x ↦ LinearMap.toMatrix'_mulVec g x)
  have hk : ofParityCheck H = code b t := by
    change H.mulVecLin.ker = f.ker
    rw [hg, show g.ker = f.rangeRestrict.ker from e.ker_comp _, LinearMap.ker_rangeRestrict]
  have hs : Function.Surjective g := e.surjective.comp f.surjective_rangeRestrict
  refine ⟨finrank F (LinearMap.range f), ?_, H, ?_, hk⟩
  · rw [show finrank F (LinearMap.range f) = M.rank from
      Matrix.finrank_range_mulVecLin M]
    simpa [Rows, Nat.add_comm, Nat.mul_comm] using M.rank_le_card_height
  · rw [← Matrix.finrank_range_mulVecLin, hg, LinearMap.range_eq_top.mpr hs,
      finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- **Matrix-indexed pseudolinear encoder.**
Given a degree-$k$ extension basis, $t+1$ as list parameter, and any matrix $A$ with $n$ rows
and $1+kt$ columns, map a length-$k$ base-field message to the product of $A$ and its label.
The zero message always has output zero; injectivity for arbitrary $A$ is not asserted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise defines a pseudolinear
encoder by multiplying the extended check label by A. Here that definition is instantiated with
packed labels and 1+k(L−1) raw columns of A; not every choice gives an injection. -/
@[expose] noncomputable def familyMap (b : Basis (Fin k) F E) {t n : ℕ}
    (A : Matrix (Fin n) (Rows k t) F) (m : Fin k → F) := A *ᵥ label b t m

/-- **Simultaneous prescribed outputs at nonzero messages.**
For a fixed basis of a degree-$k$ extension, prescribe $n$-symbol outputs at any injectively
indexed collection of at most $t+1$ nonzero messages. Some matrix realizes all the outputs,
and sends the zero message to zero. This deterministic interpolation statement does not
specify a probability measure or a list-decoding guarantee.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise asks for existence of
a short family. Here arbitrary outputs at at most L distinct nonzero inputs can be prescribed
simultaneously by a matrix; this interpolation statement does not establish the random or
list-decoding conclusions. -/
theorem interpolate {ι : Type*} [Fintype ι] (b : Basis (Fin k) F E) {t n : ℕ}
    (m : ι → Position F k) (hm : Function.Injective m) (hc : Fintype.card ι ≤ t + 1)
    (y : ι → Fin n → F) : ∃ A : Matrix (Fin n) (Rows k t) F,
      familyMap b A 0 = 0 ∧ ∀ i, familyMap b A (m i).val = y i := by
  classical
  let v i := label b t (m i).val
  have hv : LinearIndependent F v := labels_independent b m hm hc
  let G := (Finsupp.linearCombination F y).comp hv.repr
  obtain ⟨f, hf⟩ := G.exists_extend
  refine ⟨LinearMap.toMatrix' f, by simp [familyMap, label], fun i ↦ ?_⟩
  let x : Submodule.span F (Set.range v) := ⟨v i, Submodule.subset_span ⟨_, rfl⟩⟩
  have he := LinearMap.congr_fun hf x
  rw [familyMap, LinearMap.toMatrix'_mulVec]
  change f x.val = y i
  rw [show f x.val = G x from he]
  change (Finsupp.linearCombination F y) (hv.repr x) = y i
  rw [hv.repr_eq_single i x rfl, Finsupp.linearCombination_single, one_smul]

/-- **Existence of the short check over every finite base field.**
For a finite field $F$ with $q$ elements and positive integers $k,L$, there is an actual
matrix on all $q^k-1$ nonzero messages. Its $1+k(L-1)$ scalar rows are at most $kL$, and its
kernel has minimum distance at least $L+1$ and codimension at most the row count. Subtraction
in these natural-number sizes clips at zero. No extension field need be supplied by the user.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(2), p. 154. The exercise asks for a family with
O(kL) redundancy over a finite field. Here for every finite base field the constructed check
uses 1+k(L−1) rows, bounds the actual codimension above and the kernel distance below by L+1,
without requiring an extension as additional input. -/
theorem exists_check (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k L : ℕ}
    (hk : 0 < k) (hL : 0 < L) : ∃ H : Matrix (Rows k (L - 1)) (Position F k) F,
      Fintype.card (Position F k) = (Fintype.card F) ^ k - 1 ∧
      Fintype.card (Rows k (L - 1)) = 1 + k * (L - 1) ∧ 1 + k * (L - 1) ≤ k * L ∧
      (L + 1 : ℕ) ≤ (ofParityCheck H).minDist ∧
      Fintype.card (Position F k) - finrank F (ofParityCheck H) ≤ 1 + k * (L - 1) := by
  let p := ringChar F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : NeZero k := ⟨hk.ne'⟩
  let K := FiniteField.Extension F p k
  let b := finBasisOfFinrankEq F K (FiniteField.finrank_extension F p k)
  obtain ⟨hl, hr, hc, hk'⟩ := parameters b (L - 1) hk
  have he : L - 1 + 1 = L := by omega
  have he' : L - 1 + 2 = L + 1 := by omega
  refine ⟨check b (L - 1), hl, hr, he ▸ hk', ?_, hc⟩
  simpa only [he', code] using minDist_code b (L - 1)

end Cslib.CodingTheory.PseudolinearVandermonde
