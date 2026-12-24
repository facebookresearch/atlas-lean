/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

/-!
# A base-field generator matrix for extension-field concatenation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.2, pp. 195–196; The exercise asks for linearity over the base finite field
and a generator for a linear concatenation over an extension alphabet. Here explicit
basis-coordinate blocks implement the composed encoder; the rank and systematic-position
consequences are proved separately. -/

@[expose] public section

namespace Cslib.CodingTheory.BlockConcatenation

open Module Matrix Finset LinearCode

variable {F E I J T L : Type*} [Field F] [Field E] [Algebra F E] [Fintype T]

/-- **Generator entries for concatenation across a field extension.**
Let $b_t$ be a finite $F$-basis of the extension field $E$. Let $A$ be an outer generator
matrix over $E$ and $G$ an inner generator over $F$ with rows indexed by the basis. The entry
in row $(i,t)$ and column $(j,l)$ is $\sum_u [b_t A_{ij}]_u G_{ul}$, where brackets denote
coordinates in the given basis. In particular $b_t A_{ij}$ is computed in $E$ before taking
coordinates. No independence of the rows of either matrix is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.2, pp. 195–196; The exercise asks for the generator when the outer code is
linear over a finite extension and the inner code over its base. Here entries are built by
multiplying in the extension first, taking basis coordinates, then applying an inner generator,
without requiring independent rows. -/
noncomputable def generator (b : Basis T F E) (A : Matrix I J E) (G : Matrix T L F) :
    Matrix (I × T) (J × L) F := fun p q ↦ ∑ u, b.repr (b p.2 * A p.1 q.1) u * G u q.2

/-- **Apply the inner encoder separately to each extension symbol.**
Given a field extension $E/F$, a finite basis $b$ over $F$, and an $F$-matrix $G$ with one
row per basis vector, replace each entry of a word on an index set $J$ by the $G$-encoding
of its basis coordinates. The output positions are pairs of an index in $J$ and a column of
$G$. This is linear over $F$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.2, pp. 195–196; The exercise concatenates a linear inner code with an
extension-field outer code. Here the coordinate expansion and multiplication by the inner matrix
are defined together as a base-linear map on whole words. -/
noncomputable def innerBlocks (b : Basis T F E) (G : Matrix T L F) (J : Type*) :
    (J → E) →ₗ[F] (J × L → F) :=
  (LinearEquiv.curry F F J L).symm.toLinearMap.comp
    ((G.vecMulLinear.comp b.equivFun.toLinearMap).compLeft J)

/-- **The block matrix realizes the two constituent encodings.**
Let $E/F$ be a field extension with finite basis $b$, let $A$ be an outer generator matrix
with finitely many rows, and let $G$ be an inner generator over $F$ with one row per basis
element. For any base-field message $z_{it}$, assemble the outer symbol in slot $i$ from its
coordinates $z_{it}$. Encoding by the block matrix is exactly encoding those outer symbols by
$A$ and applying the inner encoder to each resulting symbol. Its binary or nonbinary $F$-linear
code is the image of the outer code under this inner stage, after restriction of scalars to $F$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.2, pp. 195–196; The exercise asks for a generator description and base-field
linearity. Here equality of the block-matrix action with outer encoding followed by blockwise
inner encoding identifies its row span with the restricted-scalar image, for any finite
field-extension basis. -/
theorem encode_generator [Fintype I] (b : Basis T F E) (A : Matrix I J E) (G : Matrix T L F) :
    (∀ z : I × T → F, encode (generator b A G) z = innerBlocks b G J
      (encode A (fun i ↦ b.equivFun.symm (fun t ↦ z (i, t))))) ∧
      ofGenerator (generator b A G) =
        ((ofGenerator A).restrictScalars F).map (innerBlocks b G J) := by
  have he (z : I × T → F) : encode (generator b A G) z = innerBlocks b G J
      (encode A (fun i ↦ b.equivFun.symm (fun t ↦ z (i, t)))) := by
    funext ⟨j, l⟩
    let f := (LinearMap.proj (R := F) (φ := fun _ : L ↦ F) l).comp
      (G.vecMulLinear.comp b.equivFun.toLinearMap)
    change (∑ p : I × T, z p * f (b p.2 * A p.1 j)) =
      f (∑ i, b.equivFun.symm (fun t ↦ z (i, t)) * A i j)
    rw [Fintype.sum_prod_type, map_sum]
    apply sum_congr rfl; intro i _
    rw [b.equivFun_symm_apply, sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]
  refine ⟨he, le_antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, encode_mem_ofGenerator A _, (he z).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := mem_ofGenerator.mp (show w ∈ ofGenerator A from hw)
    refine mem_ofGenerator.mpr ⟨fun p ↦ b.equivFun (x p.1) p.2, ?_⟩
    simpa only [LinearEquiv.symm_apply_apply] using he (fun p ↦ b.equivFun (x p.1) p.2)

/-- **Dimension after an injective inner encoding.**
Let $E/F$ have a basis $b$ of size $t$, let $A$ be an outer generator over $E$, and let $G$
be a generator over $F$ with $t$ rows. Assume the matrices have finite index sets and that
multiplication of row vectors by $G$ is injective. Then the base-field rank of the concatenated
generator is $t$ times the extension-field rank of $A$, even if $A$ has redundant rows. If
encoding by $A$ is also injective, the concatenated code has dimension $t$ times the number
of rows of $A$; the block generator has full row rank.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.1, Theorem 10.1.1, p. 189 (not read; unverified), for the dimension $t$ times the number of
rows of $A$ when both encodings are injective, and §10.5, Exercise 10.2, pp. 195–196, for the
generator. The rank formula for an outer generator with dependent rows, and the setting of an
arbitrary field extension with a finite basis, are derived here. -/
theorem rank_generator [Fintype I] [Fintype J] [Fintype L] (b : Basis T F E) (A : Matrix I J E)
    (G : Matrix T L F) (hG : Function.Injective (encode G)) :
    (generator b A G).rank = Fintype.card T * A.rank ∧
      (Function.Injective (encode A) → finrank F (ofGenerator (generator b A G)) =
        Fintype.card I * Fintype.card T) := by
  have : FiniteDimensional F E := b.finiteDimensional_of_finite
  have hin : Function.Injective (innerBlocks b G J) := by
    intro x y hxy
    funext j
    apply b.equivFun.injective
    apply hG
    exact funext fun l ↦ congrFun hxy (j, l)
  let C := ofGenerator A
  have hd : finrank F (C.restrictScalars F) = finrank F E * finrank E C :=
    ((C.restrictScalarsEquiv F E _).restrictScalars F).finrank_eq.trans
      (finrank_mul_finrank F E C).symm
  have hr : (generator b A G).rank = Fintype.card T * A.rank := by
    rw [← finrank_ofGenerator, (encode_generator b A G).2]
    rw [← ((C.restrictScalars F).equivMapOfInjective (innerBlocks b G J) hin).finrank_eq,
      hd, finrank_eq_card_basis b, show finrank E C = _ from finrank_ofGenerator A]
  refine ⟨hr, fun hA ↦ ?_⟩
  rw [finrank_ofGenerator, hr, ← finrank_ofGenerator A, ofGenerator,
    LinearMap.finrank_range_of_inj (f := A.vecMulLinear) hA, finrank_pi, Nat.mul_comm]

/-- **Systematic positions of a concatenation of two systematic generators.**
Let $b$ be any finite basis of $E/F$. Suppose the outer and inner matrices both consist of an
identity block followed by a parity block (over $E$ and $F$, respectively). The row and basis
index sets are finite and have decidable equality. For any base-field input, reading the inner
data coordinates in every outer data block returns the input message, entry by entry.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.2, pp. 195–196; The exercise asks for a concatenated generator over the base
field. Here the identity blocks of two systematic generators identify precisely which nested
data positions reproduce the original base-field coordinates. -/
theorem systematic_positions [Fintype I] [DecidableEq I] [DecidableEq T] (b : Basis T F E)
    (P : Matrix I J E) (Q : Matrix T L F) (z : I × T → F) (i : I) (t : T) :
    encode (generator b ((1 : Matrix I I E).fromCols P) ((1 : Matrix T T F).fromCols Q)) z
      (Sum.inl i, Sum.inl t) = z (i, t) := by
  rw [(encode_generator ..).1 z]
  change encode ((1 : Matrix T T F).fromCols Q) (b.equivFun (encode _ _ (Sum.inl i))) _ = _
  rw [encode_fromCols_one_inl, encode_fromCols_one_inl, LinearEquiv.apply_symm_apply]

end Cslib.CodingTheory.BlockConcatenation
