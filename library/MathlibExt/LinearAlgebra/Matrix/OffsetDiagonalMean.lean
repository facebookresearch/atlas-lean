/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.Toeplitz
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Offset-diagonal means, class block means and sign-phased vectors

For a real matrix `A` indexed by `Fin n` and a set `V` of admissible indices, the mean of `A`
along its `s`-th offset diagonal over `V` is the mean of `A i j` over the pairs `i, j ∈ V` with
`j = i + s`. Dividing each entry `A i j` by the mean at offset `|i - j|` removes every trend that
depends only on the offset: a matrix whose entries are a function `t` of `|j - i|` becomes `1` at
admissible indices where `t` is nonzero, and the normalized matrix has mean `1` along every
offset diagonal whose mean was nonzero. The normalization does not change when `A` is multiplied
by a nonzero constant and keeps symmetric matrices symmetric.

For a class map `c : ι → κ`, the class block mean of `A` at classes `p, q` is the mean of `A i j`
over admissible `i` in class `p` and `j` in class `q`. A vector `v` is phased by a reference
vector `g` by replacing it with `-v` when the centered inner product of `v` and `g` over `V` is
negative; the phased vector has nonnegative sample correlation with `g`, does not depend on the
sign of `v` when that inner product is nonzero, and is an eigenvector whenever `v` is.

## Conventions

* Offsets and separations are natural numbers; `|i - j|` is `((j : ℤ) - i).natAbs`.
* Every mean is a sum divided by a count, and is `0` when there is nothing to average.
* Means over a finite set of a vector use Mathlib's `Finset.expect`.

## Main definitions

* `MetaMathlibExt.offsetPairs V s`, `MetaMathlibExt.offsetMean A V s`: the admissible pairs at
  offset `s` and the mean of `A` over them.
* `MetaMathlibExt.divOffsetMean A V`: the matrix `A i j / offsetMean A V |i - j|`.
* `MetaMathlibExt.classBlockPairs V c p q`, `MetaMathlibExt.classBlockMean A V c p q`: the
  admissible pairs in classes `p, q` and the mean of `A` over them.
* `MetaMathlibExt.centeredInner V v g`, `MetaMathlibExt.setCorrelation V v g`: the centered inner
  product and the sample correlation of two vectors over `V`.
* `MetaMathlibExt.phaseBy V g v`: `v` or `-v`, oriented by its centered inner product with `g`.

## Main results

* `MetaMathlibExt.offsetMean_eq_of_upper`: if `A i j = t (j - i)` whenever `i ≤ j`, the offset
  mean at every offset `s` with an admissible pair is `t s`.
* `MetaMathlibExt.offsetMean_of_isToeplitzMatrix`: a Toeplitz matrix `A i j = c (i - j)` has
  offset mean `c (-s)` at every offset `s` with an admissible pair.
* `MetaMathlibExt.divOffsetMean_eq_one_of_distance`: if `A i j = t |j - i|` for all indices, the
  normalized matrix is `1` at admissible indices `i, j` with `t |j - i| ≠ 0`.
* `MetaMathlibExt.offsetMean_divOffsetMean`: the normalized matrix has offset mean `1` wherever
  the offset mean of `A` is nonzero.
* `MetaMathlibExt.divOffsetMean_smul`, `MetaMathlibExt.divOffsetMean_isSymm`: for `c ≠ 0` the
  matrices `c • A` and `A` have the same normalization, and a symmetric `A` has a symmetric one.
* `MetaMathlibExt.classBlockMean_transpose`, `MetaMathlibExt.classBlockMean_comm_of_isSymm`: the
  transpose swaps the two classes, and a symmetric matrix has symmetric class block means.
* `MetaMathlibExt.classBlockMean_eq_of_eq`: if `A i j = M (c i) (c j)` on admissible indices and
  some admissible pair lies in classes `p, q`, the class block mean there is `M p q`.
* `MetaMathlibExt.classBlockMean_smul`: class block means scale linearly.
* `MetaMathlibExt.setCorrelation_phaseBy_nonneg`, `MetaMathlibExt.abs_setCorrelation_phaseBy`: a
  phased vector has nonnegative sample correlation with the reference, of unchanged size.
* `MetaMathlibExt.phaseBy_neg`: if `centeredInner V v g ≠ 0`, then `v` and `-v` phase to the same
  vector.
* `MetaMathlibExt.mulVec_phaseBy`: if `M *ᵥ v = μ • v`, then
  `M *ᵥ phaseBy V g v = μ • phaseBy V g v`.

## References

* Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna,
  A. Goloborodko, M. Imakaev, B. A. Oksuz, S. V. Venev and Y. Xiao, "Cooltools: enabling
  high-resolution Hi-C analysis in Python", PLoS Computational Biology 20 (2024) e1012067,
  Results, "Contacts-vs-distance & expected", "Compartmentalization" and "Pairwise
  class-averaging & saddles", <https://doi.org/10.1371/journal.pcbi.1012067>.
* `MetaMathlibExt.IsToeplitzMatrix` (`MathlibExt/LinearAlgebra/Matrix/Toeplitz`).
-/

@[expose] public section

namespace MetaMathlibExt

open Matrix

section Offset

variable {n : ℕ}

/-- **Admissible pairs at an offset.** For a set `V` of indices in `Fin n` and an offset
`s : ℕ`, `offsetPairs V s` is the finite set of pairs `(i, j)` with `i ∈ V`, `j ∈ V` and
`j = i + s` as natural numbers.

Source: Open2C (N. Abdennur et al.), "Cooltools: enabling high-resolution Hi-C analysis in
Python", PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected",
paragraph 2 (filtered-out bins and the valid bin pairs at each distance). -/
def offsetPairs (V : Finset (Fin n)) (s : ℕ) : Finset (Fin n × Fin n) :=
  (V ×ˢ V).filter fun p => (p.2 : ℕ) = p.1 + s

/-- **Mean along an offset diagonal over admissible indices.** For a real matrix `A` indexed by
`Fin n`, a set `V` of indices and an offset `s : ℕ`,
`offsetMean A V s = S / N`, where `S = ∑ (i, j) ∈ offsetPairs V s, A i j` and
`N = #(offsetPairs V s)`: the mean of
`A i j` over `i, j ∈ V` with `j = i + s`. Lean convention: it is `0` when no such pair exists.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraphs 1–2 (contact frequency averaged at each genomic
separation over valid bin pairs). -/
noncomputable def offsetMean (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (s : ℕ) : ℝ :=
  (∑ p ∈ offsetPairs V s, A p.1 p.2) / (offsetPairs V s).card

/-- **Division by offset-diagonal means.** For a real matrix `A` indexed by `Fin n` and a set `V`
of indices, `divOffsetMean A V i j = A i j / offsetMean A V |i - j|`, where `|i - j|` is
`((j : ℤ) - i).natAbs`. Lean convention: an entry is `0` when its offset mean is `0`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3a (observed maps divided by expected). -/
noncomputable def divOffsetMean (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => A i j / offsetMean A V ((j : ℤ) - i).natAbs

/-- **Membership in the admissible pairs at an offset.** `p ∈ offsetPairs V s` if and only if
`p.1 ∈ V`, `p.2 ∈ V` and `p.2 = p.1 + s` as natural numbers.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (valid bin pairs at each distance). -/
theorem mem_offsetPairs {V : Finset (Fin n)} {s : ℕ} {p : Fin n × Fin n} :
    p ∈ offsetPairs V s ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ (p.2 : ℕ) = p.1 + s := by
  simp [offsetPairs, and_assoc]

private theorem natAbs_sub_eq {i j : Fin n} {s : ℕ} (h : (j : ℕ) = i + s) :
    ((j : ℤ) - i).natAbs = s := by
  have : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = (s : ℤ) := by omega
  rw [show ((j : ℤ) - i) = (s : ℤ) from this]
  simp

private theorem natAbs_sub_comm' (i j : Fin n) : ((i : ℤ) - j).natAbs = ((j : ℤ) - i).natAbs := by
  rw [← Int.natAbs_neg, neg_sub]

/-- **Offset means of a matrix constant along its upper offset diagonals.** Let
`t : ℕ → ℝ` satisfy `A i j = t (j - i)` whenever `i ≤ j`. If some pair `i, j ∈ V` has
`j = i + s`, then `offsetMean A V s = t s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the distance-dependent trend of contact
frequency). -/
theorem offsetMean_eq_of_upper {A : Matrix (Fin n) (Fin n) ℝ} {V : Finset (Fin n)} {s : ℕ}
    (t : ℕ → ℝ) (hA : ∀ i j : Fin n, (i : ℕ) ≤ j → A i j = t (j - i))
    (hs : (offsetPairs V s).Nonempty) : offsetMean A V s = t s := by
  unfold offsetMean
  have hterm : ∀ p ∈ offsetPairs V s, A p.1 p.2 = t s := by
    intro p hp
    rw [mem_offsetPairs] at hp
    rw [hA _ _ (by omega)]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hc : ((offsetPairs V s).card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  exact mul_div_cancel_left₀ _ hc

/-- **Offset means of a Toeplitz matrix.** If `IsToeplitzMatrix A`, then there is `c : ℤ → ℝ`
with `offsetMean A V s = c (-s)` for every set `V` and every offset `s` at which some pair
`i, j ∈ V` has `j = i + s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the distance-dependent trend of contact
frequency). -/
theorem offsetMean_of_isToeplitzMatrix {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsToeplitzMatrix A) :
    ∃ c : ℤ → ℝ, ∀ (V : Finset (Fin (n + 1))) (s : ℕ), (offsetPairs V s).Nonempty →
      offsetMean A V s = c (-(s : ℤ)) := by
  obtain ⟨c, hc⟩ := hA
  refine ⟨c, fun V s hs => offsetMean_eq_of_upper (fun k => c (-(k : ℤ))) (fun i j hij => ?_) hs⟩
  rw [hc]
  congr 1
  omega

/-- **Offset means scale linearly.** `offsetMean (c • A) V s = c * offsetMean A V s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` on raw or balanced data). -/
theorem offsetMean_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (s : ℕ) :
    offsetMean (c • A) V s = c * offsetMean A V s := by
  simp only [offsetMean, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- **Division by offset means ignores nonzero scaling.** If `c ≠ 0`, then
`divOffsetMean (c • A) V = divOffsetMean A V`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` on raw or balanced data, and
observed-over-expected maps). -/
theorem divOffsetMean_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Finset (Fin n)) : divOffsetMean (c • A) V = divOffsetMean A V := by
  ext i j
  simp only [divOffsetMean, Matrix.of_apply, offsetMean_smul, Matrix.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hc

/-- **Division by offset means keeps a symmetric matrix symmetric.** If `A` is symmetric, so is
`divOffsetMean A V`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3 (observed-over-expected maps decomposed into
eigenvectors). -/
theorem divOffsetMean_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (V : Finset (Fin n)) : (divOffsetMean A V).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [divOffsetMean, Matrix.of_apply, hA.apply i j, natAbs_sub_comm' i j]

/-- **The normalized matrix has offset mean one.** If `offsetMean A V s ≠ 0`, then
`offsetMean (divOffsetMean A V) V s = 1`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (locus-specific features relative to the
expected trend). -/
theorem offsetMean_divOffsetMean {A : Matrix (Fin n) (Fin n) ℝ} {V : Finset (Fin n)} {s : ℕ}
    (h : offsetMean A V s ≠ 0) : offsetMean (divOffsetMean A V) V s = 1 := by
  have hterm : ∀ p ∈ offsetPairs V s,
      divOffsetMean A V p.1 p.2 = A p.1 p.2 / offsetMean A V s := by
    intro p hp
    rw [mem_offsetPairs] at hp
    simp only [divOffsetMean, Matrix.of_apply, natAbs_sub_eq hp.2.2]
  unfold offsetMean at h ⊢
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_div, mul_comm, ← div_div]
  exact div_self h

/-- **A matrix that depends only on the offset normalizes to one.** Let
`A i j = t |j - i|` for all `i, j`, with `|j - i| = ((j : ℤ) - i).natAbs`. If `i ∈ V`, `j ∈ V`
and `t |j - i| ≠ 0`, then `divOffsetMean A V i j = 1`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (dividing out the distance-dependent trend). -/
theorem divOffsetMean_eq_one_of_distance {A : Matrix (Fin n) (Fin n) ℝ} {V : Finset (Fin n)}
    (t : ℕ → ℝ) (hA : ∀ i j, A i j = t ((j : ℤ) - i).natAbs) {i j : Fin n} (hi : i ∈ V)
    (hj : j ∈ V) (ht : t ((j : ℤ) - i).natAbs ≠ 0) : divOffsetMean A V i j = 1 := by
  have hupper : ∀ a b : Fin n, (a : ℕ) ≤ b → A a b = t (b - a) := fun a b hab => by
    rw [hA, natAbs_sub_eq (s := (b : ℕ) - a) (by omega)]
  have hne : (offsetPairs V ((j : ℤ) - i).natAbs).Nonempty := by
    rcases le_total (i : ℕ) j with h | h
    · refine ⟨(i, j), mem_offsetPairs.2 ⟨hi, hj, ?_⟩⟩
      dsimp only
      rw [natAbs_sub_eq (s := (j : ℕ) - i) (by omega)]
      omega
    · refine ⟨(j, i), mem_offsetPairs.2 ⟨hj, hi, ?_⟩⟩
      dsimp only
      rw [← natAbs_sub_comm' i j, natAbs_sub_eq (s := (i : ℕ) - j) (by omega)]
      omega
  simp only [divOffsetMean, Matrix.of_apply]
  rw [offsetMean_eq_of_upper t hupper hne, hA]
  exact div_self ht

end Offset

section ClassBlock

variable {ι κ : Type*} [DecidableEq κ]

/-- **Admissible pairs in a pair of classes.** For a finite set `V` of indices, a class map
`c : ι → κ` and classes `p, q`, `classBlockPairs V c p q` is the finite set of pairs `(i, j)`
with `i ∈ V`, `j ∈ V`, `c i = p` and `c j = q`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 (the pixels specified by the bins in each pair
of classes). -/
def classBlockPairs (V : Finset ι) (c : ι → κ) (p q : κ) : Finset (ι × ι) :=
  (V ×ˢ V).filter fun x => c x.1 = p ∧ c x.2 = q

/-- **Class block mean.** For a real matrix `A` indexed by `ι`, a finite set `V` of indices, a
class map `c : ι → κ` and classes `p, q`, `classBlockMean A V c p q = S / N`, where
`S = ∑ (i, j) ∈ classBlockPairs V c p q, A i j` and `N = #(classBlockPairs V c p q)`:
the mean of `A i j` over `i, j ∈ V` with `c i = p` and `c j = q`. Lean convention: it is `0`
when no such pair exists.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 (averaging `{A_ij | i in p, j in q}`). -/
noncomputable def classBlockMean (A : Matrix ι ι ℝ) (V : Finset ι) (c : ι → κ) (p q : κ) : ℝ :=
  (∑ x ∈ classBlockPairs V c p q, A x.1 x.2) / (classBlockPairs V c p q).card

private theorem classBlockPairs_map_swap (V : Finset ι) (c : ι → κ) (p q : κ) :
    (classBlockPairs V c p q).map (Equiv.prodComm ι ι).toEmbedding = classBlockPairs V c q p := by
  ext x
  simp only [Finset.mem_map_equiv, classBlockPairs, Finset.mem_filter, Finset.mem_product,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  tauto

/-- **Class block means of the transpose.** `classBlockMean Aᵀ V c p q = classBlockMean A V c q p`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 (pairwise class averages). -/
theorem classBlockMean_transpose (A : Matrix ι ι ℝ) (V : Finset ι) (c : ι → κ) (p q : κ) :
    classBlockMean Aᵀ V c p q = classBlockMean A V c q p := by
  unfold classBlockMean
  rw [← classBlockPairs_map_swap V c p q, Finset.sum_map, Finset.card_map]
  rfl

/-- **Class block means of a symmetric matrix are symmetric.** If `A` is symmetric, then
`classBlockMean A V c p q = classBlockMean A V c q p`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 and Fig 4 (saddle plots). -/
theorem classBlockMean_comm_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (V : Finset ι)
    (c : ι → κ) (p q : κ) : classBlockMean A V c p q = classBlockMean A V c q p := by
  rw [← classBlockMean_transpose, hA.eq]

/-- **Class block means of a class-constant matrix.** Let `M : κ → κ → ℝ` satisfy
`A i j = M (c i) (c j)` for all `i, j ∈ V`. If some pair `i, j ∈ V` has `c i = p` and
`c j = q`, then `classBlockMean A V c p q = M p q`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 1 (contact preferences between classes). -/
theorem classBlockMean_eq_of_eq {A : Matrix ι ι ℝ} {V : Finset ι} {c : ι → κ} {p q : κ}
    (M : κ → κ → ℝ) (hA : ∀ i ∈ V, ∀ j ∈ V, A i j = M (c i) (c j))
    (hne : (classBlockPairs V c p q).Nonempty) : classBlockMean A V c p q = M p q := by
  unfold classBlockMean
  have hterm : ∀ x ∈ classBlockPairs V c p q, A x.1 x.2 = M p q := by
    intro x hx
    simp only [classBlockPairs, Finset.mem_filter, Finset.mem_product] at hx
    rw [hA _ hx.1.1 _ hx.1.2, hx.2.1, hx.2.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hc : ((classBlockPairs V c p q).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  exact mul_div_cancel_left₀ _ hc

/-- **Class block means scale linearly.**
`classBlockMean (a • A) V c p q = a * classBlockMean A V c p q`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 (pairwise class averages). -/
theorem classBlockMean_smul (a : ℝ) (A : Matrix ι ι ℝ) (V : Finset ι) (c : ι → κ) (p q : κ) :
    classBlockMean (a • A) V c p q = a * classBlockMean A V c p q := by
  simp only [classBlockMean, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

end ClassBlock

section Phase

variable {ι : Type*}

/-- **Centered inner product over a finite set.** For a finite set `V` of indices and vectors
`v g : ι → ℝ`, `centeredInner V v g = ∑ i ∈ V, (v i - 𝔼 V v) * (g i - 𝔼 V g)`, where `𝔼 V v`
is the mean `Finset.expect V v` of `v` over `V`. Lean convention: the mean over an empty set is
`0`, and then so is the sum.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3c (correlation of eigenvectors with a phasing
track). -/
noncomputable def centeredInner (V : Finset ι) (v g : ι → ℝ) : ℝ :=
  ∑ i ∈ V, (v i - V.expect v) * (g i - V.expect g)

/-- **Sample correlation over a finite set.** For a finite set `V` of indices and vectors
`v g : ι → ℝ`,
`setCorrelation V v g = centeredInner V v g / (√(centeredInner V v v) * √(centeredInner V g g))`,
the Pearson correlation of the values of `v` and `g` on `V`. Lean convention: the quotient is
`0` when its denominator is `0`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3c (correlation of eigenvectors with a phasing
track). -/
noncomputable def setCorrelation (V : Finset ι) (v g : ι → ℝ) : ℝ :=
  centeredInner V v g / (√(centeredInner V v v) * √(centeredInner V g g))

/-- **Sign phasing by a reference vector.** For a finite set `V` of indices, a reference vector
`g : ι → ℝ` and a vector `v : ι → ℝ`, `phaseBy V g v = v` if `0 ≤ centeredInner V v g`, and
`phaseBy V g v = -v` otherwise.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3c (eigenvectors oriented to have a positive
correlation with a phasing track). -/
noncomputable def phaseBy (V : Finset ι) (g v : ι → ℝ) : ι → ℝ :=
  if 0 ≤ centeredInner V v g then v else -v

variable (V : Finset ι) (v g : ι → ℝ)

/-- **The centered inner product is symmetric.** `centeredInner V v g = centeredInner V g v`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", Fig 3c (correlation with a phasing track). -/
theorem centeredInner_comm : centeredInner V v g = centeredInner V g v := by
  unfold centeredInner
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Negating a vector negates its centered inner products.**
`centeredInner V (-v) g = -centeredInner V v g`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (eigenvectors are determined up to a sign). -/
theorem centeredInner_neg_left : centeredInner V (-v) g = -centeredInner V v g := by
  have he : V.expect (-v) = -V.expect v := Finset.expect_neg_distrib V v
  unfold centeredInner
  rw [he, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

/-- **Negating a vector flips its sample correlation.**
`setCorrelation V (-v) g = -setCorrelation V v g`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", Fig 3c (eigenvector orientations are random). -/
theorem setCorrelation_neg_left : setCorrelation V (-v) g = -setCorrelation V v g := by
  have hvv : centeredInner V (-v) (-v) = centeredInner V v v := by
    rw [centeredInner_neg_left, centeredInner_comm, centeredInner_neg_left, neg_neg]
  rw [setCorrelation, setCorrelation, centeredInner_neg_left, hvv, neg_div]

/-- **A phased vector is the vector or its negative.** `phaseBy V g v = v ∨ phaseBy V g v = -v`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (orienting eigenvectors). -/
theorem phaseBy_eq_or_eq_neg : phaseBy V g v = v ∨ phaseBy V g v = -v := by
  unfold phaseBy
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **A phased vector has nonnegative centered inner product with the reference.**
`0 ≤ centeredInner V (phaseBy V g v) g`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", Fig 3c (oriented to have a positive correlation). -/
theorem centeredInner_phaseBy_nonneg : 0 ≤ centeredInner V (phaseBy V g v) g := by
  unfold phaseBy
  split_ifs with h
  · exact h
  · rw [centeredInner_neg_left]
    linarith [not_le.mp h]

/-- **A phased vector has nonnegative sample correlation with the reference.**
`0 ≤ setCorrelation V (phaseBy V g v) g`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", Fig 3c (oriented to have a positive correlation). -/
theorem setCorrelation_phaseBy_nonneg : 0 ≤ setCorrelation V (phaseBy V g v) g :=
  div_nonneg (centeredInner_phaseBy_nonneg V v g)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Phasing keeps the size of the correlation.**
`|setCorrelation V (phaseBy V g v) g| = |setCorrelation V v g|`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (sorting and orienting eigenvectors by their correlation). -/
theorem abs_setCorrelation_phaseBy :
    |setCorrelation V (phaseBy V g v) g| = |setCorrelation V v g| := by
  rcases phaseBy_eq_or_eq_neg V v g with h | h
  · rw [h]
  · rw [h, setCorrelation_neg_left, abs_neg]

/-- **Phasing removes the sign of a vector.** If `centeredInner V v g ≠ 0`, then
`phaseBy V g (-v) = phaseBy V g v`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3c (eigenvectors are determined only up to a sign,
and phasing gives consistent results). -/
theorem phaseBy_neg (h : centeredInner V v g ≠ 0) : phaseBy V g (-v) = phaseBy V g v := by
  unfold phaseBy
  rw [centeredInner_neg_left]
  by_cases hv : 0 ≤ centeredInner V v g
  · have hlt : ¬ 0 ≤ -centeredInner V v g := by
      intro h'
      exact h (le_antisymm (by linarith) hv)
    rw [ite_eq_right hlt, ite_eq_left hv, neg_neg]
  · have hle : 0 ≤ -centeredInner V v g := by linarith [not_le.mp hv]
    rw [ite_eq_left hle, ite_eq_right hv]

/-- **Phasing preserves eigenvectors.** If `M *ᵥ v = μ • v`, then
`M *ᵥ phaseBy V g v = μ • phaseBy V g v`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (orienting calculated eigenvectors). -/
theorem mulVec_phaseBy [Fintype ι] {M : Matrix ι ι ℝ} {μ : ℝ} (h : M *ᵥ v = μ • v) :
    M *ᵥ phaseBy V g v = μ • phaseBy V g v := by
  rcases phaseBy_eq_or_eq_neg V v g with hp | hp
  · rw [hp, h]
  · rw [hp, Matrix.mulVec_neg, h, smul_neg]

/-- **Phasing keeps nonzero vectors nonzero.** If `v ≠ 0`, then `phaseBy V g v ≠ 0`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (orienting calculated eigenvectors). -/
theorem phaseBy_ne_zero (hv : v ≠ 0) : phaseBy V g v ≠ 0 := by
  rcases phaseBy_eq_or_eq_neg V v g with hp | hp
  · rw [hp]; exact hv
  · rw [hp]; exact neg_ne_zero.mpr hv

end Phase

end MetaMathlibExt
