/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Multiset.Sort
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# PBW coordinates indexed by finite exponent functions

Let `I` be a linearly ordered alphabet. A weakly increasing finite word is determined by its
multiset of letters, equivalently by the finitely supported exponent function `e : I →₀ ℕ`.
Its total exponent degree is the word length.

For an ordered `R`-basis `b` of an `R`-Lie algebra over a commutative ring, reindexing the
ordered-word PBW basis gives a basis of `U_R(L)` indexed by exponent functions. Its
coefficient coordinates give an `R`-linear equivalence to `MvPolynomial I R`. Ordered basis
words map to their monomials; arbitrary words map to the finite sum of monomials specified by
their bracket normalization.
-/

@[expose] public section

noncomputable section

universe u v w

namespace UniversalEnvelopingAlgebra.PBW

variable {I : Type w} [LinearOrder I]

/-- The equivalence of ordered words and finite multisets.

A weakly increasing word maps to its multiset of letters; the inverse sorts a multiset in the
given linear order. -/
def orderedWordMultisetEquiv : OrderedWord I ≃ Multiset I where
  toFun xs := (xs.val : Multiset I)
  invFun s := ⟨s.sort (· ≤ ·), Multiset.pairwise_sort s (· ≤ ·)⟩
  left_inv xs := by
    apply Subtype.ext
    change (xs.val : Multiset I).sort (· ≤ ·) = xs.val
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) xs.property
  right_inv s := Multiset.sort_eq s (· ≤ ·)

/-- The multiplicity function of a finite word.

Let $I$ be a linearly ordered alphabet and let $w$ be a finite word in $I$.
Define $m_w:I\to\mathbb N$ by letting $m_w(i)$ count the occurrences of the letter $i$ in $w$.
This function has finite support and is the exponent function assigned to $w$. -/
def wordExponent (xs : List I) : I →₀ ℕ := Multiset.toFinsupp (xs : Multiset I)

/-- Ordered words are equivalent to finite exponent functions.

Let $I$ be a linearly ordered alphabet. Taking letter multiplicities identifies the set of
weakly increasing finite words in $I$ with the functions $e:I\to\mathbb N$ of finite support.
The inverse repeats each letter $i$ exactly $e(i)$ times and orders the resulting word. -/
def orderedWordExponentEquiv : OrderedWord I ≃ (I →₀ ℕ) :=
  orderedWordMultisetEquiv.trans Multiset.toFinsupp.toEquiv

/-- The ordered-word equivalence records the original letter multiplicities.

Let $I$ be a linearly ordered alphabet and let $w$ be a weakly increasing finite word in $I$.
Write $m_w(i)$ for the number of occurrences of $i$ in $w$. The ordered-word exponent
equivalence sends $w$ to the finite-support function $m_w:I\to\mathbb N$. -/
@[simp]
theorem orderedWordExponentEquiv_apply (xs : OrderedWord I) :
    orderedWordExponentEquiv xs = wordExponent xs.val := rfl

/-- The exponent function of the empty word.

The empty word has the zero multiplicity function. -/
@[simp]
theorem wordExponent_nil : wordExponent ([] : List I) = 0 := by
  simp only [wordExponent, Multiset.coe_nil, map_zero]

/-- Concatenation adds exponent functions.

Let $I$ be a linearly ordered alphabet and let $u,v$ be finite words in $I$. Write $uv$ for
concatenation and $m_w(i)$ for the multiplicity of $i$ in a word $w$. Then
$m_{uv}=m_u+m_v$, with the sum taken pointwise as finite-support functions on $I$. -/
theorem wordExponent_append (xs ys : List I) :
    wordExponent (xs ++ ys) = wordExponent xs + wordExponent ys := by
  change Multiset.toFinsupp ((xs : Multiset I) + (ys : Multiset I)) = _
  exact map_add Multiset.toFinsupp _ _

/-- A one-letter word has the corresponding unit exponent.

Let $I$ be a linearly ordered alphabet, let $i\in I$, and let $\delta_i:I\to\mathbb N$ be one
at $i$ and zero elsewhere. The exponent function of the one-letter word $(i)$ is
$m_{(i)}=\delta_i$, where $m_w$ denotes the letter-multiplicity function of $w$. -/
@[simp]
theorem wordExponent_singleton (i : I) : wordExponent [i] = Finsupp.single i 1 := by
  simpa only [wordExponent, Multiset.coe_singleton] using Multiset.toFinsupp_singleton i

/-- Adjoining a first letter adds its unit exponent.

Let $I$ be a linearly ordered alphabet, let $i\in I$, and let $w$ be a finite word. Write $iw$
for the word with first letter $i$ followed by $w$, and let $\delta_i$ be one at $i$ and zero
elsewhere. For the multiplicity functions $m_w$ one has $m_{iw}=\delta_i+m_w$. -/
theorem wordExponent_cons (i : I) (xs : List I) :
    wordExponent (i :: xs) = Finsupp.single i 1 + wordExponent xs := by
  change wordExponent ([i] ++ xs) = _
  rw [wordExponent_append, wordExponent_singleton]

/-- Invariance of word exponents under an adjacent exchange.

Exchanging two adjacent letters within fixed prefix and suffix words retains the multiplicity
function. -/
theorem wordExponent_adjacent_swap (p s : List I) (i j : I) :
    wordExponent (p ++ i :: j :: s) = wordExponent (p ++ j :: i :: s) := by
  simp only [wordExponent_append, wordExponent_cons]
  abel

/-- The total exponent degree of a word.

The sum of the multiplicities in a word exponent function equals the word length. -/
theorem wordExponent_degree (xs : List I) : (wordExponent xs).degree = xs.length := by
  induction xs with
  | nil => simp only [wordExponent_nil, map_zero, List.length_nil]
  | cons i xs ih =>
      rw [wordExponent_cons, map_add, Finsupp.degree_single, ih, List.length_cons]
      omega

/-- The ordered word with prescribed word multiplicities.

Sort the letters of a word through the ordered-word exponent equivalence, retaining their
multiplicities. -/
def canonicalOrderedWord (xs : List I) : OrderedWord I :=
  orderedWordExponentEquiv.symm (wordExponent xs)

/-- The canonical ordering of an already ordered word.

A weakly increasing word is fixed by the canonical ordered-word map. -/
@[simp]
theorem canonicalOrderedWord_ordered (xs : OrderedWord I) :
    canonicalOrderedWord xs.val = xs :=
  orderedWordExponentEquiv.symm_apply_apply xs

/-- The exponent function of the canonical ordered word.

Canonical ordering retains the multiplicity of every letter. -/
theorem canonicalOrderedWord_exponent (xs : List I) :
    wordExponent (canonicalOrderedWord xs).val = wordExponent xs :=
  orderedWordExponentEquiv.apply_symm_apply (wordExponent xs)

/-- The length of the canonical ordered word.

Canonical ordering retains the finite word length. -/
theorem canonicalOrderedWord_length (xs : List I) :
    (canonicalOrderedWord xs).val.length = xs.length := by
  have h := wordExponent_degree (canonicalOrderedWord xs).val
  rw [canonicalOrderedWord_exponent, wordExponent_degree] at h
  exact h.symm

/-- The word corresponding to an exponent function has its total exponent degree as length.

Let $I$ be a linearly ordered alphabet and let $e:I\to\mathbb N$ have finite support. The
weakly increasing word which repeats $i$ exactly $e(i)$ times has length
$|e|=\sum_{i\in I}e(i)$, where the sum is finite because $e$ has finite support. -/
theorem orderedWordExponentEquiv_symm_length (e : I →₀ ℕ) :
    (orderedWordExponentEquiv.symm e).val.length = e.degree := by
  have h := wordExponent_degree (orderedWordExponentEquiv.symm e).val
  change (orderedWordExponentEquiv (orderedWordExponentEquiv.symm e)).degree = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Invariance of canonical ordering under an adjacent exchange.

Two words differing by an adjacent exchange within the same prefix and suffix have the same
canonical ordered word. -/
theorem canonicalOrderedWord_adjacent_swap (p s : List I) (i j : I) :
    canonicalOrderedWord (p ++ i :: j :: s) = canonicalOrderedWord (p ++ j :: i :: s) := by
  rw [canonicalOrderedWord, canonicalOrderedWord, wordExponent_adjacent_swap]

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]

local notation "U" => UniversalEnvelopingAlgebra R L
local notation "P" => MvPolynomial I R

/-- The PBW basis is indexed by finite exponent functions.

Let $R$ be a commutative ring, let $L$ be an $R$-Lie algebra, and let $(b_i)_{i\in I}$ be an
$R$-basis indexed by a linearly ordered alphabet $I$. Write $U_R(L)$ for the universal
enveloping algebra and $\iota:L\to U_R(L)$ for its canonical Lie map. For each finite-support
$e:I\to\mathbb N$, take the ordered product containing $e(i)$ copies of $\iota(b_i)$ for each
$i$. Reindexing the ordered-word PBW basis by these exponents gives an $R$-basis of $U_R(L)$. -/
def exponentBasis (b : Module.Basis I R L) : Module.Basis (I →₀ ℕ) R U :=
  (orderedBasis b).reindex orderedWordExponentEquiv

/-- A PBW exponent-basis element is the product of its canonical ordered word.

Let $R$ be a commutative ring, let $L$ be an $R$-Lie algebra with ordered basis
$(b_i)_{i\in I}$, and let $\iota:L\to U_R(L)$ be the canonical enveloping map. For a
finite-support function $e:I\to\mathbb N$, let $w_e$ be the weakly increasing word in which
$i$ occurs $e(i)$ times. The PBW basis element indexed by $e$ is the product
$\prod_{i\text{ in }w_e}\iota(b_i)$ in the order specified by $w_e$. -/
theorem exponentBasis_apply (b : Module.Basis I R L) (e : I →₀ ℕ) :
    exponentBasis b e = basisWord b (orderedWordExponentEquiv.symm e).val := by
  rw [exponentBasis, Module.Basis.reindex_apply, orderedBasis_apply]
  rfl

/-- PBW exponents give polynomial module coordinates.

Let $R$ be a commutative ring, let $L$ be an $R$-Lie algebra with ordered basis
$(b_i)_{i\in I}$, and write $U_R(L)$ for its universal enveloping algebra. For each
finite-support $e:I\to\mathbb N$, let $u_e$ be the corresponding ordered PBW product and
$X^e=\prod_iX_i^{e(i)}$ the monomial in $R[X_i\mid i\in I]$. Identifying these two bases gives
an $R$-linear equivalence $c:U_R(L)\xrightarrow{\sim}R[X_i\mid i\in I]$ with $c(u_e)=X^e$. -/
def polynomialCoordinates (b : Module.Basis I R L) : U ≃ₗ[R] P :=
  (exponentBasis b).repr.trans (MvPolynomial.basisMonomials I R).repr.symm

/-- A PBW exponent-basis element has its unit monomial as coordinate.

Let $R$ be a commutative ring, let $L$ be an $R$-Lie algebra with ordered basis
$(b_i)_{i\in I}$, and let $c:U_R(L)\to R[X_i\mid i\in I]$ be the PBW module-coordinate
equivalence. For a finite-support exponent function $e:I\to\mathbb N$, write $u_e$ for its
PBW basis product and $X^e=\prod_iX_i^{e(i)}$. Then $c(u_e)=X^e$, with coefficient one. -/
@[simp]
theorem polynomialCoordinates_exponentBasis (b : Module.Basis I R L) (e : I →₀ ℕ) :
    polynomialCoordinates b (exponentBasis b e) = MvPolynomial.monomial e 1 := by
  change (MvPolynomial.basisMonomials I R).repr.symm
    ((exponentBasis b).repr (exponentBasis b e)) = _
  rw [Module.Basis.repr_self]
  change (MvPolynomial.basisMonomials I R : (I →₀ ℕ) → P) e = _
  rw [MvPolynomial.coe_basisMonomials]

/-- The polynomial coordinate of an ordered PBW word.

An ordered word maps to the monomial whose exponent function records its letter
multiplicities. -/
theorem polynomialCoordinates_orderedWord (b : Module.Basis I R L) (xs : OrderedWord I) :
    polynomialCoordinates b (orderedWordValue b xs) =
      MvPolynomial.monomial (wordExponent xs.val) 1 := by
  have h : exponentBasis b (orderedWordExponentEquiv xs) = orderedWordValue b xs := by
    rw [exponentBasis_apply, Equiv.symm_apply_apply]
    rfl
  rw [← h, polynomialCoordinates_exponentBasis, orderedWordExponentEquiv_apply]

/-- The polynomial coordinates of a bracket-normalized basis word.

For an arbitrary basis word, its polynomial coordinate is the finite sum of monomials indexed
by its ordered normal-form words, with their normalization coefficients. -/
theorem polynomialCoordinates_basisWord (b : Module.Basis I R L) (xs : List I) :
    polynomialCoordinates b (basisWord b xs) =
      (normalize b xs).sum (fun ys r =>
        r • MvPolynomial.monomial (wordExponent ys.val) 1) := by
  rw [← orderedWordLinear_normalize b xs, orderedWordLinear,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul, polynomialCoordinates_orderedWord]

end UniversalEnvelopingAlgebra.PBW
