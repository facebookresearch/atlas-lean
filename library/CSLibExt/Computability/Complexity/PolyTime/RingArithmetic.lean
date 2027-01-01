/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Dot products and determinants over a ring with polynomial-time arithmetic
-/
module

public import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.List
import CSLibExt.Computability.Complexity.PolyTimeKit.List

/-!
# Dot products and determinants over a ring with polynomial-time arithmetic

A `RingCode` gives codes for elements of a commutative ring together with polynomial-time sums,
products and negatives of codes. Vectors and matrices are given by the lists of the codes of their
entries. When the codes form a polynomial-time decodable type, the dot product (`RingCode.dot`), the
determinant (`RingCode.det`) and every entry of the adjugate (`RingCode.adj`) are polynomial-time in
every fixed dimension.
-/

@[expose] public section

namespace MetaMathlibExt.ComplexityTheory

open MetaMathlibExt.ComplexityTheory.PolyTime
open Cslib.Complexity.PolyTimeKit (Decodable polyListGetD)

/-- **Polynomial-time ring arithmetic on codes.** Codes, of a type `R` with a canonical bitstring
encoding, for elements of a commutative ring `K`: the element `val a` of a code `a`, a code of $0$
and one of $1$, and polynomial-time maps computing codes of sums, products and negatives. An element
may have several codes, and not every element needs one. -/
structure RingCode (R : Type) [BitstringEncoding R] (K : Type) [CommRing K] where
  /-- The element of a code. -/
  val : R → K
  /-- A code of $0$. -/
  zero : R
  /-- A code of $1$. -/
  one : R
  /-- A code of a sum. -/
  add : R × R → R
  /-- A code of a product. -/
  mul : R × R → R
  /-- A code of a negative. -/
  neg : R → R
  /-- The code `zero` is a code of $0$. -/
  val_zero : val zero = 0
  /-- The code `one` is a code of $1$. -/
  val_one : val one = 1
  /-- The code `add (a, b)` is a code of the sum of the elements of `a` and `b`. -/
  val_add : ∀ p, val (add p) = val p.1 + val p.2
  /-- The code `mul (a, b)` is a code of the product of the elements of `a` and `b`. -/
  val_mul : ∀ p, val (mul p) = val p.1 * val p.2
  /-- The code `neg a` is a code of the negative of the element of `a`. -/
  val_neg : ∀ a, val (neg a) = -val a
  /-- Addition of codes is polynomial-time computable. -/
  isPolyTime_add : IsPolyTime add
  /-- Multiplication of codes is polynomial-time computable. -/
  isPolyTime_mul : IsPolyTime mul
  /-- Negation of codes is polynomial-time computable. -/
  isPolyTime_neg : IsPolyTime neg

namespace RingCode

variable {R K : Type} [BitstringEncoding R] [CommRing K] (S : RingCode R K) {n : ℕ}

/-- **Entry of a coded vector.** The element of the $i$-th code of a list of codes, and $0$ when the
list has at most $i$ entries. -/
def entry (v : List R) (i : ℕ) : K := S.val (v.getD i S.zero)

/-- **Matrix of coded rows.** For a natural number $n$ and a list $M$ of lists of codes, the
$n \times n$ matrix whose entry $(i, j)$ is the element of the $j$-th code of the $i$-th list of
$M$, and $0$ where there is no such code. -/
def mat (n : ℕ) (M : List (List R)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => S.entry (M.getD i []) j

-- Reading the entry at a fixed position is polynomial-time.
private theorem isPolyTime_getD {β : Type} [BitstringEncoding β] [Decodable β] (i : ℕ) (d : β) :
    IsPolyTime fun l : List β => l.getD i d :=
  polyListGetD polyId (const i) (const d)

/-! ### Dot products -/

/-- **Dot product of coded vectors.** For a natural number $m$ and two lists $v, w$ of codes, a code
of $\sum_{i < m} v_i w_i$, where missing entries count as $0$. -/
def dot : ℕ → List R × List R → R
  | 0, _ => S.zero
  | m + 1, p => S.add (dot m p, S.mul (p.1.getD m S.zero, p.2.getD m S.zero))

/-- **Value of the coded dot product.** For every natural number $m$ and all lists $v, w$ of codes,
`dot m (v, w)` is a code of $\sum_{i < m} v_i w_i$, where $v_i$ and $w_i$ are the elements of the
$i$-th codes, and $0$ past the end of a list. -/
theorem val_dot (m : ℕ) (p : List R × List R) :
    S.val (S.dot m p) = ∑ i ∈ Finset.range m, S.entry p.1 i * S.entry p.2 i := by
  induction m with
  | zero => simp [dot, S.val_zero]
  | succ m ih => rw [dot, S.val_add, S.val_mul, ih, Finset.sum_range_succ]; rfl

/-- **Dot products of fixed length are polynomial-time.** Let the codes form a polynomial-time
decodable type. For a fixed natural number $m$, the map `dot m` is polynomial-time computable. It
sends two lists of codes to a code of the dot product of their first $m$ entries, where missing
entries count as $0$. -/
theorem isPolyTime_dot [Decodable R] (m : ℕ) : IsPolyTime (S.dot m) := by
  induction m with
  | zero => exact const _
  | succ m ih =>
    exact comp2 ih (comp2 (fst.comp (isPolyTime_getD m _)) (snd.comp (isPolyTime_getD m _))
      S.isPolyTime_mul) S.isPolyTime_add

/-! ### Determinants -/

-- The product of the entries `(σ i, i)` over a list of indices `i`.
private def prodPerm (σ : Equiv.Perm (Fin n)) : List (Fin n) → List (List R) → R
  | [], _ => S.one
  | i :: is, M => S.mul ((M.getD (σ i) []).getD i S.zero, prodPerm σ is M)

private theorem val_prodPerm (σ : Equiv.Perm (Fin n)) (is : List (Fin n)) (M : List (List R)) :
    S.val (S.prodPerm σ is M) = (is.map fun i => S.mat n M (σ i) i).prod := by
  induction is with
  | nil => simp [prodPerm, S.val_one]
  | cons i is ih => rw [prodPerm, S.val_mul, ih, List.map_cons, List.prod_cons]; rfl

private theorem isPolyTime_prodPerm [Decodable R] (σ : Equiv.Perm (Fin n)) (is : List (Fin n)) :
    IsPolyTime (S.prodPerm σ is) := by
  induction is with
  | nil => exact const _
  | cons i is ih =>
    exact comp2 ((isPolyTime_getD (σ i) []).comp (isPolyTime_getD i _)) ih S.isPolyTime_mul

-- The signed product of the entries `(σ i, i)`.
private def termPerm (σ : Equiv.Perm (Fin n)) (M : List (List R)) : R :=
  if Equiv.Perm.sign σ = 1 then S.prodPerm σ (List.finRange n) M
  else S.neg (S.prodPerm σ (List.finRange n) M)

private theorem val_termPerm (σ : Equiv.Perm (Fin n)) (M : List (List R)) :
    S.val (S.termPerm σ M) = Equiv.Perm.sign σ • ∏ i, S.mat n M (σ i) i := by
  have hprod : S.val (S.prodPerm σ (List.finRange n) M) = ∏ i, S.mat n M (σ i) i := by
    rw [val_prodPerm, ← List.ofFn_eq_map, List.prod_ofFn]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [termPerm, h, hprod]
  · have h' : Equiv.Perm.sign σ ≠ 1 := by rw [h]; decide
    simp [termPerm, h, S.val_neg, hprod, Units.smul_def]

private theorem isPolyTime_termPerm [Decodable R] (σ : Equiv.Perm (Fin n)) :
    IsPolyTime (S.termPerm σ) := by
  by_cases h : Equiv.Perm.sign σ = 1
  · exact of_eq (S.isPolyTime_prodPerm σ (List.finRange n)) fun M => by simp [termPerm, h]
  · exact of_eq ((S.isPolyTime_prodPerm σ (List.finRange n)).comp S.isPolyTime_neg) fun M => by
      simp [termPerm, h]

-- The sum of the signed products over a list of permutations.
private def detSum : List (Equiv.Perm (Fin n)) → List (List R) → R
  | [], _ => S.zero
  | σ :: L, M => S.add (detSum L M, S.termPerm σ M)

private theorem val_detSum (L : List (Equiv.Perm (Fin n))) (M : List (List R)) :
    S.val (S.detSum L M) = (L.map fun σ => Equiv.Perm.sign σ • ∏ i, S.mat n M (σ i) i).sum := by
  induction L with
  | nil => simp [detSum, S.val_zero]
  | cons σ L ih =>
    rw [detSum, S.val_add, ih, val_termPerm, List.map_cons, List.sum_cons, add_comm]

private theorem isPolyTime_detSum [Decodable R] (L : List (Equiv.Perm (Fin n))) :
    IsPolyTime (S.detSum L) := by
  induction L with
  | nil => exact const _
  | cons σ L ih => exact comp2 ih (S.isPolyTime_termPerm σ) S.isPolyTime_add

/-- **Determinant of a coded matrix.** For a natural number $n$ and a list $M$ of lists of codes, a
code of the determinant of the $n \times n$ matrix `mat n M` with these rows. -/
@[no_expose] noncomputable def det (n : ℕ) (M : List (List R)) : R :=
  S.detSum (Finset.univ : Finset (Equiv.Perm (Fin n))).toList M

/-- **Value of the coded determinant.** For every natural number $n$ and every list $M$ of lists of
codes, `det n M` is a code of the determinant of the $n \times n$ matrix `mat n M`. -/
theorem val_det (M : List (List R)) : S.val (S.det n M) = (S.mat n M).det := by
  rw [det, val_detSum, Matrix.det_apply]
  exact Finset.sum_map_toList _ _

/-- **Determinants of fixed size are polynomial-time.** For a commutative ring with polynomial-time
arithmetic on codes that form a polynomial-time decodable type, and a fixed natural number $n$, the
map sending the lists of the codes of the rows of an $n \times n$ matrix to a code of its
determinant is polynomial-time computable. -/
theorem isPolyTime_det [Decodable R] (n : ℕ) : IsPolyTime (S.det n) := S.isPolyTime_detSum _

/-! ### Adjugates -/

-- Codes of the vector of length `n` whose entry `k` is `1` if `k = i` and `0` otherwise.
private def unitRow (n i : ℕ) : List R :=
  (List.range n).map fun k => if k = i then S.one else S.zero

private theorem mat_set_unitRow {M : List (List R)} (hM : M.length = n) (i j : Fin n) :
    S.mat n (M.set j (S.unitRow n i)) = (S.mat n M).updateRow j (Pi.single i 1) := by
  ext r c
  have hr : (r : ℕ) < M.length := by omega
  have hset : (M.set j (S.unitRow n i)).getD r [] =
      if (j : ℕ) = r then S.unitRow n i else M.getD r [] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_set,
      List.getD_eq_getElem _ _ hr]
  simp only [mat, Matrix.of_apply, Matrix.updateRow_apply]
  rw [hset]
  by_cases hrj : r = j
  · subst hrj
    simp only [↓reduceIte, entry, unitRow]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    by_cases hci : c = i
    · simp [hci, S.val_one]
    · have : (c : ℕ) ≠ i := fun h => hci (Fin.ext h)
      simp [hci, this, S.val_zero]
  · have : (j : ℕ) ≠ r := fun h => hrj (Fin.ext h.symm)
    simp [this, hrj]

/-- **Entry of the adjugate of a coded matrix.** For natural numbers $n, i, j$ and a list $M$ of
lists of codes, a code of the determinant of the $n \times n$ matrix `mat n M'`, where $M'$ is $M$
with its $j$-th list, counted from $0$, replaced by codes of the vector whose entry $k < n$ is $1$
if $k = i$ and $0$ otherwise, and $M' = M$ when $M$ has at most $j$ lists. For $i, j < n$ and $M$
with exactly $n$ lists this is a code of entry $(i, j)$ of the adjugate of `mat n M` (`val_adj`). -/
@[no_expose] noncomputable def adj (n i j : ℕ) (M : List (List R)) : R :=
  S.det n (M.set j (S.unitRow n i))

/-- **Value of the coded adjugate entry.** Let $M$ be a list of exactly $n$ lists of codes and
$i, j < n$. Then `adj n i j M` is a code of entry $(i, j)$ of the adjugate of the $n \times n$
matrix `mat n M`. -/
theorem val_adj {M : List (List R)} (hM : M.length = n) (i j : Fin n) :
    S.val (S.adj n i j M) = (S.mat n M).adjugate i j := by
  rw [adj, val_det, mat_set_unitRow S hM, Matrix.adjugate_apply]

/-- **Adjugate entries of fixed size are polynomial-time.** Let the codes form a polynomial-time
decodable type. For fixed natural numbers $n, i, j$, the map `adj n i j` is polynomial-time
computable. For $i, j < n$ this map sends the lists of the codes of the rows of an $n \times n$
matrix to a code of entry $(i, j)$ of its adjugate. -/
theorem isPolyTime_adj [Decodable R] (n i j : ℕ) : IsPolyTime (S.adj n i j) :=
  (listSet polyId (const j) (const (S.unitRow n i))).comp (S.isPolyTime_det n)

end RingCode

end MetaMathlibExt.ComplexityTheory
