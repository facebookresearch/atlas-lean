/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination

/-!
# Linear erasure completion by eliminating erased columns

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.16, p. 47 asks for an $O(n^3)$ algorithm for fewer
than $d$ erasures over a finite field. Here correctness of a parity-check elimination solver is
proved, not its running time.
-/

public section

namespace Cslib.CodingTheory.ErasedColumnSolver

open Matrix Finset LinearCode

variable {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}

private abbrev tailCols {k : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) F) := A.submatrix id Fin.succ

-- Clear column zero, including in the pivot row; reuse all row indices in the smaller system.
private def elim (a : Fin m → F) (p : Fin m) (b : Fin m → F) : Fin m → F :=
  fun r ↦ a p * b r - a r * b p

private def reduced {k : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) F) (p : Fin m) :
    Matrix (Fin m) (Fin k) F := fun r j ↦ A p 0 * A r j.succ - A r 0 * A p j.succ

private def candidate : (k : ℕ) → Matrix (Fin m) (Fin k) F → (Fin m → F) → (Fin k → F)
  | 0, _, _ => Fin.elim0
  | k + 1, A, b =>
    match (List.finRange m).find? (fun r ↦ A r 0 ≠ 0) with
    | none => Fin.cons 0 (candidate k (tailCols A) b)
    | some p =>
      let z := candidate k (reduced A p) (elim (A.col 0) p b)
      Fin.cons ((b p - (tailCols A *ᵥ z) p) / A p 0) z

omit [DecidableEq F] in
private lemma eval_split {k : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) F) (x : Fin (k + 1) → F)
    (r : Fin m) : (A *ᵥ x) r = A r 0 * x 0 + (tailCols A *ᵥ (x ∘ Fin.succ)) r :=
  Fin.sum_univ_succ _

omit [DecidableEq F] in
private lemma reduced_eval {k : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) F) (p : Fin m) (z : Fin k → F)
    (r : Fin m) : (reduced A p *ᵥ z) r =
      A p 0 * (tailCols A *ᵥ z) r - A r 0 * (tailCols A *ᵥ z) p := by
  simp [mulVec, dotProduct, reduced, sub_mul, mul_assoc, mul_sum, sum_sub_distrib]

private lemma candidate_ok (k : ℕ) (A : Matrix (Fin m) (Fin k) F) (b : Fin m → F)
    (x : Fin k → F) (hx : A *ᵥ x = b) : A *ᵥ candidate k A b = b := by
  induction k generalizing b with
  | zero => exact (congrArg A.mulVec (Subsingleton.elim _ x)).trans hx
  | succ k ih =>
    let T := tailCols A
    let y := x ∘ Fin.succ
    have hs (r : Fin m) : A r 0 * x 0 + (T *ᵥ y) r = b r := (eval_split A x r).symm.trans
      (congrFun hx r)
    rw [candidate]
    split
    next he =>
      have hz (r : Fin m) : A r 0 = 0 := by
        simpa using List.find?_eq_none.mp he r (List.mem_finRange r)
      have ht : T *ᵥ y = b := funext fun r ↦ by simpa [hz] using hs r
      funext r
      rw [eval_split]; simpa [hz] using congrFun (ih T b y ht) r
    next p he =>
      have hp : A p 0 ≠ 0 := by simpa using List.find?_some he
      let b' := elim (A.col 0) p b
      have ht : reduced A p *ᵥ y = b' := by
        funext r
        rw [reduced_eval]
        change _ = A p 0 * b r - A r 0 * b p
        rw [← hs r, ← hs p]; ring
      let z := candidate k (reduced A p) b'
      have hsol : reduced A p *ᵥ z = b' := ih _ _ y ht
      funext r
      rw [eval_split]
      change A r 0 * ((b p - (T *ᵥ z) p) / A p 0) + (T *ᵥ z) r = b r
      have h := (reduced_eval A p z r).symm.trans (congrFun hsol r)
      change _ = A p 0 * b r - A r 0 * b p at h
      field_simp [hp]
      linear_combination h

private def extendByZero (S : Finset (Fin n)) (z : S → F) : Fin n → F :=
  fun i ↦ if h : i ∈ S then z ⟨i, h⟩ else 0

omit [DecidableEq F] in
private lemma mul_extend (H : Matrix (Fin m) (Fin n) F) (S : Finset (Fin n)) (z : S → F) :
    H *ᵥ extendByZero S z = H.submatrix id Subtype.val *ᵥ z := by
  funext r
  change ∑ i, H r i * (if h : i ∈ S then z ⟨i, h⟩ else 0) = ∑ i : S, H r i * z i
  let f (i : Fin n) := H r i * extendByZero S z i
  change ∑ i, f i = _
  rw [← sum_subset (subset_univ S) (fun i _ hi ↦ show f i = 0 by simp [f, extendByZero, hi])]
  rw [sum_subtype (F := (inferInstance : Fintype S)) S (fun _ ↦ Iff.rfl) f]
  simp [f, extendByZero]

private def correction (H : Matrix (Fin m) (Fin n) F) (S : Finset (Fin n)) (v : Fin n → F) :
    Fin n → F :=
  let e := (S.orderIsoOfFin rfl).toEquiv
  let A := (H.submatrix id (Subtype.val : S → Fin n)).submatrix id e
  extendByZero S (candidate S.card A (-(H *ᵥ v)) ∘ e.symm)

/-- **Parity-check erasure solver with a final syndrome test.**
Let $H$ be an $m$-by-$n$ parity-check matrix over a field with decidable equality. Let $S$ be
the set of erased columns and $v$ the received word, conventionally zero on $S$. In increasing
column order, solve $H_S z=-Hv$ by eliminating one variable at a time with the first nonzero
pivot row. A column with no pivot is assigned zero. Back-substitute, add the correction on
$S$, and check every row of $H$. Return the corrected word only if its syndrome is zero, and
otherwise return `none`. The field need not be finite; the algorithm never enumerates its values.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.16, p. 47 asks for completion or failure below
distance $d$. First-pivot column elimination, assignment of free variables to zero, and the
final syndrome check specify the solver used here over a general field. -/
def decode (H : Matrix (Fin m) (Fin n) F) (S : Finset (Fin n)) (v : Fin n → F) :
    Option (Fin n → F) :=
  let w := v + correction H S v
  if H *ᵥ w = 0 then some w else none

private lemma correction_of_completion (H : Matrix (Fin m) (Fin n) F) (S : Finset (Fin n))
    (v w : Fin n → F) (hw : w ∈ ofParityCheck H) (hv : ∀ i ∉ S, w i = v i) :
    H *ᵥ (v + correction H S v) = 0 := by
  let A := H.submatrix id (Subtype.val : S → Fin n)
  let e := (S.orderIsoOfFin rfl).toEquiv
  let z (i : S) := w i - v i
  have hz : extendByZero S z = w - v := by
    funext i; by_cases h : i ∈ S <;> simp [extendByZero, z, h, hv]
  have hr : A *ᵥ z = -(H *ᵥ v) := by
    rw [← mul_extend, hz, mulVec_sub, show H *ᵥ w = 0 from hw, zero_sub]
  have hh : A.submatrix id e *ᵥ (z ∘ e) = -(H *ᵥ v) := by
    rw [submatrix_mulVec_equiv, show (z ∘ e) ∘ e.symm = z by funext i; simp]
    exact hr
  have hc := candidate_ok _ _ _ _ hh
  rw [submatrix_mulVec_equiv] at hc
  rw [mulVec_add, correction, mul_extend]
  exact add_eq_zero_iff_eq_neg'.mpr hc

private lemma unique_on (H : Matrix (Fin m) (Fin n) F) (S : Finset (Fin n))
    (hs : (S.card : ℕ∞) < (ofParityCheck H).minDist) {a b : Fin n → F}
    (ha : a ∈ ofParityCheck H) (hb : b ∈ ofParityCheck H) (hab : ∀ i ∉ S, a i = b i) : a = b := by
  by_contra h
  have hd := minDist_le ha hb h
  have hc : hammingDist a b ≤ S.card := card_le_card fun i hi ↦ by
    by_contra hn
    exact (mem_filter.mp hi).2 (hab i hn)
  exact (hs.trans_le hd).not_ge (by exact_mod_cast hc)

/-- **Erased columns below the distance are linearly independent.**
For a finite $m$-by-$n$ parity-check matrix $H$ over a field with decidable equality, suppose
the number of erased columns in $S$ is less than the minimum Hamming distance of its kernel
code. Then the columns indexed by $S$ form a linearly independent family. Indeed, a relation
would extend by zero to a codeword supported on the erased coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.16, p. 47 notes uniqueness below the minimum
distance. Here that fact is expressed through independence of the erased columns of the
parity-check matrix. -/
theorem independent_of_short (H : Matrix (Fin m) (Fin n) F) (S : Finset (Fin n))
    (hs : (S.card : ℕ∞) < (ofParityCheck H).minDist) :
    LinearIndependent F (H.submatrix id (Subtype.val : S → Fin n)).col := by
  apply mulVec_injective_iff.mp
  apply (LinearMap.ker_eq_bot (f := (H.submatrix id (Subtype.val : S → Fin n)).mulVecLin)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have he := unique_on H S hs (a := extendByZero S z) (b := 0)
    (mem_ofParityCheck.mpr ((mul_extend H S z).trans hz)) (ofParityCheck H).zero_mem
    (fun i hi ↦ by simp [extendByZero, hi])
  funext i
  simpa [extendByZero] using congrFun he i.val

/-- **Exact completion and failure semantics.**
For a parity-check matrix $H$ over a field with decidable equality, a mask $S$ and a received
word $v$ on its $n$ columns, call a word a completion if it satisfies every row of $H$ and
matches $v$ outside $S$. For any number $m$ of checks, including redundant checks, the solver
returns `none` exactly when no completion exists, and every returned word is a completion.
If $|S|$ is less than the minimum distance of the kernel code, the solver returns any proposed
word exactly when it is a completion. The entries of $v$ on $S$ may be arbitrary placeholders.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.16, p. 47 asks for finite-field decoding with
fewer than $d$ erasures in cubic time. Here the solver detects inconsistency for any mask over
any field with decidable equality; below distance it returns the unique completion. No
operation count is proved.
-/
theorem decode_spec (H : Matrix (Fin m) (Fin n) F) (S : Finset (Fin n)) (v : Fin n → F) :
    let ok (w : Fin n → F) := w ∈ ofParityCheck H ∧ ∀ i ∉ S, w i = v i
    (decode H S v = none ↔ ¬∃ w, ok w) ∧
      (∀ w, decode H S v = some w → ok w) ∧
      ((S.card : ℕ∞) < (ofParityCheck H).minDist → ∀ w, decode H S v = some w ↔ ok w) := by
  intro ok
  let W := v + correction H S v
  have hoff (i : Fin n) (hi : i ∉ S) : W i = v i := by simp [W, correction, extendByZero, hi]
  have h := correction_of_completion H S v
  by_cases hw : H *ᵥ W = 0
  · have he : decode H S v = some W := by
      change (if H *ᵥ W = 0 then some W else none) = some W
      simp [hw]
    have good : ok W := ⟨hw, hoff⟩
    rw [he]
    refine ⟨by simp [show ∃ w, ok w from ⟨W, good⟩], ?_, ?_⟩
    · intro w hw'; cases hw'; exact good
    · intro hs w
      constructor
      · rintro ⟨⟩; exact good
      · intro hg
        exact congrArg some (unique_on H S hs good.1 hg.1
          (fun i hi ↦ (hoff i hi).trans (hg.2 i hi).symm))
  · have he : decode H S v = none := by
      change (if H *ᵥ W = 0 then some W else none) = none
      simp [hw]
    have hno (w) (hg : ok w) : False := hw (h w hg.1 hg.2)
    simp only [he, not_exists, true_iff, reduceCtorEq, false_implies, implies_true, true_and,
      false_iff]
    exact ⟨hno, fun _ ↦ hno⟩

end Cslib.CodingTheory.ErasedColumnSolver
