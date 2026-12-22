/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# A streaming membership test for full-length Reed–Solomon codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.24(2), p. 112, asks for a streaming detector for
full-length Reed–Solomon codes, in contrast to the parity-check operation bound of §2.3,
Proposition 2.3.5, p. 38. The geometric checksum and its one-sided error guarantee are derived
here; the exercise’s bit-space and per-symbol time bounds are not asserted here.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace Cslib.CodingTheory.ReedSolomon.StreamCheck

open Finset Polynomial Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] {n k : ℕ}

private def moment (a y : Fin n → F) (j : ℕ) := ∑ i, y i * a i ^ j

private lemma moment_eval [Fintype F] (a : Fin n ≃ F) (p : F[X]) (j : ℕ) :
    moment a (encode a p) j =
      ∑ l ∈ range (p.natDegree + 1), p.coeff l * ∑ x : F, x ^ (l + j) := by
  classical
  unfold moment
  simp only [encode, eval_eq_sum_range, sum_mul, mul_assoc, ← pow_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← mul_sum, a.sum_comp (fun x : F ↦ x ^ (l + j))]

private lemma checks_iff (a : Fin n ≃ F) (hk : k ≤ n) (y : Fin n → F) :
    (∀ j : Fin (n - k), moment a y j = 0) ↔ y ∈ code a k := by
  classical
  let : Fintype F := Fintype.ofEquiv (Fin n) a
  have hn : Fintype.card F = n := (Fintype.card_congr a.symm).trans (Fintype.card_fin n)
  have small (l : ℕ) (hl : l < n - 1) : ∑ x : F, x ^ l = 0 :=
    FiniteField.sum_pow_lt_card_sub_one F l (hn ▸ hl)
  constructor
  · intro h
    -- Interpolate without a degree restriction other than < n.
    have htop : code a n = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_code a.injective le_rfl, finrank_fintype_fun_eq_card, Fintype.card_fin])
    obtain ⟨p, hp, rfl⟩ := mem_code.mp (show y ∈ code a n by rw [htop]; trivial)
    apply encode_mem_code
    by_cases hz : p = 0
    · simp [hz]
    have hd := (natDegree_lt_iff_degree_lt hz).mpr hp
    apply (natDegree_lt_iff_degree_lt hz).mp
    by_contra! hlarge
    -- The first potentially nonzero high-degree moment detects the leading coefficient.
    let j : Fin (n - k) := ⟨n - 1 - p.natDegree, by omega⟩
    have hj : p.natDegree + j.val = n - 1 := by dsimp [j]; omega
    have he := h j
    rw [moment_eval, sum_range_succ] at he
    have hl : (∑ l ∈ range p.natDegree, p.coeff l * ∑ x : F, x ^ (l + j.val)) = 0 := by
      apply sum_eq_zero
      intro l hl
      rw [small _ (by have := mem_range.mp hl; omega), mul_zero]
    have hn₁ : 1 < n := hn ▸ Fintype.one_lt_card
    have hlast : (∑ x : F, x ^ (n - 1)) = -1 := by
      have hunit (x : F) (hx : x ∈ univ.erase (0 : F)) : x ^ (n - 1) = 1 := by
        rw [← hn]; exact FiniteField.pow_card_sub_one_eq_one _ (mem_erase.mp hx).1
      rw [← sum_erase_add univ _ (mem_univ (0 : F)), sum_congr rfl hunit,
        zero_pow (by omega : n - 1 ≠ 0), add_zero, sum_const, card_erase_of_mem (mem_univ _),
        card_univ, nsmul_one, Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero]
      simp
    rw [hl, zero_add, hj, hlast, mul_neg_one, neg_eq_zero, coeff_natDegree] at he
    exact (leadingCoeff_ne_zero.mpr hz) he
  · rintro hy j
    obtain ⟨p, hp, rfl⟩ := mem_code.mp hy
    by_cases hz : p = 0
    · simp [moment, hz, encode]
    have hd := (natDegree_lt_iff_degree_lt hz).mpr hp
    rw [moment_eval]
    apply sum_eq_zero
    intro l hl
    rw [small _ (by have := j.isLt; have := mem_range.mp hl; omega), mul_zero]

/-- **Geometric weight in a field.** For an element $z$ of a field with decidable equality and
a natural exponent $m$, compute $1+z+\cdots+z^{m-1}$, taking the empty sum at $m=0$. At $z=1$
use $m$ as a field element; otherwise compute $(z^m-1)/(z-1)$ by binary powering.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.24(2), p. 112 (the streaming error-detection problem).
The geometric weight and its binary-powering implementation are introduced here. -/
def fastGeom (z : K) (m : ℕ) :=
  if z = 1 then (m : K) else (npowBinRec m z - 1) / (z - 1)

/-- **Geometric weight identity.**
For any element $z$ of a field with decidable equality and any natural $m$, the binary-power
weight equals $\sum_{j=0}^{m-1}z^j$, interpreted as an empty sum at $m=0$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.24(2), p. 112 (the streaming error-detection problem).
The geometric weight identity is proved here. -/
theorem geom_eq (z : K) (m : ℕ) : fastGeom z m = ∑ j ∈ range m, z ^ j := by
  have hp (t : ℕ) : npowBinRec t z = z ^ t := by
    induction t with
    | zero => rw [npowBinRec_zero, pow_zero]
    | succ t ih => rw [npowBinRec_succ, pow_succ, ih]
  by_cases h : z = 1
  · simp [fastGeom, h]
  · simp [fastGeom, h, hp, geom_sum_eq h]

/-- **Single-pass syndrome fingerprint.** Let $K$ be a field with decidable equality extending
a field $F$. Fix a seed $b\in K$ and natural $m$. Starting at zero, add $y\sum_{0\le
j<m}(ab)^j$ for each pair $(a,y)\in F^2$ in stream order, with both entries embedded into $K$.
One running field element suffices in addition to the seed. If $ab=1$, the geometric sum is
$m$ in $K$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.24(2), p. 112, asks for a streaming error
detector. The update adding $y\sum_{j<m}(ab)^j$ to one accumulator over an extension field is
defined here, not prescribed by the exercise. -/
def fingerprint (m : ℕ) (b : K) (stream : List (F × F)) : K :=
  stream.foldl (fun acc ay ↦ acc + algebraMap F K ay.2 * fastGeom (algebraMap F K ay.1 * b) m) 0

private lemma fold_eq (m : ℕ) (b acc : K) (stream : List (F × F)) :
    stream.foldl (fun v ay ↦ v + algebraMap F K ay.2 * fastGeom (algebraMap F K ay.1 * b) m) acc =
      acc + (stream.map fun ay ↦ algebraMap F K ay.2 * fastGeom (algebraMap F K ay.1 * b) m).sum :=
  by
  induction stream generalizing acc with
  | nil => simp
  | cons ay l ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

private noncomputable def syndrome (a y : Fin n → F) (m : ℕ) : F[X] :=
  (degreeLTEquiv F m).symm (fun j ↦ moment a y j.val)

private lemma fingerprint_eq (a y : Fin n → F) (m : ℕ) (b : K) :
    fingerprint m b (List.ofFn fun i ↦ (a i, y i)) =
      ((syndrome a y m).map (algebraMap F K)).eval b := by
  unfold fingerprint
  rw [fold_eq, zero_add, List.map_ofFn, Fin.sum_ofFn]
  change _ = ((∑ j : Fin m, monomial j.val (moment a y j.val)).map (algebraMap F K)).eval b
  rw [Polynomial.map_sum, eval_finsetSum]
  simp only [Polynomial.map_monomial, eval_monomial]
  simp only [Function.comp_apply, geom_eq, mul_sum, moment, map_sum, map_mul, map_pow,
    sum_mul, mul_pow]
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

/-- **Full-length Reed–Solomon membership test.** Let $a_0,\ldots,a_{n-1}$ enumerate a finite
field $F$ once, and let $K$ be a finite extension with decidable equality and $|K|\ge3n$. Fix
a natural $k\le n$ and received values $y_i\in F$. For a uniform seed $b\in K$, accept when
the streaming checksum $\sum_i y_i\sum_{0\le j<n-k}(a_i b)^j$ vanishes. If some polynomial of
degree below $k$ has values $y_i$ at all $a_i$, every seed accepts; otherwise at least two
thirds of the seeds reject.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.24(2), p. 112, asks for streaming detection of a
full-length $[q,k]_q$ Reed–Solomon code with success at least $2/3$. Definition 2.3.2 (§2.3, p. 37)
identifies a code with its parity-check kernel. Perfect acceptance and at least $2/3$ rejection
for this checksum with a uniform seed in an extension of size at least $3q$ are proved here,
not a bit-complexity bound. -/
theorem fingerprint_test [Fintype K] (a : Fin n ≃ F) (hk : k ≤ n)
    (hK : 3 * n ≤ Fintype.card K) (y : Fin n → F) :
    let run := fun b : K ↦ fingerprint (n - k) b (List.ofFn fun i ↦ (a i, y i))
    (y ∈ code a k → ∀ b, run b = 0) ∧
      (y ∉ code a k → 2 * Fintype.card K ≤ 3 * #{b | run b ≠ 0}) := by
  classical
  let P := syndrome a y (n - k)
  have hz : P = 0 ↔ y ∈ code a k := by
    rw [← checks_iff a hk]
    let f (j : Fin (n - k)) := moment a y j.val
    let p := (degreeLTEquiv F (n - k)).symm f
    change (p : F[X]) = 0 ↔ ∀ j, f j = 0
    have he : p = 0 ↔ f = 0 := (degreeLTEquiv F (n - k)).symm.map_eq_zero_iff
    exact ⟨fun h j ↦ congrFun (he.mp (Subtype.ext h)) j,
      fun h ↦ congrArg Subtype.val (he.mpr (funext h))⟩
  constructor
  · intro hy b
    change fingerprint (n - k) b (List.ofFn fun i ↦ (a i, y i)) = 0
    rw [fingerprint_eq, show syndrome a y (n - k) = 0 from hz.mpr hy]
    simp
  · intro hy
    let Q := P.map (algebraMap F K)
    have hne : Q ≠ 0 := Polynomial.map_ne_zero (mt hz.mp hy)
    have hdeg : Q.natDegree < n - k := by
      rw [Polynomial.natDegree_map]
      apply (natDegree_lt_iff_degree_lt (mt hz.mp hy)).mpr
      exact mem_degreeLT.mp ((degreeLTEquiv F (n - k)).symm _).prop
    have hbad : #{b : K | Q.eval b = 0} ≤ Q.natDegree := calc
      _ ≤ Q.roots.toFinset.card := card_le_card fun b hb ↦ Multiset.mem_toFinset.mpr
        ((mem_roots hne).mpr (mem_filter.mp hb).2)
      _ ≤ _ := (Multiset.toFinset_card_le _).trans (card_roots' Q)
    have hsum := univ.card_filter_add_card_filter_not (fun b : K ↦ Q.eval b = 0)
    rw [card_univ] at hsum
    have harith {g e q : ℕ} (hs : e + g = q) (he : e < n) (hq : 3 * n ≤ q) :
        2 * q ≤ 3 * g := by omega
    change 2 * Fintype.card K ≤ 3 * #{b : K | fingerprint (n - k) b (List.ofFn _) ≠ 0}
    simp_rw [fingerprint_eq]
    exact harith hsum (hbad.trans_lt (hdeg.trans_le (Nat.sub_le ..))) hK

end Cslib.CodingTheory.ReedSolomon.StreamCheck
