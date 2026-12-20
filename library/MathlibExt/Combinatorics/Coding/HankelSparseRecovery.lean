/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Sparse recovery by Hankel linear prediction

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 asks for rational
reconstruction and sparse recovery over a finite field. Here a Hankel system and an exponent
scan recover exactly $t$ nonzero terms over any field with distinct required powers; no time
bound is proved.
-/

namespace MathlibExt.Combinatorics.Coding.Prony

open Polynomial Finset Matrix
open scoped Matrix

variable {F : Type*} [Field F] {t : ℕ}

/-- **Hankel matrix from the samples.** For a field $F$, a natural $t$ and $2t$ samples
$s_0,\ldots,s_{2t-1}$, the entry at $(i,j)$ is $s_{i+j}$ for $0≤i,j<t$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 (sparse recovery goal;
Hankel realization here). -/
@[expose] public def hankel (s : Fin (2 * t) → F) : Matrix (Fin t) (Fin t) F :=
  Matrix.of fun i j ↦ s ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

private def target (s : Fin (2 * t) → F) (i : Fin t) := s ⟨i.val + t, by have := i.isLt; omega⟩
private def first (s : Fin (2 * t) → F) (i : Fin t) := s ⟨i.val, by have := i.isLt; omega⟩

/-- **Monic prediction polynomial.** For $2t$ field samples $s$, solve $Ha=-b$ with the
inverse of their Hankel matrix and $b_i=s_{i+t}$, and return $X^t+\sum_{j<t}a_jX^j$.
The recovery guarantee applies when the data have exactly $t$ distinct nodes of nonzero weight.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 (locator recovery; monic
prediction form here). -/
public noncomputable def annihilator (s : Fin (2 * t) → F) : F[X] :=
  let a := (hankel s)⁻¹ *ᵥ (-target s)
  X ^ t + ∑ j : Fin t, C (a j) * X ^ j.val

private lemma solve {A : Matrix (Fin t) (Fin t) F} (h : A.det ≠ 0) {a b : Fin t → F}
    (hab : A *ᵥ a = b) : A⁻¹ *ᵥ b = a := by
  rw [← hab, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

private lemma split_monic {p : F[X]} (hp : p.Monic) (hd : p.natDegree = t) :
    p = X ^ t + ∑ j : Fin t, C (p.coeff j.val) * X ^ j.val := by
  have h := p.as_sum_range_C_mul_X_pow
  rw [hd, sum_range_succ, ← hd, hp.coeff_natDegree, C_1, one_mul, hd, sum_range, add_comm] at h
  exact h

/-- **Nonsingularity and the exact annihilator.** Fix $t$ distinct nodes $β_j$ in a field,
nonzero weights $w_j$, and samples $s_i=\sum_jw_jβ_j^i$ for $0≤i<2t$. Write $V_{ji}=β_j^i$.
Then $H=V^T\operatorname{diag}(w)V$ is nonsingular and the computed polynomial equals
$\prod_j(X-β_j)$. In particular all nodes are recovered as simple roots, even if some samples
vanish.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 (a Hankel solution to the
recovery problem). -/
public theorem hankel_prediction (s : Fin (2 * t) → F) (β w : Fin t → F) (hb : Function.Injective β)
    (hw : ∀ j, w j ≠ 0) (hs : ∀ i, s i = ∑ j, w j * β j ^ i.val) :
    hankel s = (vandermonde β)ᵀ * diagonal w * vandermonde β ∧ (hankel s).det ≠ 0 ∧
      annihilator s = ∏ j, (X - C (β j)) := by
  let V := vandermonde β
  have hmat : hankel s = Vᵀ * diagonal w * V := by
    ext i j
    change s ⟨i.val + j.val, _⟩ = _
    rw [hs, Matrix.mul_apply]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_diagonal, transpose_apply]
    change w l * β l ^ (i.val + j.val) = β l ^ i.val * w l * β l ^ j.val
    rw [pow_add]; ring
  have hV : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hb
  have hdet : (hankel s).det ≠ 0 := by
    rw [hmat, det_mul, det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero (mul_ne_zero hV (prod_ne_zero_iff.mpr fun j _ ↦ hw j)) hV
  refine ⟨hmat, hdet, ?_⟩
  let P : F[X] := ∏ j, (X - C (β j))
  have hp : P.Monic := monic_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (β j))
  have hd : P.natDegree = t := by
    rw [show P = _ from rfl, natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (β j))]; simp
  let a (j : Fin t) := P.coeff j.val
  have hroot (l : Fin t) : ∑ j, β l ^ j.val * a j = -(β l ^ t) := by
    have he : P.eval (β l) = 0 := by
      rw [show P = _ from rfl, eval_prod]
      exact prod_eq_zero (mem_univ l) (by simp)
    have h := congrArg (Polynomial.eval (β l)) (split_monic hp hd)
    rw [he, eval_add, eval_pow, eval_X, eval_finsetSum] at h
    simp only [eval_mul, eval_C, eval_pow, eval_X] at h
    simp_rw [mul_comm (β l ^ _) (a _)]
    exact eq_neg_of_add_eq_zero_right h.symm
  have hsolve : hankel s *ᵥ a = -target s := by
    funext i
    rw [hmat, ← mulVec_mulVec, ← mulVec_mulVec]
    change (∑ l, β l ^ i.val * (diagonal w *ᵥ (V *ᵥ a)) l) = -s ⟨i.val + t, _⟩
    rw [hs, ← sum_neg_distrib]
    apply sum_congr rfl
    intro l _
    rw [mulVec_diagonal, show (V *ᵥ a) l = _ from hroot l]
    change _ = -(w l * β l ^ (i.val + t))
    rw [pow_add]; ring
  unfold annihilator
  rw [solve hdet hsolve]
  exact (split_monic hp hd).symm

private lemma sum_enum {A : Type*} [AddCommMonoid A] (S : Finset ℕ) (h : S.card = t) (g : ℕ → A) :
    ∑ j, g (S.orderEmbOfFin h j) = ∑ j ∈ S, g j :=
  ((S.orderIsoOfFin h).toEquiv.sum_comp (fun j : S ↦ g j.val)).trans (sum_coe_sort S g)

variable [DecidableEq F]

/-- **Exponent scan.** Given $2t$ field samples $s$, a ratio $α$ and a natural upper bound
$n$ for the exponents, keep exactly the $e<n$ for which the computed annihilator vanishes at
$α^e$. Field equality is decidable; this scan does not require a discrete logarithm.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 asks how to recover the
exponents. Here they are found by scanning $e<n$ for roots of the monic Hankel annihilator at
$\alpha^e$; this is not a complexity bound in the sparsity.
-/
public noncomputable def scan (n : ℕ) (α : F) (s : Fin (2 * t) → F) : Finset ℕ :=
  (range n).filter fun e ↦ (annihilator s).eval (α ^ e) = 0

/-- **Reconstruction from the measured samples.** For a field with decidable equality, let
$n$ be the exponent bound, $α$ the ratio, and $s_i$ the samples at $α^{i+1}$ for $i<2t$.
Enumerate the scanned exponents in increasing order. Solve the transposed Vandermonde
system for the first $t$ samples and divide each answer by its node to undo the initial shift.
If the scan has the wrong size return zero; no correctness guarantee is given on invalid data.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 (recovery of terms; no
running-time assertion). -/
public noncomputable def recover (n : ℕ) (α : F) (s : Fin (2 * t) → F) : F[X] :=
  let S := scan n α s
  if h : S.card = t then
    let e := S.orderEmbOfFin h
    let β := fun i ↦ α ^ e i
    let w := (vandermonde β)ᵀ⁻¹ *ᵥ first s
    ∑ j, C (w j / β j) * X ^ e j
  else 0

/-- **Exact support and coefficient recovery.** Over a field with decidable equality let $f$
have degree less than $n$ and exactly $t$ nonzero coefficients. Let $α≠0$ have distinct
powers $α^e$ for $0≤e<n$. Given just the $2t$ measurements $s_i=f(α^{i+1})$, the Hankel
matrix is nonsingular, the scan returns precisely the support of $f$, and reconstruction
returns $f$ itself, including all its coefficients.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 asks for finite-field term
recovery via a rational congruence. Here the Hankel method reconstructs from $2t$ shifted
geometric samples when the support has exactly $t$ elements; it does not establish the
requested runtime. -/
public theorem recover_geometric {n : ℕ} (α : F) (ha : α ≠ 0)
    (hinj : Function.Injective (fun e : Fin n ↦ α ^ e.val)) (f : F[X]) (hd : f.degree < n)
    (ht : f.support.card = t) (s : Fin (2 * t) → F)
    (hs : ∀ i, s i = f.eval (α ^ (i.val + 1))) :
    (hankel s).det ≠ 0 ∧ scan n α s = f.support ∧ recover n α s = f := by
  classical
  let e := f.support.orderEmbOfFin ht
  let β (j : Fin t) := α ^ e j
  let w (j : Fin t) := f.coeff (e j) * β j
  have hmem (j : Fin t) : e j ∈ f.support := orderEmbOfFin_mem _ _ _
  have hlt {a : ℕ} (h : a ∈ f.support) : a < n :=
    WithBot.coe_lt_coe.mp ((le_degree_of_mem_supp a h).trans_lt hd)
  have hpow {a b : ℕ} (h₁ : a < n) (h₂ : b < n) (h : α ^ a = α ^ b) : a = b :=
    congrArg Fin.val (hinj (a₁ := ⟨a, h₁⟩) (a₂ := ⟨b, h₂⟩) h)
  have hb : Function.Injective β := fun i j h ↦
    e.injective (hpow (hlt (hmem i)) (hlt (hmem j)) h)
  have hw (i : Fin t) : w i ≠ 0 := mul_ne_zero (mem_support_iff.mp (hmem i)) (pow_ne_zero _ ha)
  have moment (i : Fin (2 * t)) : s i = ∑ j, w j * β j ^ i.val := by
    rw [hs, eval_eq_sum, sum_def,
      ← sum_enum f.support ht (fun j ↦ f.coeff j * (α ^ (i.val + 1)) ^ j)]
    apply sum_congr rfl
    intro j _
    dsimp only [w, β]
    rw [mul_assoc, ← pow_succ', ← pow_mul, Nat.mul_comm (i.val + 1), pow_mul]
  obtain ⟨_, hdet, hA⟩ := hankel_prediction s β w hb hw moment
  have hscan : scan n α s = f.support := by
    ext a
    simp only [scan, mem_filter, mem_range, hA, eval_prod, prod_eq_zero_iff, mem_univ, true_and,
      eval_sub, eval_X, eval_C, sub_eq_zero]
    constructor
    · rintro ⟨ha', i, hi⟩
      exact (hpow ha' (hlt (hmem i)) hi) ▸ hmem i
    · intro h
      obtain ⟨j, hj⟩ := (f.support.orderIsoOfFin ht).surjective ⟨a, h⟩
      have he : e j = a := congrArg Subtype.val hj
      exact ⟨hlt h, j, by simp only [β, he]⟩
  refine ⟨hdet, hscan, ?_⟩
  have heq : (vandermonde β)ᵀ *ᵥ w = first s := by
    funext i
    change (∑ j, β j ^ i.val * w j) = s ⟨i.val, _⟩
    rw [moment]; exact sum_congr rfl fun j _ ↦ mul_comm ..
  have hsol := solve (A := (vandermonde β)ᵀ) (by
    rw [det_transpose]; exact det_vandermonde_ne_zero_iff.mpr hb) heq
  simp only [recover, hscan, dite_eq_left ht]
  change (∑ i, C ((((vandermonde β)ᵀ⁻¹ *ᵥ first s) i) / β i) * X ^ e i) = f
  rw [hsol]
  have hβ (i : Fin t) : β i ≠ 0 := pow_ne_zero _ ha
  simp only [w, mul_div_cancel_right₀ _ (hβ _)]
  exact (sum_enum f.support ht (fun i ↦ C (f.coeff i) * X ^ i)).trans
    f.as_sum_support_C_mul_X_pow.symm

end MathlibExt.Combinatorics.Coding.Prony
