/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/-!
# Digit-sum degree of univariate polynomials

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Definition 13.3.9 and Proposition 13.3.10(1)–(3), pp.
284–286. The book treats digit-sum degree over the extension field. Here the first two
inequalities are proved over semirings and the reduction bound over nontrivial commutative
rings.
-/

@[expose] public section

namespace Polynomial

open Finset

/-- **Digit-sum degree.** For a polynomial $f$, its $q$-degree is the largest base-$q$ digit sum
of an exponent with nonzero coefficient; the empty support has weight zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Definition 13.3.9, p. 284, over the extension field. Here
the definition is on semirings, with zero assigned to empty support. -/
noncomputable def qDegree {R : Type*} [Semiring R] (q : ℕ) (f : R[X]) : ℕ :=
  f.support.sup fun e ↦ (q.digits e).sum

private lemma digitSum_add_le {q : ℕ} (hq : 1 < q) (a b : ℕ) :
    (q.digits (a + b)).sum ≤ (q.digits a).sum + (q.digits b).sum := by
  let B := (Nat.log q (a + b)).succ
  have expand (x : ℕ) (hx : x ≤ a + b) :
      (q.digits x).sum + (q - 1) * ∑ j ∈ range B, x / q ^ j.succ = x := by
    have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := q) x
    have hsub : range (Nat.log q x).succ ⊆ range B :=
      range_mono (Nat.succ_le_succ (Nat.log_mono_right hx))
    rw [sum_subset hsub (fun j _ hj ↦ ?_)] at h
    · have := Nat.digit_sum_le q x
      omega
    · apply Nat.div_eq_of_lt
      apply (Nat.lt_pow_succ_log_self hq x).trans_le
      exact Nat.pow_le_pow_right (by omega) (by simp only [mem_range, not_lt] at hj; omega)
  have hcarry := sum_le_sum (s := range B) (fun j _ ↦
    show a / q ^ j.succ + b / q ^ j.succ ≤ (a + b) / q ^ j.succ from Nat.div_add_div_le_add_div)
  rw [sum_add_distrib] at hcarry
  have h := Nat.mul_le_mul_left (q - 1) hcarry
  rw [Nat.mul_add] at h
  have := expand a (by omega)
  have := expand b (by omega)
  have := expand (a + b) le_rfl
  omega

private lemma digitSum_blocks {q : ℕ} (hq : 1 < q) (m e : ℕ) :
    (q.digits (e / q ^ m)).sum + (q.digits (e % q ^ m)).sum = (q.digits e).sum := by
  have hd (l : List ℕ) (hl : ∀ x ∈ l, x < q) : (q.digits (Nat.ofDigits q l)).sum = l.sum :=
    Nat.sum_digits_ofDigits_eq_sum hq (l := l.length) ⟨rfl, hl⟩
  rw [Nat.self_div_pow_eq_ofDigits_drop m e hq, Nat.self_mod_pow_eq_ofDigits_take m e hq,
    hd _ (fun _ hx ↦ Nat.digits_lt_base hq (List.mem_of_mem_drop hx)),
    hd _ (fun _ hx ↦ Nat.digits_lt_base hq (List.mem_of_mem_take hx)), add_comm, ← List.sum_append,
    List.take_append_drop]

private lemma qDegree_add_le {R : Type*} [Semiring R] (q : ℕ) (f g : R[X]) :
    qDegree q (f + g) ≤ max (qDegree q f) (qDegree q g) := by
  classical
  exact (sup_mono support_add).trans_eq (sup_union ..)

/-- **Digit-sum degree under linear combination.** For coefficients $a,b$ and polynomials
$f,g$, the $q$-degree of $af+bg$ is at most the larger of the two input degrees.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.10(1), p. 285, over the extension field.
This inequality holds over a semiring. -/
theorem qDegree_linearCombination_le {R : Type*} [Semiring R] (q : ℕ) (a b : R) (f g : R[X]) :
    qDegree q (a • f + b • g) ≤ max (qDegree q f) (qDegree q g) :=
  (qDegree_add_le ..).trans (max_le_max (sup_mono (support_smul a f)) (sup_mono (support_smul b g)))

/-- **Digit-sum degree under multiplication.** In base $q\ge2$, the $q$-degree of $fg$ is at
most the sum of the two $q$-degrees.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.10(2), p. 285, over the extension field.
Here any semiring and integer base at least two suffice. -/
theorem qDegree_mul_le {R : Type*} [Semiring R] {q : ℕ} (hq : 1 < q) (f g : R[X]) :
    qDegree q (f * g) ≤ qDegree q f + qDegree q g := by
  refine Finset.sup_le_iff.mpr fun n hn ↦ ?_
  have h := mem_support_iff.mp hn
  rw [coeff_mul] at h
  obtain ⟨⟨i, j⟩, hij, hc⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← mem_antidiagonal.mp hij]
  exact (digitSum_add_le hq i j).trans (add_le_add
    (le_sup (f := fun t ↦ (q.digits t).sum) (mem_support_iff.mpr (left_ne_zero_of_mul hc)))
    (le_sup (f := fun t ↦ (q.digits t).sum) (mem_support_iff.mpr (right_ne_zero_of_mul hc))))

private lemma qDegree_monomial_le {R : Type*} [Semiring R] (q e : ℕ) (a : R) :
    qDegree q (monomial e a) ≤ (q.digits e).sum := by
  refine Finset.sup_le_iff.mpr fun j hj ↦ ?_
  rw [mem_singleton.mp (support_monomial_subset e a hj)]

private lemma qDegree_reduced_monomial_le {R : Type*} [CommRing R] [Nontrivial R] {q m : ℕ}
    (hq : 1 < q) (hm : 0 < m) (e : ℕ) (a : R) :
    qDegree q (monomial e a %ₘ (X ^ (q ^ m) - X)) ≤ (q.digits e).sum := by
  let Q := q ^ m
  have hQ : 1 < Q := (Nat.one_lt_pow_iff hm.ne').2 hq
  have hmon : (X ^ Q - X : R[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hQ)
  change qDegree q (monomial e a %ₘ (X ^ Q - X)) ≤ _
  induction e using Nat.strongRecOn with | ind e ih =>
    by_cases he : e < Q
    · rw [(modByMonic_eq_self_iff hmon).2 ?_]
      · exact qDegree_monomial_le _ _ _
      · rw [degree_X_pow_sub_X hQ]
        exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast he)
    · let t := e / Q
      let s := e % Q
      have heq : Q * t + s = e := Nat.div_add_mod _ _
      have ht : 0 < t := Nat.div_pos (by omega) (by omega)
      have hlt : t + s < e := by nlinarith [Nat.mul_lt_mul_of_pos_right hQ ht]
      have hdvd : (X ^ Q - X : R[X]) ∣ monomial e a - monomial (t + s) a := by
        have hf : monomial e a - monomial (t + s) a =
            C a * X ^ s * ((X ^ Q) ^ t - X ^ t) := by
          rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← heq, pow_add, pow_mul,
            pow_add]
          ring
        rw [hf]
        exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
      rw [modByMonic_eq_of_dvd_sub hmon hdvd]
      exact (ih _ hlt).trans ((digitSum_add_le hq t s).trans_eq (digitSum_blocks hq m e))

/-- **Digit-sum degree under reduction.** For $q\ge2$ and $m\ge1$, taking the polynomial
remainder modulo $X^{q^m}-X$ over a nontrivial commutative ring cannot increase $q$-degree.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.10(3), pp. 285–286, for finite-field
coefficients. The formal remainder bound here holds over any nontrivial commutative ring. -/
theorem qDegree_modByMonic_le {R : Type*} [CommRing R] [Nontrivial R] {q m : ℕ}
    (hq : 1 < q) (hm : 0 < m) (f : R[X]) :
    qDegree q (f %ₘ (X ^ (q ^ m) - X)) ≤ qDegree q f := by
  let M : R[X] := X ^ (q ^ m) - X
  change qDegree q (M.modByMonicHom f) ≤ _
  conv_lhs => rw [← f.sum_monomial_eq, sum_def, map_sum]
  refine Finset.sup_le_iff.mpr fun j hj ↦ ?_
  have h := mem_support_iff.mp hj
  rw [finsetSum_coeff] at h
  obtain ⟨e, he, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (le_sup (f := fun j ↦ (q.digits j).sum) (mem_support_iff.mpr hne)).trans
    ((qDegree_reduced_monomial_le hq hm e (f.coeff e)).trans
      (le_sup (f := fun t ↦ (q.digits t).sum) he))

end Polynomial
