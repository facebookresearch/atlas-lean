/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Trace
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Splitting a binary field into two trace fibers

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7.3, Proposition D.7.6(2), pp. 538–539. The book
factors X^q−X by the binary trace polynomial for q=2^t, t≥2. Here the polynomial identity is
separated from the finite-field interpretation, and the two trace fibers are counted
explicitly, including t=1.
-/

namespace MathlibExt.Combinatorics.Coding

open Finset Polynomial

/-- **Binary trace polynomial.** For a field $F$ and natural $t$, let
$T_t=\sum_{0≤j<t}X^{2^j}$ in $F[X]$, with $T_0=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7.3, Proposition D.7.6(2), pp. 538–539. The book
uses the sum of Frobenius monomials for the trace over the field of order 2^t with t≥2. Here
the polynomial sum is defined over any field for every natural t, with the empty sum at t=0. -/
@[expose] public noncomputable def binaryTracePolynomial (F : Type*) [Field F] (t : ℕ) : F[X] :=
  ∑ j ∈ range t, X ^ (2 ^ j)

variable {F : Type*} [Field F]

private lemma trace_succ (k : ℕ) : binaryTracePolynomial F (k + 1) =
    binaryTracePolynomial F k + X ^ (2 ^ k) := sum_range_succ _ _

private lemma trace_square_sub [CharP F 2] (t : ℕ) :
    binaryTracePolynomial F t ^ 2 - binaryTracePolynomial F t = X ^ (2 ^ t) - X := by
  induction t with
  | zero => simp [binaryTracePolynomial]
  | succ k ih =>
    rw [trace_succ, add_pow_char _ _ 2, ← pow_mul, pow_succ (2 : ℕ) k]
    linear_combination ih

private lemma trace_degree (k : ℕ) : (binaryTracePolynomial F (k + 1)).natDegree = 2 ^ k := by
  induction k with
  | zero => simp [binaryTracePolynomial]
  | succ k ih =>
    rw [trace_succ, natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
    rw [ih, natDegree_X_pow]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)

private lemma trace_support (t : ℕ) : (binaryTracePolynomial F t).support.card ≤ t := by
  induction t with
  | zero => simp [binaryTracePolynomial]
  | succ k ih =>
    rw [trace_succ]
    have h := (card_le_card (support_add (p := binaryTracePolynomial F k)
      (q := X ^ (2 ^ k)))).trans (card_union_le _ _)
    rw [support_X_pow, card_singleton] at h
    exact h.trans (Nat.add_le_add_right ih 1)

/-- **Sparse equal-degree trace factors.** For a field $F$ of characteristic two and $t≥1$,
write $T=\sum_{j<t}X^{2^j}$. Then $X^{2^t}-X=T(T-1)$. Both factors have degree
$2^{\max(0,t-1)}$; their numbers of nonzero coefficients are at most $t$ and $t+1$,
respectively.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Proposition D.7.6(2), pp. 538–539 (the book
assumes $t≥2$ and $|F|=2^t$; the formal identity needs only characteristic two). -/
public theorem binaryTracePolynomial_split [CharP F 2] {t : ℕ} (ht : 0 < t) :
    let T := binaryTracePolynomial F t
    X ^ (2 ^ t) - X = T * (T - 1) ∧ T.natDegree = 2 ^ (t - 1) ∧
      (T - 1).natDegree = 2 ^ (t - 1) ∧ T.support.card ≤ t ∧ (T - 1).support.card ≤ t + 1 := by
  intro T
  have hd : T.natDegree = 2 ^ (t - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    exact trace_degree k
  have hs := trace_support (F := F) t
  refine ⟨by simpa only [mul_sub, mul_one, ← sq] using (trace_square_sub (F := F) t).symm,
    hd, (natDegree_sub_eq_left_of_natDegree_lt ?_).trans hd, hs, ?_⟩
  · rw [hd, natDegree_one]; positivity
  · rw [CharTwo.sub_eq_add]
    have h := (card_le_card (support_add (p := T) (q := (1 : F[X])))).trans (card_union_le _ _)
    have h1 : (1 : F[X]).support = {0} := by
      simpa only [C_1] using support_C (one_ne_zero : (1 : F) ≠ 0)
    rw [h1, card_singleton] at h
    exact h.trans (Nat.add_le_add_right hs 1)

/-- **Root fibers of the two factors.** Let $F$ be a finite extension of $\mathbb F_2$ with
$|F|=2^t$, $t≥1$. For each bit $b∈\mathbb F_2$, the roots of $T_t-b$ in $F$ are exactly
the elements with field trace $b$. There are $2^{\max(0,t-1)}$ distinct elements in each
fiber, and each element of $F$ belongs to exactly one of the two fibers.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7.3, Proposition D.7.6(2), pp. 538–539. The book
identifies the two factors through trace values over the field of order 2^t and gives their
degree q/2 for t≥2. Here each distinct-root set is identified with its actual field-trace fiber
and counted as 2^(t−1) for t≥1. -/
public theorem binaryTracePolynomial_root_fibers [Finite F] [Algebra (ZMod 2) F] {t : ℕ}
    (ht : 0 < t) (hF : Nat.card F = 2 ^ t) :
    let T := binaryTracePolynomial F t
    let f := fun b : ZMod 2 ↦ T - C (algebraMap (ZMod 2) F b)
    (∀ x : F, ∃! b : ZMod 2, (f b).IsRoot x) ∧
      ∀ b : ZMod 2, (∀ x : F, (f b).IsRoot x ↔ Algebra.trace (ZMod 2) F x = b) ∧
        Nat.card {x : F // (f b).IsRoot x} = 2 ^ (t - 1) := by
  intro T f
  let L := Algebra.trace (ZMod 2) F
  have hd : Module.finrank (ZMod 2) F = t :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) ((FiniteField.pow_finrank_eq_natCard 2 F).trans hF)
  have he (x : F) : T.eval x = algebraMap (ZMod 2) F (L x) := by
    simp only [T, binaryTracePolynomial, eval_finsetSum, eval_pow, eval_X,
      L, FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, hd]
  have hroot (b : ZMod 2) (x : F) : (f b).IsRoot x ↔ L x = b := by
    rw [IsRoot.def, show f b = T - C _ from rfl, eval_sub, eval_C, he, sub_eq_zero,
      (algebraMap (ZMod 2) F).injective.eq_iff]
  refine ⟨fun x ↦ ⟨L x, (hroot _ _).mpr rfl, fun b hb ↦ ((hroot _ _).mp hb).symm⟩,
    fun b ↦ ⟨hroot b, ?_⟩⟩
  have hs : Function.Surjective L.toAddMonoidHom := Algebra.trace_surjective (ZMod 2) F
  have hker := AddSubgroup.card_ker_mul_card_of_surjective hs
  have hpow : 2 ^ t = 2 ^ (t - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ht]
  rw [Nat.card_zmod, hF, hpow] at hker
  let e : {x : F // (f b).IsRoot x} ≃ (L.toAddMonoidHom ⁻¹' ({b} : Set (ZMod 2))) :=
    Equiv.subtypeEquivRight (fun x ↦ hroot b x)
  rw [Nat.card_congr (e.trans (AddMonoidHom.fiberEquivKerOfSurjective hs b))]
  omega

/-- **The binary trace of a uniform field element is a fair bit.** Let $F$ be an extension of
$\mathbb F_2$ of order $q=2^w$ with $w\ge 1$. Evaluation of $\sum_{j=0}^{w-1} X^{2^j}$ is the
surjective linear trace to $\mathbb F_2$ followed by the inclusion into $F$. Each of the values
zero and one has $q/2=2^{w-1}$ preimages and probability $1/2$ under uniform sampling from $F$.
The probability statement is derived here from the fiber counts.

Source: The ATLAS page on the characteristic-two trace count cites
[Victor Shoup, *A Computational Introduction to Number Theory and Algebra*
(§20.4.2, (20.4), pp. 532–533; §20.5, Stage 2, p. 540)][shoup2008ntb] (not read; unverified). -/
public theorem binaryTracePolynomial_uniform {K : Type*} [field : Field K] [fin : Fintype K]
    [alg : Algebra (ZMod 2) K] {w : ℕ} (hw : 1 ≤ w) (hK : Nat.card K = 2 ^ w) :
    let M := fun a : K ↦ (binaryTracePolynomial K w).eval a
    M = ⇑((Algebra.linearMap (ZMod 2) K).comp (Algebra.trace (ZMod 2) K)) ∧
      Function.Surjective (Algebra.trace (ZMod 2) K) ∧
      Nat.card K / 2 = 2 ^ (w - 1) ∧
      ∀ b : ZMod 2, Nat.card {a : K // M a = algebraMap (ZMod 2) K b} = Nat.card K / 2 ∧
        (PMF.uniformFintype K).map M (algebraMap (ZMod 2) K b) = 1 / 2 := by
  classical
  intro M
  have fibers := (binaryTracePolynomial_root_fibers hw hK).2
  have size : Nat.card K = 2 ^ (w - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hw, hK]
  have half : Nat.card K / 2 = 2 ^ (w - 1) := by rw [size, Nat.mul_div_cancel _ (by decide)]
  refine ⟨?_, Algebra.trace_surjective (ZMod 2) K, half, fun b ↦ ?_⟩
  · funext a
    have ha := ((fibers (Algebra.trace (ZMod 2) K a)).1 a).mpr rfl
    simpa only [M, LinearMap.comp_apply, Algebra.linearMap_apply, IsRoot.def, eval_sub, eval_C,
      sub_eq_zero] using ha
  · have count : Nat.card {a : K // M a = algebraMap (ZMod 2) K b} = 2 ^ (w - 1) := by
      simpa only [IsRoot.def, eval_sub, eval_C, sub_eq_zero] using (fibers b).2
    refine ⟨count.trans half.symm, ?_⟩
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformFintype_apply, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    change (Nat.card {a : K // M a = algebraMap (ZMod 2) K b} : ENNReal) / Nat.card K = _
    rw [count, size, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [mul_one] using ENNReal.mul_div_mul_left 1 2
      (Nat.cast_ne_zero.mpr (by positivity : (2 : ℕ) ^ (w - 1) ≠ 0)) (ENNReal.natCast_ne_top _)

end MathlibExt.Combinatorics.Coding
