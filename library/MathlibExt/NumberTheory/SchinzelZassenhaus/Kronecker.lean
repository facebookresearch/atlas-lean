/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import MathlibExt.LinearAlgebra.Matrix.Hankel

@[expose] public section

/-!
# Kronecker's rationality criterion via Hankel determinants

If the Hankel determinants `det (b (i + j))_{0 ≤ i, j < k}` of a sequence `b` over a field
vanish for all large `k`, then the power series `∑ bₙ Xⁿ` is the expansion of a rational
function `p / q` with `q(0) ≠ 0`.

The proof works with the linear functional `φ` on `K[X]` sending `Xⁿ` to `bₙ`; the `k × k`
Hankel matrix is the Gram matrix of `(p, q) ↦ φ (p * q)` on polynomials of degree `< k`.
Let `h` be least with all Hankel determinants of size `> h` zero. Then the determinant of size
`h` is nonzero, a kernel vector of size `h + 1` gives a polynomial `C` of degree exactly `h`
with `φ (Xⁿ C) = 0` for `n ≤ h`, and an induction on `n` (dividing a kernel polynomial of each
larger Hankel matrix by `C`) shows `φ (Xⁿ C) = 0` for all `n`. The reversal `q` of `C` then
makes `q * ∑ bₙ Xⁿ` a polynomial.

## Main results

* `exists_rational_of_eventually_det_hankelFin_eq_zero`: Kronecker's criterion.

## References

* R. Salem, *Algebraic numbers and Fourier analysis*, Chapter I.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus
open Polynomial Filter

namespace KroneckerCriterion

variable {K : Type*} [Field K]

/-- The linear functional on `K[X]` sending `X ^ n` to `b n`. -/
private noncomputable def hankelFunctional (b : ℕ → K) : K[X] →ₗ[K] K :=
  Polynomial.lsum fun n => (LinearMap.id : K →ₗ[K] K).smulRight (b n)

/-- The functional sends `a Xⁿ` to `a * b n`. -/
private lemma hankelFunctional_monomial (b : ℕ → K) (n : ℕ) (a : K) :
    hankelFunctional b (monomial n a) = a * b n := by
  simp [hankelFunctional, lsum_apply]

/-- For `deg p < k`, `φ (Xⁱ p) = ∑_{j < k} b (i + j) pⱼ`, a row of the Hankel matrix applied to
the coefficients of `p`. -/
private lemma hankelFunctional_X_pow_mul (b : ℕ → K) (i k : ℕ) {p : K[X]} (hp : p.degree < k) :
    hankelFunctional b (X ^ i * p) = ∑ j ∈ Finset.range k, b (i + j) * p.coeff j := by
  have hp' : p = ∑ j ∈ Finset.range k, monomial j (p.coeff j) := by
    ext n
    simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    by_cases hn : n < k
    · rw [Finset.sum_eq_single n (fun j _ hj => ite_eq_right (Ne.symm hj))
        (fun h => absurd (Finset.mem_range.2 hn) h),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right ?_)]
      · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (by exact_mod_cast not_lt.1 hn))
      · rintro rfl; exact hn (Finset.mem_range.1 hj)
  conv_lhs => rw [hp']
  simp only [Finset.mul_sum, map_sum, X_pow_mul_monomial, hankelFunctional_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm j i, mul_comm]

/-- The Hankel matrix applied to the coefficient vector of `p` (with `deg p < k`) has `i`-th
entry `φ (Xⁱ p)`. -/
private lemma hankel_mulVec (b : ℕ → K) (k : ℕ) (p : K[X]) (hp : p ∈ degreeLT K k) (i : Fin k) :
    (Matrix.hankelFin k b).mulVec (degreeLTEquiv K k ⟨p, hp⟩) i =
      hankelFunctional b (X ^ (i : ℕ) * p) := by
  rw [hankelFunctional_X_pow_mul b i k (mem_degreeLT.1 hp)]
  simp only [Matrix.mulVec, dotProduct, Matrix.hankelFin_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun j => b (i + j) * p.coeff j) k]
  rfl

/-- A singular `k × k` Hankel matrix gives a nonzero `p` of degree `< k` with `φ (Xⁱ p) = 0` for
all `i < k`. -/
private lemma exists_of_det_hankelFin_eq_zero (b : ℕ → K) {k : ℕ}
    (h : (Matrix.hankelFin k b).det = 0) :
    ∃ p ∈ degreeLT K k, p ≠ 0 ∧ ∀ i < k, hankelFunctional b (X ^ i * p) = 0 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  set q := (degreeLTEquiv K k).symm v with hq
  refine ⟨q.1, q.2, fun h0 => hv0 ?_, fun i hi => ?_⟩
  · have : q = 0 := Subtype.ext h0
    rw [← (degreeLTEquiv K k).apply_symm_apply v, ← hq, this, map_zero]
  · have := congrFun hv ⟨i, hi⟩
    rw [← (degreeLTEquiv K k).apply_symm_apply v, ← hq] at this
    rw [← hankel_mulVec b k q.1 q.2 ⟨i, hi⟩]
    exact this

/-- If the `k × k` Hankel matrix is nonsingular, the only `p` of degree `< k` with `φ (Xⁱ p) = 0`
for all `i < k` is `p = 0`. -/
private lemma eq_zero_of_det_hankelFin_ne_zero (b : ℕ → K) {k : ℕ}
    (h : (Matrix.hankelFin k b).det ≠ 0) {p : K[X]} (hp : p ∈ degreeLT K k)
    (hφ : ∀ i < k, hankelFunctional b (X ^ i * p) = 0) : p = 0 := by
  by_contra hp0
  refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨degreeLTEquiv K k ⟨p, hp⟩, ?_, ?_⟩)
  · intro h0
    exact hp0 (congrArg Subtype.val ((degreeLTEquiv K k).map_eq_zero_iff.1 h0))
  · funext i
    rw [hankel_mulVec b k p hp i]
    exact hφ i i.2

/-- Expanding the pairing of `X ^ r * (C * s)` along the coefficients of `s`. -/
private lemma hankelFunctional_mul_expand (b : ℕ → K) (r : ℕ) (C s : K[X]) :
    hankelFunctional b (X ^ r * (C * s)) =
      ∑ k ∈ Finset.range (s.natDegree + 1), s.coeff k * hankelFunctional b (X ^ (r + k) * C) := by
  conv_lhs => rw [s.as_sum_range]
  simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : X ^ r * (C * monomial k (s.coeff k)) = s.coeff k • (X ^ (r + k) * C) := by
    rw [smul_eq_C_mul, ← C_mul_X_pow_eq_monomial, pow_add]
    ring
  rw [this, map_smul, smul_eq_mul]

/-- If all Hankel determinants of size greater than `N` vanish, `b` satisfies a linear recurrence
with constant coefficients. -/
private lemma exists_recurrence (b : ℕ → K) (N : ℕ)
    (hN : ∀ k, N < k → (Matrix.hankelFin k b).det = 0) :
    ∃ C : K[X], C ≠ 0 ∧ ∀ n, hankelFunctional b (X ^ n * C) = 0 := by
  classical
  have hex : ∃ h, ∀ k, h < k → (Matrix.hankelFin k b).det = 0 := ⟨N, hN⟩
  set h := Nat.find hex with hh
  have hzero : ∀ k, h < k → (Matrix.hankelFin k b).det = 0 := Nat.find_spec hex
  have hne : (Matrix.hankelFin h b).det ≠ 0 := by
    rcases Nat.eq_zero_or_eq_succ_pred h with h0 | h0
    · rw [h0]; simp
    · have hmin := Nat.find_min hex (show h - 1 < h by omega)
      push Not at hmin
      obtain ⟨k, hk, hk0⟩ := hmin
      have : k = h := by
        by_contra hkh
        exact hk0 (hzero k (by omega))
      rwa [this] at hk0
  obtain ⟨C, hCdeg, hC0, hCφ⟩ := exists_of_det_hankelFin_eq_zero b (hzero (h + 1) (by omega))
  have hCnat : C.natDegree = h := by
    have hle : C.natDegree ≤ h := by
      have := mem_degreeLT.1 hCdeg
      exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hC0).2 (by exact_mod_cast this))
    refine le_antisymm hle (not_lt.1 fun hlt => hC0 ?_)
    refine eq_zero_of_det_hankelFin_ne_zero b hne (mem_degreeLT.2 ?_) fun i hi => hCφ i (by omega)
    exact (natDegree_lt_iff_degree_lt hC0).1 hlt
  refine ⟨C, hC0, fun M => ?_⟩
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  by_cases hMh : M ≤ h
  · exact hCφ M (by omega)
  by_contra hM
  obtain ⟨p, hpdeg, hp0, hpφ⟩ := exists_of_det_hankelFin_eq_zero b (hzero (M + 1) (by omega))
  have hdiv := EuclideanDomain.div_add_mod p C
  set s := p / C
  set t := p % C
  have htdeg : t.degree < h := by
    have := degree_mod_lt p hC0
    rwa [degree_eq_natDegree hC0, hCnat] at this
  -- the quotient has degree at most `M - h`
  have hs : s ≠ 0 → h + s.natDegree ≤ M := by
    intro hs0
    have hCs : C * s = p - t := by rw [← hdiv]; ring
    have hdeg : (C * s).degree < (M + 1 : ℕ) := by
      rw [hCs]
      refine lt_of_le_of_lt (degree_sub_le p t) (max_lt (mem_degreeLT.1 hpdeg) ?_)
      exact lt_trans htdeg (by exact_mod_cast (show h < M + 1 by omega))
    have hCs0 : C * s ≠ 0 := mul_ne_zero hC0 hs0
    have := (natDegree_lt_iff_degree_lt hCs0).2 hdeg
    rw [natDegree_mul hC0 hs0, hCnat] at this
    omega
  have hvan : ∀ r, r + s.natDegree < M → hankelFunctional b (X ^ r * (C * s)) = 0 := by
    intro r hr
    rw [hankelFunctional_mul_expand]
    exact Finset.sum_eq_zero fun k hk => by
      rw [ih (r + k) (by have := Finset.mem_range.1 hk; omega), mul_zero]
  have ht0 : t = 0 := by
    refine eq_zero_of_det_hankelFin_ne_zero b hne (mem_degreeLT.2 htdeg) fun i hi => ?_
    have h1 : t = p - C * s := by rw [← hdiv]; ring
    rw [h1, mul_sub, map_sub, hpφ i (by omega), zero_sub, neg_eq_zero]
    by_cases hs0 : s = 0
    · simp [hs0]
    · exact hvan i (by have := hs hs0; omega)
  have hs0 : s ≠ 0 := by
    rintro hs0
    apply hp0
    rw [← hdiv, ← ht0, hs0]
    simp [t, ht0]
  have hsM := hs hs0
  have hpC : p = C * s := by rw [← hdiv, ht0, add_zero]
  have key := hpφ (M - s.natDegree) (by omega)
  rw [hpC, hankelFunctional_mul_expand, Finset.sum_eq_single s.natDegree] at key
  · rw [show M - s.natDegree + s.natDegree = M by omega] at key
    exact hM ((mul_eq_zero.1 key).resolve_left (leadingCoeff_ne_zero.2 hs0))
  · intro k hk hkd
    have := Finset.mem_range.1 hk
    rw [ih (M - s.natDegree + k) (by omega), mul_zero]
  · intro h'; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h'

end KroneckerCriterion

open KroneckerCriterion in
/-- **Kronecker's rationality criterion.** Let $(b_n)_{n \ge 0}$ be a sequence in a field $K$. If
the Hankel determinants $\det (b_{i+j})_{0 \le i, j < k}$ vanish for all sufficiently large $k$,
then there are polynomials $p, q \in K[X]$ with $q(0) \ne 0$ and $q \cdot \sum_n b_n X^n = p$ in
$K[[X]]$.

Source: R. Salem, *Algebraic numbers and Fourier analysis*, Chapter I. -/
theorem exists_rational_of_eventually_det_hankelFin_eq_zero {K : Type*} [Field K] (b : ℕ → K)
    (h : ∀ᶠ k in atTop, (Matrix.hankelFin k b).det = 0) :
    ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ (q : PowerSeries K) * PowerSeries.mk b = (p : PowerSeries K) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨C, hC0, hCφ⟩ := exists_recurrence b N fun k hk => hN k hk.le
  set d := C.natDegree
  set q : K[X] := ∑ j ∈ Finset.range (d + 1), monomial (d - j) (C.coeff j) with hq
  have hcoeff : ∀ n, d ≤ n → PowerSeries.coeff n ((q : PowerSeries K) * PowerSeries.mk b) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hq' : (q : PowerSeries K) =
        ∑ j ∈ Finset.range (d + 1), PowerSeries.C (C.coeff j) * PowerSeries.X ^ (d - j) := by
      rw [← coeToPowerSeries.ringHom_apply, hq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeToPowerSeries.ringHom_apply, ← C_mul_X_pow_eq_monomial, coe_mul, coe_pow, coe_C, coe_X]
    have hφ := hCφ m
    rw [hankelFunctional_X_pow_mul b m (d + 1) (p := C) ?_] at hφ
    · rw [hq', Finset.sum_mul, map_sum, ← hφ]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd := Finset.mem_range.1 hj
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
        PowerSeries.coeff_mk, show m + d - (d - j) = m + j by omega, mul_comm]
    · exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  refine ⟨PowerSeries.trunc d ((q : PowerSeries K) * PowerSeries.mk b), q, ?_, ?_⟩
  · rw [hq, finsetSum_coeff, Finset.sum_eq_single d]
    · rw [Nat.sub_self, coeff_monomial_same]
      exact leadingCoeff_ne_zero.2 hC0
    · intro j hj hjd
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
      have := Finset.mem_range.1 hj
      omega
    · intro h'; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h'
  · ext n
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · exact hcoeff n (not_lt.1 hn)

end MathlibExt.NumberTheory.SchinzelZassenhaus
