/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.OkounkovSpan
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Substitution


/-!
# Brackets, Okounkov qMZVs and Bradley–Zhao qMZVs span the circular space

This module defines `MetaMathlibExt.eulerianQSeries`, `MetaMathlibExt.biBracketPartial`
and `MetaMathlibExt.biBracket`. The theorem
`MetaMathlibExt.qMZVSpaceCirc_one_eq_span_bracket_okounkov_bz` identifies the circular
space with the three spans over indices whose every entry is at least two.
The empty index is included. Polynomial weight reduction gives the Bradley–Zhao
span, and Stirling numbers relate its letters to Eulerian q-series. The linear
combinations hold uniformly in the cutoff before passing to complete series.
The Okounkov equality uses the existing spanning theorem.

## Main results

* `MetaMathlibExt.qMZVSpaceCirc_one_eq_span_bracket_okounkov_bz`

## References

Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6 (arXiv:2111.00051), Proposition 16.
-/

open PowerSeries
namespace MetaMathlibExt
@[expose] public section
/-- **Eulerian q-series.** For natural numbers $k$ and $m \ge 1$, the Eulerian $q$-series is
$$
\sum_{n \ge 1} \frac{n^{k-1}}{(k-1)!} \, q^{mn},
$$
the inner sum of a bi-bracket; here $k - 1$ is read as $0$ when $k = 0$. For $m = 0$ the series
is defined to be $0$.

For $k, m \ge 1$ it equals $P_k(q^m)/(1 - q^m)^k$, where $P_k$ is the $k$-th Eulerian polynomial.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition-Proposition of bi-brackets (Eulerian polynomials). -/
public noncomputable def eulerianQSeries (k m : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun e =>
    if 0 < e ∧ m ∣ e then ((e / m : ℕ) : ℚ) ^ (k - 1) / (k - 1).factorial else 0

/-- **Partial sums of bi-brackets.** For pairs $(k_1, d_1), \dots, (k_r, d_r)$ of natural numbers
and a bound $M \in \mathbb{N}$, the partial bi-bracket is the $q$-series
$$
\sum_{M > m_1 > \dots > m_r > 0} \, \prod_{j=1}^{r} \frac{m_j^{d_j}}{d_j!} E_{k_j}(m_j),
$$
where $E_k(m) = \sum_{n \ge 1} \frac{n^{k-1}}{(k-1)!} q^{mn}$ is the Eulerian $q$-series (with
$k - 1$ read as $0$ when $k = 0$). For $r = 0$ it is $1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition-Proposition of bi-brackets (defining sum truncated at `m₁ < M`). -/
public noncomputable def biBracketPartial : List (ℕ × ℕ) → ℕ → ℚ⟦X⟧
  | [], _ => 1
  | (k, d) :: kd, M => ∑ m ∈ Finset.Ioo 0 M,
      ((m : ℚ) ^ d / d.factorial) • (eulerianQSeries k m * biBracketPartial kd m)

/-- **Bi-brackets.** For integers $k_1, \dots, k_r \ge 1$ and $d_1, \dots, d_r \ge 0$, the
bi-bracket is the $q$-series
$$
g(k_1, \dots, k_r; d_1, \dots, d_r) =
\sum_{m_1 > \dots > m_r > 0} \, \sum_{n_1, \dots, n_r > 0} \, \prod_{j=1}^{r}
\frac{m_j^{d_j}}{d_j!} \frac{n_j^{k_j - 1}}{(k_j - 1)!} \, q^{m_1 n_1 + \dots + m_r n_r},
$$
and $g(\varnothing; \varnothing) = 1$. The summands with $m_1 > N$ have $q$-adic order greater
than $N$, so the coefficient of $q^N$ is that of the finite partial sum over $m_1 \le N$; this
is how the series is defined.

The same formula, with $k_j - 1$ read as $0$, defines a value when some $k_j = 0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition-Proposition of bi-brackets (after Bachmann). -/
public noncomputable def biBracket (kd : List (ℕ × ℕ)) : ℚ⟦X⟧ :=
  PowerSeries.mk fun N => coeff N (biBracketPartial kd (N + 1))

private theorem bz_factor_coeff_one (r n : ℕ) :
    coeff n ((X : ℚ⟦X⟧) ^ r * ((1 - X)⁻¹) ^ (r + 1)) = (n.choose r : ℚ) := by
  have hi := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧)) (by simp)
  have he : (PowerSeries.mk fun n => ((r + n).choose r : ℚ)) =
      ((1 - X : ℚ⟦X⟧)⁻¹) ^ (r + 1) := by
    calc
      _ = (PowerSeries.mk fun n => ((r + n).choose r : ℚ)) *
          ((1 - X) ^ (r + 1) * ((1 - X)⁻¹) ^ (r + 1)) := by
        rw [← mul_pow, hi, one_pow, mul_one]
      _ = _ := by rw [← mul_assoc, PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, one_mul]
  rw [← he, coeff_X_pow_mul']
  by_cases h : r ≤ n
  · simp [h, Nat.add_sub_of_le h]
  · simp [h, Nat.choose_eq_zero_of_lt (by omega : n < r)]

private theorem subst_inverse (m : ℕ) (hm : 0 < m) :
    subst (X ^ m : ℚ⟦X⟧) ((1 - X : ℚ⟦X⟧)⁻¹) = (1 - X ^ m)⁻¹ := by
  have hs := PowerSeries.HasSubst.X_pow (R := ℚ) hm.ne'
  have hi := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧)) (by simp)
  have he := congrArg (subst (X ^ m : ℚ⟦X⟧)) hi
  have hone : subst (X ^ m : ℚ⟦X⟧) (1 : ℚ⟦X⟧) = 1 := by
    rw [← coe_substAlgHom hs]
    exact map_one _
  rw [subst_mul hs, subst_sub hs, hone, subst_X hs] at he
  calc
    _ = (1 - (X ^ m : ℚ⟦X⟧))⁻¹ *
        ((1 - (X ^ m : ℚ⟦X⟧)) * subst (X ^ m : ℚ⟦X⟧) ((1 - (X : ℚ⟦X⟧))⁻¹)) := by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hm.ne']), one_mul]
    _ = _ := by rw [he, mul_one]

private theorem bz_factor_coeff (r m n : ℕ) (hm : 0 < m) :
    coeff n ((X ^ m : ℚ⟦X⟧) ^ r * ((1 - X ^ m)⁻¹) ^ (r + 1)) =
      if m ∣ n then ((n / m).choose r : ℚ) else 0 := by
  have hs := PowerSeries.HasSubst.X_pow (R := ℚ) hm.ne'
  have he : (X ^ m : ℚ⟦X⟧) ^ r * ((1 - X ^ m)⁻¹) ^ (r + 1) =
      subst (X ^ m : ℚ⟦X⟧) ((X : ℚ⟦X⟧) ^ r * ((1 - X)⁻¹) ^ (r + 1)) := by
    rw [subst_mul hs, subst_pow hs, subst_pow hs, subst_X hs, subst_inverse m hm]
  rw [he, coeff_subst_X_pow hm.ne', bz_factor_coeff_one]
  rfl

private theorem eulerian_bz_sum (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    eulerianQSeries (r + 1) m =
      ∑ j ∈ Finset.range (r + 1),
        ((r.stirlingSecond j : ℚ) * j.factorial / r.factorial) •
          ((X ^ m : ℚ⟦X⟧) ^ j * ((1 - X ^ m)⁻¹) ^ (j + 1)) := by
  ext n
  simp only [eulerianQSeries, coeff_mk, Nat.add_sub_cancel, map_sum, coeff_smul,
    bz_factor_coeff _ m n hm, smul_eq_mul]
  have he := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (n / m) r
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at he
  have hq := congrArg (fun x : ℕ => (x : ℚ) / r.factorial) he
  simp only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul] at hq
  by_cases hd : m ∣ n
  · simp only [hd, and_true, ite_true]
    by_cases hn : 0 < n
    · simp only [hn, ite_true]
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hq
    · have hn0 : n = 0 := by omega
      subst n
      simp only [Nat.zero_div, Nat.cast_zero, zero_pow (by omega : r ≠ 0)] at hq
      simp only [Nat.lt_irrefl, ite_false]
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hq
  · simp [hd]

private noncomputable def bzPartialSpan : Submodule ℚ (ℕ → ℚ⟦X⟧) :=
  Submodule.span ℚ {f | ∃ w : List ℕ, (∀ k ∈ w, 2 ≤ k) ∧
    f = qMZVPartial (w.map fun k => (k, Polynomial.X ^ (k - 1)))}

private theorem bz_prepend (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℚ⟦X⟧)
    (hf : f ∈ bzPartialSpan) :
    (fun M => ∑ m ∈ Finset.Ioo 0 M,
      (X ^ m : ℚ⟦X⟧) ^ (k - 1) * ((1 - X ^ m)⁻¹) ^ k * f m) ∈ bzPartialSpan := by
  change f ∈ Submodule.span ℚ _ at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨w, hw, rfl⟩
    have h : qMZVPartial ((k :: w).map fun k => (k, Polynomial.X ^ (k - 1))) ∈
        bzPartialSpan := Submodule.subset_span
      ⟨k :: w, List.forall_mem_cons.mpr ⟨hk, hw⟩, rfl⟩
    convert h using 1
    ext M
    simp [qMZVPartial_cons]
  · convert bzPartialSpan.zero_mem using 1
    ext M
    simp
  · intro f g _ _ hf hg
    convert bzPartialSpan.add_mem hf hg using 1
    ext M
    simp [mul_add, Finset.sum_add_distrib]
  · intro c f _ hf
    convert bzPartialSpan.smul_mem c hf using 1
    ext M
    simp [Finset.smul_sum]

open Polynomial in
private theorem bz_division (k : ℕ) (hk : 1 ≤ k) (Q : ℚ[X])
    (hdeg : Q.natDegree ≤ k) (h0 : Q.coeff 0 = 0) :
    ∃ R : ℚ[X],
      Q = Polynomial.C (Q.eval 1) * Polynomial.X ^ k + (Polynomial.X - Polynomial.C 1) * R ∧
      R.natDegree < k ∧ R.coeff 0 = 0 := by
  have hdvd : Polynomial.X - Polynomial.C 1 ∣ Q - Polynomial.C (Q.eval 1) * Polynomial.X ^ k := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot]
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [← hR]
    ring
  · by_cases hr : R = 0
    · simp only [hr, natDegree_zero]
      omega
    have hb : (Polynomial.C (Q.eval 1) * Polynomial.X ^ k).natDegree ≤ k := by
      simpa only [natDegree_X_pow] using natDegree_C_mul_le (Q.eval 1) (Polynomial.X ^ k)
    have hbound := natDegree_sub_le_of_le hdeg hb
    rw [hR, natDegree_mul (X_sub_C_ne_zero _) hr, natDegree_X_sub_C] at hbound
    omega
  · have he := congrArg (Polynomial.eval 0) hR
    rw [coeff_zero_eq_eval_zero] at h0 ⊢
    simpa [h0, zero_pow (by omega : k ≠ 0), sub_eq_zero, eq_comm] using he

private theorem bz_weight_split (k m : ℕ) (hm : 0 < m) (c : ℚ)
    (Q R : Polynomial ℚ)
    (hQ : Q = Polynomial.C c * Polynomial.X ^ k + (Polynomial.X - Polynomial.C 1) * R) :
    Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ (k + 1) =
      c • ((X ^ m : ℚ⟦X⟧) ^ k * ((1 - X ^ m)⁻¹) ^ (k + 1)) -
        Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k := by
  have hInv := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ m) (by simp [hm.ne'])
  have hc : (X ^ m - 1 : ℚ⟦X⟧) * (1 - X ^ m)⁻¹ = -1 := by
    rw [← neg_sub, neg_mul, hInv]
  rw [hQ, map_add, map_mul, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_C,
    map_pow, Polynomial.aeval_X, map_one, add_mul, Algebra.smul_def]
  linear_combination (Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k) * hc

private theorem bz_general_prepend (k : ℕ) (hk : 0 < k) (Q : Polynomial ℚ)
    (hdeg : Q.natDegree < k) (h0 : Q.coeff 0 = 0) (f : ℕ → ℚ⟦X⟧)
    (hf : f ∈ bzPartialSpan) :
    (fun M => ∑ m ∈ Finset.Ioo 0 M,
      Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ k * f m) ∈ bzPartialSpan := by
  induction k generalizing Q with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · have he : Q = 0 := by
        rw [Polynomial.eq_C_of_natDegree_le_zero (by omega : Q.natDegree ≤ 0),
          h0, map_zero]
      subst Q
      convert bzPartialSpan.zero_mem using 1
      ext M
      simp
    obtain ⟨R, hQ, hR, hR0⟩ := bz_division k (by omega) Q (by omega) h0
    have he : (fun M => ∑ m ∈ Finset.Ioo 0 M,
        Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ (k + 1) * f m) =
        Q.eval 1 • (fun M => ∑ m ∈ Finset.Ioo 0 M,
          (X ^ m : ℚ⟦X⟧) ^ k * ((1 - X ^ m)⁻¹) ^ (k + 1) * f m) -
        (fun M => ∑ m ∈ Finset.Ioo 0 M,
          Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k * f m) := by
      funext M
      simp only [Pi.sub_apply, Pi.smul_apply]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      rw [bz_weight_split k m (Finset.mem_Ioo.mp hm).1 (Q.eval 1) Q R hQ,
        sub_mul, smul_mul_assoc]
    rw [he]
    exact bzPartialSpan.sub_mem
      (bzPartialSpan.smul_mem (Q.eval 1) (by simpa using bz_prepend (k + 1) (by omega) f hf))
      (ih (by omega) R hR hR0)

private theorem bz_partial_mem (w : List (ℕ × Polynomial ℚ))
    (hw : ∀ p ∈ w, 0 < p.1 ∧ p.2.natDegree < p.1 ∧ p.2.coeff 0 = 0) :
    qMZVPartial w ∈ bzPartialSpan := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | cons p w ih =>
    have hp := hw p (List.mem_cons_self ..)
    have ht := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    exact bz_general_prepend p.1 hp.1 p.2 hp.2.1 hp.2.2 _ ht

private theorem circ_eq_span_bz :
    qMZVSpaceCirc 1 = Submodule.span ℚ {f | ∃ k : List ℕ,
      (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = bzQMZV k} := by
  let S := Submodule.span ℚ {f | ∃ k : List ℕ,
    (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = bzQMZV k}
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hm := bz_partial_mem w hw
    change qMZVPartial w ∈ Submodule.span ℚ _ at hm
    have hd : qMZV w = PowerSeries.mk (fun N => coeff N (qMZVPartial w (N + 1))) := by
      ext N
      rw [coeff_qMZV_eq_coeff_partial w
        (fun p hp => (hw p (List.mem_of_mem_head? hp)).2.2) (Nat.lt_succ_self N)]
      simp
    rw [hd]
    change (PowerSeries.mk fun N => coeff N (qMZVPartial w (N + 1))) ∈ S
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨v, hv, rfl⟩
      have h : bzQMZV v ∈ S := Submodule.subset_span ⟨v, hv, rfl⟩
      convert h using 1
      ext N
      rw [coeff_bzQMZV_eq_coeff_partial v
        (fun k hk => hv k (List.mem_of_mem_head? hk)) (Nat.lt_succ_self N)]
      simp
    · convert S.zero_mem using 1
      ext N
      simp
    · intro f g _ _ hf hg
      convert S.add_mem hf hg using 1
      ext N
      simp
    · intro c f _ hf
      convert S.smul_mem c hf using 1
      ext N
      simp
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    apply qMZV_mem_qMZVSpaceCirc
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have h := hw k hk
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Polynomial.natDegree_X_pow]
      omega
    · simp [Polynomial.coeff_X_pow, show 0 ≠ k - 1 by omega]

private noncomputable def bracketPartialSpan : Submodule ℚ (ℕ → ℚ⟦X⟧) :=
  Submodule.span ℚ {f | ∃ w : List ℕ, (∀ k ∈ w, 2 ≤ k) ∧
    f = biBracketPartial (w.map fun k => (k, 0))}

private theorem eulerian_bz_sum_all (r : ℕ) (hr : 0 < r) :
    eulerianQSeries (r + 1) =
      ∑ j ∈ Finset.range (r + 1),
        ((r.stirlingSecond j : ℚ) * j.factorial / r.factorial) •
          (fun m => (X ^ m : ℚ⟦X⟧) ^ j * ((1 - X ^ m)⁻¹) ^ (j + 1)) := by
  funext m
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases hm : 0 < m
  · exact eulerian_bz_sum r m hr hm
  · have hm0 : m = 0 := by omega
    subst m
    ext n
    simp [eulerianQSeries]
    omega

private noncomputable def eulerianLetterSpan : Submodule ℚ (ℕ → ℚ⟦X⟧) :=
  Submodule.span ℚ {f | ∃ k : ℕ, 2 ≤ k ∧ f = eulerianQSeries k}

private theorem bz_letter_mem (r : ℕ) (hr : 0 < r) :
    (fun m => (X ^ m : ℚ⟦X⟧) ^ r * ((1 - X ^ m)⁻¹) ^ (r + 1)) ∈
      eulerianLetterSpan := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have he := eulerian_bz_sum_all r hr
    rw [Finset.sum_range_succ] at he
    have hc : (r.stirlingSecond r : ℚ) * r.factorial / r.factorial = 1 := by
      rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
      exact div_self (by exact_mod_cast Nat.factorial_ne_zero r)
    rw [hc, one_smul] at he
    have hE : eulerianQSeries (r + 1) ∈ eulerianLetterSpan :=
      Submodule.subset_span ⟨r + 1, by omega, rfl⟩
    have hsmall : (∑ j ∈ Finset.range r,
        ((r.stirlingSecond j : ℚ) * j.factorial / r.factorial) •
          (fun m => (X ^ m : ℚ⟦X⟧) ^ j * ((1 - X ^ m)⁻¹) ^ (j + 1))) ∈
        eulerianLetterSpan := by
      apply Submodule.sum_mem
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        have hzero : r.stirlingSecond 0 = 0 := by
          cases r with
          | zero => omega
          | succ r => exact Nat.stirlingSecond_succ_zero r
        simp only [hzero, Nat.cast_zero, zero_mul, zero_div, zero_smul]
        exact eulerianLetterSpan.zero_mem
      · exact eulerianLetterSpan.smul_mem _ (ih j (Finset.mem_range.mp hj) (by omega))
    rw [he] at hE
    exact (eulerianLetterSpan.add_mem_iff_right hsmall).mp hE

private theorem bracket_prepend (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℚ⟦X⟧)
    (hf : f ∈ bracketPartialSpan) :
    (fun M => ∑ m ∈ Finset.Ioo 0 M, eulerianQSeries k m * f m) ∈ bracketPartialSpan := by
  change f ∈ Submodule.span ℚ _ at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨w, hw, rfl⟩
    have h : biBracketPartial ((k :: w).map fun k => (k, 0)) ∈ bracketPartialSpan :=
      Submodule.subset_span ⟨k :: w, List.forall_mem_cons.mpr ⟨hk, hw⟩, rfl⟩
    convert h using 1
    ext M
    simp [biBracketPartial]
  · convert bracketPartialSpan.zero_mem using 1
    ext M
    simp
  · intro f g _ _ hf hg
    convert bracketPartialSpan.add_mem hf hg using 1
    ext M
    simp [mul_add, Finset.sum_add_distrib]
  · intro c f _ hf
    convert bracketPartialSpan.smul_mem c hf using 1
    ext M
    simp [Finset.smul_sum]

private theorem prepend_span (S : Submodule ℚ (ℕ → ℚ⟦X⟧))
    (A : Set (ℕ → ℚ⟦X⟧)) (f a : ℕ → ℚ⟦X⟧)
    (ha : a ∈ Submodule.span ℚ A)
    (hA : ∀ b ∈ A, (fun M => ∑ m ∈ Finset.Ioo 0 M, b m * f m) ∈ S) :
    (fun M => ∑ m ∈ Finset.Ioo 0 M, a m * f m) ∈ S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · exact hA
  · convert S.zero_mem using 1
    ext M
    simp
  · intro a b _ _ ha hb
    convert S.add_mem ha hb using 1
    ext M
    simp [add_mul, Finset.sum_add_distrib]
  · intro c a _ ha
    convert S.smul_mem c ha using 1
    ext M
    simp [Finset.smul_sum]

private theorem bz_partial_mem_bracket (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) :
    qMZVPartial (w.map fun k => (k, Polynomial.X ^ (k - 1))) ∈ bracketPartialSpan := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | cons k w ih =>
    have hk := hw k (List.mem_cons_self ..)
    have ht := ih (fun k hk => hw k (List.mem_cons_of_mem _ hk))
    change (fun M => ∑ m ∈ Finset.Ioo 0 M,
      Polynomial.aeval (X ^ m : ℚ⟦X⟧) (Polynomial.X ^ (k - 1)) *
        ((1 - X ^ m)⁻¹) ^ k * qMZVPartial (w.map fun k => (k, Polynomial.X ^ (k - 1))) m) ∈ _
    simp only [map_pow, Polynomial.aeval_X]
    have he : k - 1 + 1 = k := by omega
    have hletter := bz_letter_mem (k - 1) (by omega)
    rw [he] at hletter
    apply prepend_span _ _ _ _ hletter
    rintro _ ⟨j, hj, rfl⟩
    exact bracket_prepend j hj _ ht

private theorem bracket_partial_mem_bz (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) :
    biBracketPartial (w.map fun k => (k, 0)) ∈ bzPartialSpan := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | cons k w ih =>
    have hk := hw k (List.mem_cons_self ..)
    have ht := ih (fun k hk => hw k (List.mem_cons_of_mem _ hk))
    change (fun M : ℕ => ∑ m ∈ Finset.Ioo 0 M,
      ((m : ℚ) ^ 0 / Nat.factorial 0) • (eulerianQSeries k m *
        biBracketPartial (w.map fun k => (k, 0)) m)) ∈ _
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    have he : k - 1 + 1 = k := by omega
    have hletter := eulerian_bz_sum_all (k - 1) (by omega)
    rw [he] at hletter
    rw [hletter]
    have hsum : (fun M => ∑ m ∈ Finset.Ioo 0 M,
        (∑ j ∈ Finset.range k, (( (k - 1).stirlingSecond j : ℚ) * j.factorial / (k - 1).factorial) •
          (fun m => (X ^ m : ℚ⟦X⟧) ^ j * ((1 - X ^ m)⁻¹) ^ (j + 1))) m *
          biBracketPartial (w.map fun k => (k, 0)) m) =
        ∑ j ∈ Finset.range k, (( (k - 1).stirlingSecond j : ℚ) * j.factorial / (k - 1).factorial) •
          (fun M => ∑ m ∈ Finset.Ioo 0 M,
            (X ^ m : ℚ⟦X⟧) ^ j * ((1 - X ^ m)⁻¹) ^ (j + 1) *
              biBracketPartial (w.map fun k => (k, 0)) m) := by
      funext M
      simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, smul_mul_assoc]
      rw [Finset.sum_comm]
      simp [Finset.smul_sum]
    rw [hsum]
    apply Submodule.sum_mem
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      have hz : (k - 1).stirlingSecond 0 = 0 := by
        have hpos : 0 < k - 1 := by omega
        cases h : k - 1 with
        | zero => omega
        | succ r => exact Nat.stirlingSecond_succ_zero r
      simp only [hz, Nat.cast_zero, zero_mul, zero_div, zero_smul]
      exact bzPartialSpan.zero_mem
    · exact bzPartialSpan.smul_mem _ (by simpa using bz_prepend (j + 1) (by omega) _ ht)

private theorem circ_eq_span_bracket :
    qMZVSpaceCirc 1 = Submodule.span ℚ {f | ∃ k : List ℕ,
      (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = biBracket (k.map fun kᵢ => (kᵢ, 0))} := by
  rw [circ_eq_span_bz]
  let B := Submodule.span ℚ {f | ∃ k : List ℕ,
    (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = bzQMZV k}
  let G := Submodule.span ℚ {f | ∃ k : List ℕ,
    (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = biBracket (k.map fun kᵢ => (kᵢ, 0))}
  change B = G
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hm := bz_partial_mem_bracket w hw
    change qMZVPartial (w.map fun k => (k, Polynomial.X ^ (k - 1))) ∈
      Submodule.span ℚ _ at hm
    have hd : bzQMZV w = PowerSeries.mk (fun N => coeff N
        (qMZVPartial (w.map fun k => (k, Polynomial.X ^ (k - 1))) (N + 1))) := by
      ext N
      rw [coeff_bzQMZV_eq_coeff_partial w
        (fun k hk => hw k (List.mem_of_mem_head? hk)) (Nat.lt_succ_self N)]
      simp
    rw [hd]
    change (PowerSeries.mk fun N => coeff N
      (qMZVPartial (w.map fun k => (k, Polynomial.X ^ (k - 1))) (N + 1))) ∈ G
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨v, hv, rfl⟩
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    · convert G.zero_mem using 1
      ext N
      simp
    · intro f g _ _ hf hg
      convert G.add_mem hf hg using 1
      ext N
      simp
    · intro c f _ hf
      convert G.smul_mem c hf using 1
      ext N
      simp
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hm := bracket_partial_mem_bz w hw
    change biBracketPartial (w.map fun k => (k, 0)) ∈ Submodule.span ℚ _ at hm
    unfold biBracket
    change (PowerSeries.mk fun N => coeff N (biBracketPartial (w.map fun k => (k, 0)) (N + 1))) ∈ B
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨v, hv, rfl⟩
      have h : bzQMZV v ∈ B := Submodule.subset_span ⟨v, hv, rfl⟩
      convert h using 1
      ext N
      rw [coeff_bzQMZV_eq_coeff_partial v
        (fun k hk => hv k (List.mem_of_mem_head? hk)) (Nat.lt_succ_self N)]
      simp
    · convert B.zero_mem using 1
      ext N
      simp
    · intro f g _ _ hf hg
      convert B.add_mem hf hg using 1
      ext N
      simp
    · intro c f _ hf
      convert B.smul_mem c hf using 1
      ext N
      simp
/-- **Brackets, Okounkov qMZVs and Bradley–Zhao qMZVs span $\mathcal{Z}^\circ_{q,1}$.** For an
index $k = (k_1, \dots, k_r)$ of natural numbers let $g(k) = g(k_1, \dots, k_r; 0, \dots, 0)$ be
the bracket, that is, the bi-bracket with all $d_j = 0$, and let $\zeta_q^{\mathrm{Oko}}(k)$ and
$\zeta_q^{BZ}(k)$ be the Okounkov and Bradley–Zhao qMZVs. Then the space
$\mathcal{Z}^\circ_{q,1}$ equals the $\mathbb{Q}$-linear span of the brackets $g(k)$, equals the
$\mathbb{Q}$-linear span of the Okounkov qMZVs $\zeta_q^{\mathrm{Oko}}(k)$, and equals the
$\mathbb{Q}$-linear span of the Bradley–Zhao qMZVs $\zeta_q^{BZ}(k)$, where in each case $k$ runs
over all indices of length $r \ge 0$ with every $k_i \ge 2$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 16 (`integers-2024-A6-prop-16`). -/
public theorem qMZVSpaceCirc_one_eq_span_bracket_okounkov_bz :
    qMZVSpaceCirc 1 = Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = biBracket (k.map fun kᵢ => (kᵢ, 0))} ∧
      qMZVSpaceCirc 1 = Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = okounkovQMZV k} ∧
      qMZVSpaceCirc 1 = Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = bzQMZV k}
    := by
  exact ⟨circ_eq_span_bracket, qMZVSpaceCirc_one_eq_span_okounkovQMZV, circ_eq_span_bz⟩


end

end MetaMathlibExt
