/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.GallagerExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Non-central chi-square matching of a centered Gaussian quadratic form

Let $Q=X^\top A X$, where $X$ is a centered Gaussian vector, $A$ is positive semidefinite, and $Q$
has positive variance. Then $Q$ has the law of $\sum_i\lambda_i Z_i^2$ for independent standard
normal $Z_i$ and nonnegative weights $\lambda_i$, at least one positive. The Liu–Tang–Zhang method
seeks to match the skewness and kurtosis of $Q$ using a shifted and scaled noncentral chi-square.
This module proves Littlewood's inequality for the power sums $S_k=\sum_i\lambda_i^k$ and uses it to
rule out a solution of the two matching equations with positive noncentrality.

## Main results

- `littlewood_sum_rpow`: for real weights $\lambda_i \ge 0$ and $0 < a < b < c$,
  $S_b^{c-a} \le S_a^{c-b} S_c^{b-a}$, with equality exactly when all nonzero $\lambda_i$ are
  equal.
- `exists_ltz_solution_iff`: for real $u, v > 0$, the equations
  $(d + 3\delta)/(d + 2\delta)^{3/2} = u$ and $(d + 4\delta)/(d + 2\delta)^2 = v$ have a solution
  with $d + 2\delta > 0$ and $\delta > 0$ exactly when $v < u^2$.
- `not_exists_ltz_solution_of_weights`: for real weights $\lambda_i \ge 0$, not all zero, these
  equations with $u = S_3/S_2^{3/2}$ and $v = S_4/S_2^2$ have no such solution.

## Notes

The cumulants of $\chi^2_d(\delta)$ are $2^{k-1}(k-1)!\,(d + k\delta)$, so its skewness and excess
kurtosis are $\sqrt8\,(d + 3\delta)/(d + 2\delta)^{3/2}$ and $12\,(d + 4\delta)/(d + 2\delta)^2$.
Those of $Q$, whose cumulants are $2^{k-1}(k-1)!\,S_k$, are $\sqrt8\,S_3/S_2^{3/2}$ and
$12\,S_4/S_2^2$. Matching both is the pair of equations of `exists_ltz_solution_iff` with
$u = S_3/S_2^{3/2}$ and $v = S_4/S_2^2$, and $v < u^2$ is the source's condition
$S_3^2 > S_2 S_4$ for a centered form. These cumulant formulas are not proved here, so the
matching statements are written as these equations.

With $r = \sqrt{d + 2\delta}$ the equations say $v r^2 - 2ur + 1 = 0$ and $\delta = r^2 (ur - 1)$,
and $u^2 - v = (ur - 1)^2 / r^2$. The degrees of freedom $d = r^2 (3 - 2ur)$ need not be
positive: for $u = 1$ and $v = 1/2$ the only solution with $\delta > 0$ has $r = 2 + \sqrt2$, so
$d = -22 - 16\sqrt2$ and $\delta = 14 + 10\sqrt2$. Such $u$ and $v$ are not the ratios of a
Gaussian quadratic form $Q = X^\top A X$, $X \sim \mathcal N(\mu, \Sigma)$, $A$ positive
semidefinite, $Q$ not almost surely constant: there $u = t_3/t_2^{3/2}$ and $v = t_4/t_2^2$ for
$t_k = \operatorname{tr}((A\Sigma)^k) + k\,\mu^\top(A\Sigma)^{k-1}A\mu$, the $k$-th cumulant of $Q$
divided by $2^{k-1}(k-1)!$, which is $\sum_j \nu_j^k (1 + k\beta_j)$ for $k \ge 2$ with some
$\nu_j > 0$ and $\beta_j \ge 0$. The Cauchy–Schwarz inequality and
$8(1 + 3\beta)^2 < 9(1 + 2\beta)(1 + 4\beta)$ give $t_3^2 < \frac98 t_2 t_4$, that is
$v > \frac89 u^2$, and for $\frac89 u^2 < v < u^2$ the solution has $d > 0$.

Littlewood's inequality follows from Hölder's inequality in its geometric-mean form
(`MathlibExt.InformationTheory.GallagerExponent.sum_rpow_mul_rpow_le`), applied to $\lambda_i^a$
and $\lambda_i^c$ with weight $k = (c - b)/(c - a)$, and its equality case from the equality case
of the two-term weighted arithmetic–geometric mean inequality, term by term. The source states
equality exactly when all $\lambda_i$ are equal, which fails when some $\lambda_i$ are zero: for
$\lambda = (1, 0)$ every $S_x$ is $1$ and equality holds.

Not stated here: the law and cumulants of $Q$, that the method then matches the skewness alone
(the Hall–Buckley–Eagleson approximation), and the moment-ratio gamma approximation.

## References

- H. Zhang, J. Shen and Z. Wu, "A fast and accurate approximation to the distributions of
  quadratic forms of Gaussian variables", Journal of Computational and Graphical Statistics
  31(1) (2022), 304–311, doi:10.1080/10618600.2021.2000423 (not read); numbering of the
  preprint "An efficient and accurate approximation to the distributions of quadratic forms of
  Gaussian variables", arXiv:2005.00905v2 (the version read): eq. (4) (p. 4), Section 2.3 and
  Lemma 2.2 (pp. 7–8).
- H. Liu, Y. Tang and H. H. Zhang, "A new chi-square approximation to the distribution of
  non-negative definite quadratic forms in non-central normal variables", Computational
  Statistics & Data Analysis 53(4) (2009), 853–856 (not read).
- G. H. Hardy, J. E. Littlewood and G. Pólya, Inequalities, Cambridge University Press (1934)
  (not read).
-/

@[expose] public section

namespace MathlibExt.Probability.Distributions.NoncentralChiSquareMatching

open Finset

/-- For $D \ge 0$, $D^{3/2} = (\sqrt D)^3$. -/
private theorem rpow_three_halves {D : ℝ} (hD : 0 ≤ D) :
    D ^ ((3 : ℝ) / 2) = Real.sqrt D ^ 3 := by
  conv_lhs => rw [← Real.sq_sqrt hD]
  rw [← Real.rpow_natCast (Real.sqrt D) 2, ← Real.rpow_mul (Real.sqrt_nonneg D)]
  norm_num

/-- Two-point weighted AM–GM with equality: for $0 < k < 1$ and $p, q \ge 0$, if
$p^k q^{1-k} = k p + (1 - k) q$ then $p = q$. -/
private theorem eq_of_geom_mean_eq_arith_mean2 {k p q : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ^ k * q ^ (1 - k) = k * p + (1 - k) * q) : p = q := by
  have key := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' (Finset.univ : Finset (Fin 2))
    ![k, 1 - k] ![p, q] (by intro i _; fin_cases i <;> simp [hk0, hk1])
    (by simp [Fin.sum_univ_two]) (by intro i _; fin_cases i <;> simp [hp, hq])).1
    (by simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h)
  have h0 := key 0 (Finset.mem_univ _)
  have h1 := key 1 (Finset.mem_univ _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  linarith

/-- **Littlewood's inequality for power sums.** Let $\lambda_i$ be nonnegative real numbers, for
$i$ in a finite set, let $S_x = \sum_i \lambda_i^x$ for real $x > 0$, and let $0 < a < b < c$ be
real. Then $S_b^{c-a} \le S_a^{c-b} S_c^{b-a}$, and equality holds if and only if all nonzero
$\lambda_i$ are equal.

Source: Zhang, Shen and Wu (2022), Lemma 2.2 (pp. 7–8 of arXiv:2005.00905v2), which they credit to
Hardy, Littlewood and Pólya (1934), p. 28, Th. 18, and prove from Hölder's inequality; there
equality is stated to hold if and only if all $\lambda_i$ are equal, which fails when some
$\lambda_i$ are zero. The equality case for the nonzero $\lambda_i$ is proved here. -/
theorem littlewood_sum_rpow {ι : Type*} (s : Finset ι) {lam : ι → ℝ}
    (hlam : ∀ i ∈ s, 0 ≤ lam i) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (∑ i ∈ s, lam i ^ b) ^ (c - a) ≤
        (∑ i ∈ s, lam i ^ a) ^ (c - b) * (∑ i ∈ s, lam i ^ c) ^ (b - a) ∧
      ((∑ i ∈ s, lam i ^ b) ^ (c - a) =
          (∑ i ∈ s, lam i ^ a) ^ (c - b) * (∑ i ∈ s, lam i ^ c) ^ (b - a) ↔
        ∀ i ∈ s, ∀ j ∈ s, lam i ≠ 0 → lam j ≠ 0 → lam i = lam j) := by
  -- `b = k a + (1 - k) c` with `k = (c - b) / (c - a)`.
  set k : ℝ := (c - b) / (c - a) with hk_def
  have hca : 0 < c - a := by linarith
  have hk0 : 0 < k := div_pos (by linarith) hca
  have hk1 : k < 1 := (div_lt_one hca).2 (by linarith)
  have hb_eq : a * k + c * (1 - k) = b := by
    rw [hk_def]
    field_simp
    ring
  have hkca : k * (c - a) = c - b := by rw [hk_def]; field_simp
  have hk1ca : (1 - k) * (c - a) = b - a := by rw [hk_def]; field_simp; ring
  -- Termwise, `λ^b = (λ^a)^k (λ^c)^(1-k)`.
  have hterm : ∀ i ∈ s, lam i ^ b = (lam i ^ a) ^ k * (lam i ^ c) ^ (1 - k) := by
    intro i hi
    rw [← Real.rpow_mul (hlam i hi), ← Real.rpow_mul (hlam i hi),
      ← Real.rpow_add' (hlam i hi) (by rw [hb_eq]; linarith), hb_eq]
  set Sa := ∑ i ∈ s, lam i ^ a with hSa
  set Sb := ∑ i ∈ s, lam i ^ b with hSb
  set Sc := ∑ i ∈ s, lam i ^ c with hSc
  have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hlam i hi) _
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hlam i hi) _
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hlam i hi) _
  -- Hölder: `S_b ≤ S_a^k S_c^(1-k)`.
  have hholder : Sb ≤ Sa ^ k * Sc ^ (1 - k) := by
    have h := MathlibExt.InformationTheory.GallagerExponent.sum_rpow_mul_rpow_le s
      (X := fun i => lam i ^ a) (Y := fun i => lam i ^ c)
      (fun i hi => Real.rpow_nonneg (hlam i hi) _) (fun i hi => Real.rpow_nonneg (hlam i hi) _)
      hk0 hk1
    rw [hSb, Finset.sum_congr rfl hterm]
    exact h
  have hM : (Sa ^ k * Sc ^ (1 - k)) ^ (c - a) = Sa ^ (c - b) * Sc ^ (b - a) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hSa0 _) (Real.rpow_nonneg hSc0 _),
      ← Real.rpow_mul hSa0, ← Real.rpow_mul hSc0, hkca, hk1ca]
  have hMnn : 0 ≤ Sa ^ k * Sc ^ (1 - k) :=
    mul_nonneg (Real.rpow_nonneg hSa0 _) (Real.rpow_nonneg hSc0 _)
  refine ⟨?_, ?_⟩
  · rw [← hM]
    exact Real.rpow_le_rpow hSb0 hholder hca.le
  constructor
  · -- Equality forces the nonzero weights to be equal.
    intro heq
    by_cases hall : ∀ i ∈ s, lam i = 0
    · intro i hi j _ hi0
      exact absurd (hall i hi) hi0
    push Not at hall
    obtain ⟨i₀, hi₀, hi₀0⟩ := hall
    have hpos₀ : 0 < lam i₀ := lt_of_le_of_ne (hlam i₀ hi₀) (Ne.symm hi₀0)
    have hSapos : 0 < Sa := lt_of_lt_of_le (Real.rpow_pos_of_pos hpos₀ a)
      (Finset.single_le_sum (f := fun i => lam i ^ a)
        (fun i hi => Real.rpow_nonneg (hlam i hi) _) hi₀)
    have hScpos : 0 < Sc := lt_of_lt_of_le (Real.rpow_pos_of_pos hpos₀ c)
      (Finset.single_le_sum (f := fun i => lam i ^ c)
        (fun i hi => Real.rpow_nonneg (hlam i hi) _) hi₀)
    -- `S_b = S_a^k S_c^(1-k)`.
    have hSbM : Sb = Sa ^ k * Sc ^ (1 - k) := by
      rw [← hM] at heq
      have := congrArg (fun x => x ^ (1 / (c - a))) heq
      rwa [← Real.rpow_mul hSb0, ← Real.rpow_mul hMnn, mul_one_div_cancel hca.ne',
        Real.rpow_one, Real.rpow_one] at this
    set M := Sa ^ k * Sc ^ (1 - k) with hM_def
    have hMpos : 0 < M := mul_pos (Real.rpow_pos_of_pos hSapos _) (Real.rpow_pos_of_pos hScpos _)
    -- Normalized weights `p i = λ^a / S_a`, `q i = λ^c / S_c`.
    set p : ι → ℝ := fun i => lam i ^ a / Sa with hp_def
    set q : ι → ℝ := fun i => lam i ^ c / Sc with hq_def
    have hp0 : ∀ i ∈ s, 0 ≤ p i := fun i hi => div_nonneg (Real.rpow_nonneg (hlam i hi) _) hSa0
    have hq0 : ∀ i ∈ s, 0 ≤ q i := fun i hi => div_nonneg (Real.rpow_nonneg (hlam i hi) _) hSc0
    have hgeom : ∀ i ∈ s, p i ^ k * q i ^ (1 - k) = lam i ^ b / M := by
      intro i hi
      rw [hp_def, hq_def]
      simp only
      rw [Real.div_rpow (Real.rpow_nonneg (hlam i hi) _) hSa0,
        Real.div_rpow (Real.rpow_nonneg (hlam i hi) _) hSc0, hterm i hi, hM_def]
      field_simp
    have hamgm : ∀ i ∈ s, p i ^ k * q i ^ (1 - k) ≤ k * p i + (1 - k) * q i := fun i hi =>
      Real.geom_mean_le_arith_mean2_weighted hk0.le (by linarith) (hp0 i hi) (hq0 i hi)
        (by ring)
    have hsum_geom : ∑ i ∈ s, p i ^ k * q i ^ (1 - k) = 1 := by
      rw [Finset.sum_congr rfl hgeom, ← Finset.sum_div, ← hSb, hSbM, div_self hMpos.ne']
    have hsum_arith : ∑ i ∈ s, (k * p i + (1 - k) * q i) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_def, hq_def]
      simp only
      rw [← Finset.sum_div, ← Finset.sum_div, ← hSa, ← hSc, div_self hSapos.ne',
        div_self hScpos.ne']
      ring
    have hgap : ∀ i ∈ s, k * p i + (1 - k) * q i - p i ^ k * q i ^ (1 - k) = 0 := by
      have hnn : ∀ i ∈ s, 0 ≤ k * p i + (1 - k) * q i - p i ^ k * q i ^ (1 - k) :=
        fun i hi => sub_nonneg.2 (hamgm i hi)
      have hzero : ∑ i ∈ s, (k * p i + (1 - k) * q i - p i ^ k * q i ^ (1 - k)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_arith, hsum_geom, sub_self]
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero
    have hpq : ∀ i ∈ s, p i = q i := fun i hi =>
      eq_of_geom_mean_eq_arith_mean2 hk0 hk1 (hp0 i hi) (hq0 i hi)
        (by linarith [hgap i hi])
    -- A nonzero weight is `(S_c / S_a)^(1/(c-a))`.
    have hval : ∀ i ∈ s, lam i ≠ 0 → lam i = (Sc / Sa) ^ (1 / (c - a)) := by
      intro i hi hi0
      have hpos : 0 < lam i := lt_of_le_of_ne (hlam i hi) (Ne.symm hi0)
      have h1 : lam i ^ (c - a) = Sc / Sa := by
        have := hpq i hi
        rw [hp_def, hq_def] at this
        simp only at this
        rw [Real.rpow_sub hpos]
        field_simp at this ⊢
        linarith
      rw [← h1, ← Real.rpow_mul hpos.le, mul_one_div_cancel hca.ne', Real.rpow_one]
    intro i hi j hj hi0 hj0
    rw [hval i hi hi0, hval j hj hj0]
  · -- Equal nonzero weights give equality.
    intro hconst
    by_cases hall : ∀ i ∈ s, lam i = 0
    · have hz : ∀ x : ℝ, 0 < x → ∑ i ∈ s, lam i ^ x = 0 := fun x hx =>
        Finset.sum_eq_zero fun i hi => by rw [hall i hi, Real.zero_rpow hx.ne']
      rw [hSb, hSa, hSc, hz b (by linarith), hz a ha, hz c (by linarith),
        Real.zero_rpow hca.ne', Real.zero_rpow (by linarith : c - b ≠ 0), zero_mul]
    push Not at hall
    obtain ⟨i₀, hi₀, hi₀0⟩ := hall
    set t := lam i₀ with ht_def
    have htpos : 0 < t := lt_of_le_of_ne (hlam i₀ hi₀) (Ne.symm hi₀0)
    set m : ℝ := ((s.filter fun i => lam i ≠ 0).card : ℝ) with hm_def
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hS : ∀ x : ℝ, 0 < x → ∑ i ∈ s, lam i ^ x = m * t ^ x := by
      intro x hx
      rw [← Finset.sum_filter_of_ne (p := fun i => lam i ≠ 0)
        (fun i _ h h0 => h (by rw [h0, Real.zero_rpow hx.ne']))]
      rw [Finset.sum_congr rfl (g := fun _ => t ^ x), Finset.sum_const, nsmul_eq_mul, hm_def]
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hconst i hi.1 i₀ hi₀ hi.2 hi₀0]
    rw [hSb, hSa, hSc, hS b (by linarith), hS a ha, hS c (by linarith),
      Real.mul_rpow hm0 (Real.rpow_nonneg htpos.le _),
      Real.mul_rpow hm0 (Real.rpow_nonneg htpos.le _),
      Real.mul_rpow hm0 (Real.rpow_nonneg htpos.le _), ← Real.rpow_mul htpos.le,
      ← Real.rpow_mul htpos.le, ← Real.rpow_mul htpos.le]
    have hm_eq : m ^ (c - a) = m ^ (c - b) * m ^ (b - a) := by
      rcases hm0.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow hca.ne', Real.zero_rpow (by linarith : c - b ≠ 0), zero_mul]
      · rw [← Real.rpow_add h]; ring_nf
    have ht_eq : t ^ (b * (c - a)) = t ^ (a * (c - b)) * t ^ (c * (b - a)) := by
      rw [← Real.rpow_add htpos]; ring_nf
    rw [hm_eq, ht_eq]
    ring

/-- **Solutions of the skewness and kurtosis matching equations.** For real $u > 0$ and $v > 0$,
there are real $d$ and $\delta$ with $d + 2\delta > 0$, $\delta > 0$,
$(d + 3\delta)/(d + 2\delta)^{3/2} = u$ and $(d + 4\delta)/(d + 2\delta)^2 = v$ if and only if
$v < u^2$.

Source: Zhang, Shen and Wu (2022), Section 2.3 (p. 7 of arXiv:2005.00905v2), which credits to
Liu, Tang and Zhang (2009) the condition $c_3^2 > c_4 c_2$ as necessary and sufficient for the
skewness and kurtosis matching to have a solution $(d, \delta)$. There
$c_k = \operatorname{tr}((A\Sigma)^k) + k\,\mu^\top (A\Sigma)^{k-1} A \mu$ for $Q = X^\top A X$
with $X \sim \mathcal N(\mu, \Sigma)$, the $k$-th cumulant of $Q$ divided by $2^{k-1}(k-1)!$: the
source's eq. (4) (p. 4) writes $c_k$ for the cumulant itself, but only with these $c_k$ does the
condition become the source's form of it for centered variables. With $u = c_3/c_2^{3/2}$ and
$v = c_4/c_2^2$ the condition reads $v < u^2$. This form of the equations, with
$d + 2\delta > 0$ and $\delta > 0$, and its proof are given here. -/
theorem exists_ltz_solution_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∃ d δ : ℝ, 0 < d + 2 * δ ∧ 0 < δ ∧
        (d + 3 * δ) / (d + 2 * δ) ^ ((3 : ℝ) / 2) = u ∧ (d + 4 * δ) / (d + 2 * δ) ^ 2 = v) ↔
      v < u ^ 2 := by
  constructor
  · rintro ⟨d, δ, hD, hδ, h3, h4⟩
    set D := d + 2 * δ with hD_def
    set r := Real.sqrt D with hr_def
    have hr : 0 < r := Real.sqrt_pos.2 hD
    have hDr : D = r ^ 2 := (Real.sq_sqrt hD.le).symm
    rw [rpow_three_halves hD.le, ← hr_def] at h3
    rw [hDr] at h4
    have h3' : d + 3 * δ = u * r ^ 3 := by
      field_simp at h3
      linarith
    have h4' : d + 4 * δ = v * r ^ 4 := by
      have : (r ^ 2) ^ 2 = r ^ 4 := by ring
      rw [this] at h4
      field_simp at h4
      linarith
    -- `δ = u r³ - r²` and `2 u r - 1 = v r²`.
    have hδr : δ = u * r ^ 3 - r ^ 2 := by linarith
    have hquad : v * r ^ 2 = 2 * u * r - 1 := by
      have h : v * r ^ 4 = 2 * u * r ^ 3 - r ^ 2 := by linarith
      have hr2 : r ^ 2 ≠ 0 := by positivity
      apply mul_right_cancel₀ hr2
      linear_combination h
    have hur : 1 < u * r := by
      have : 0 < r ^ 2 * (u * r - 1) := by nlinarith
      have := pos_of_mul_pos_right this (by positivity)
      linarith
    -- `u² - v = (u r - 1)² / r²`.
    have hkey : (u ^ 2 - v) * r ^ 2 = (u * r - 1) ^ 2 := by nlinarith
    have : 0 < (u ^ 2 - v) * r ^ 2 := by rw [hkey]; nlinarith
    have := pos_of_mul_pos_left this (by positivity)
    linarith
  · intro huv
    set w := Real.sqrt (u ^ 2 - v) with hw_def
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hw2 : w ^ 2 = u ^ 2 - v := Real.sq_sqrt (by linarith)
    set r := (u + w) / v with hr_def
    have hr : 0 < r := div_pos (by linarith) hv
    have hquad : v * r ^ 2 = 2 * u * r - 1 := by
      rw [hr_def]
      field_simp
      nlinarith [hw2]
    have hur : 1 < u * r := by
      rw [hr_def, mul_div_assoc', lt_div_iff₀ hv]
      nlinarith [hw2]
    refine ⟨r ^ 2 - 2 * (u * r ^ 3 - r ^ 2), u * r ^ 3 - r ^ 2, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · have hD : r ^ 2 - 2 * (u * r ^ 3 - r ^ 2) + 2 * (u * r ^ 3 - r ^ 2) = r ^ 2 := by ring
      rw [hD, rpow_three_halves (by positivity), Real.sqrt_sq hr.le]
      field_simp
      ring
    · have hD : r ^ 2 - 2 * (u * r ^ 3 - r ^ 2) + 2 * (u * r ^ 3 - r ^ 2) = r ^ 2 := by ring
      rw [hD]
      field_simp
      nlinarith [hquad]

/-- **For nonnegative weights, the matching equations have no solution with $\delta > 0$.**
Let $\lambda_i$ be nonnegative real numbers, for $i$ in a finite set, not all zero, and let
$S_k = \sum_i \lambda_i^k$.
There are no real $d$ and $\delta$ with $d + 2\delta > 0$, $\delta > 0$,
$(d + 3\delta)/(d + 2\delta)^{3/2} = S_3/S_2^{3/2}$ and $(d + 4\delta)/(d + 2\delta)^2 = S_4/S_2^2$.

Source: Zhang, Shen and Wu (2022), Section 2.3 (p. 7 of arXiv:2005.00905v2): for centered
Gaussian variables the condition of Liu, Tang and Zhang becomes
$(\sum_i \lambda_i^3)^2 > (\sum_i \lambda_i^2)(\sum_i \lambda_i^4)$, which their Lemma 2.2 shows
is never met. This form of the statement, for all weights not all zero, is proved here. -/
theorem not_exists_ltz_solution_of_weights {ι : Type*} (s : Finset ι) {lam : ι → ℝ}
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hpos : ∃ i ∈ s, 0 < lam i) :
    ¬ ∃ d δ : ℝ, 0 < d + 2 * δ ∧ 0 < δ ∧
      (d + 3 * δ) / (d + 2 * δ) ^ ((3 : ℝ) / 2) =
        (∑ i ∈ s, lam i ^ 3) / (∑ i ∈ s, lam i ^ 2) ^ ((3 : ℝ) / 2) ∧
      (d + 4 * δ) / (d + 2 * δ) ^ 2 = (∑ i ∈ s, lam i ^ 4) / (∑ i ∈ s, lam i ^ 2) ^ 2 := by
  obtain ⟨i₀, hi₀, hpos₀⟩ := hpos
  have hSpos : ∀ n : ℕ, 0 < ∑ i ∈ s, lam i ^ n := fun n =>
    lt_of_lt_of_le (pow_pos hpos₀ n)
      (Finset.single_le_sum (f := fun i => lam i ^ n) (fun i hi => pow_nonneg (hlam i hi) n) hi₀)
  set S2 := ∑ i ∈ s, lam i ^ 2 with hS2
  set S3 := ∑ i ∈ s, lam i ^ 3 with hS3
  set S4 := ∑ i ∈ s, lam i ^ 4 with hS4
  have h2 : 0 < S2 := hSpos 2
  have h3 : 0 < S3 := hSpos 3
  have h4 : 0 < S4 := hSpos 4
  -- Littlewood with `(a, b, c) = (2, 3, 4)`: `S₃² ≤ S₂ S₄`.
  have hlw : S3 ^ 2 ≤ S2 * S4 := by
    have h := (littlewood_sum_rpow s hlam (a := 2) (b := 3) (c := 4) (by norm_num)
      (by norm_num) (by norm_num)).1
    have e : ∀ n : ℕ, ∑ i ∈ s, lam i ^ (n : ℝ) = ∑ i ∈ s, lam i ^ n := fun n =>
      Finset.sum_congr rfl fun i _ => Real.rpow_natCast _ _
    have e2 := e 2
    have e3 := e 3
    have e4 := e 4
    push_cast at e2 e3 e4
    rw [e2, e3, e4] at h
    norm_num at h
    rw [← hS2, ← hS3, ← hS4] at h
    simpa [Real.rpow_natCast] using h
  rintro hex
  have hu : 0 < S3 / S2 ^ ((3 : ℝ) / 2) := div_pos h3 (Real.rpow_pos_of_pos h2 _)
  have hv : 0 < S4 / S2 ^ 2 := div_pos h4 (by positivity)
  have hlt := (exists_ltz_solution_iff hu hv).1 hex
  -- `v < u²` means `S₂ S₄ < S₃²`.
  have hpow : (S2 ^ ((3 : ℝ) / 2)) ^ 2 = S2 ^ 3 := by
    rw [← Real.rpow_natCast (S2 ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul h2.le]
    norm_num
  rw [div_pow, hpow, div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  have : S2 * S4 * S2 ^ 2 < S3 ^ 2 * S2 ^ 2 := by nlinarith
  have := lt_of_mul_lt_mul_right this (by positivity)
  linarith

end MathlibExt.Probability.Distributions.NoncentralChiSquareMatching
