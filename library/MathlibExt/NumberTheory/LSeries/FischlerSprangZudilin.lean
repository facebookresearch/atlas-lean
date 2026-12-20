/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fischler–Sprang–Zudilin linear forms in Hurwitz zeta values

For natural numbers $s$, $D$, $n$ the Fischler–Sprang–Zudilin rational function is

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}.$$

For $D \ge 1$ and $s \ge 3D$ it has a partial-fraction expansion
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ with rational coefficients
$a_{i,k}$, and these are the only real coefficients of such an expansion. When moreover $s$ is
odd and $Dn$ is even, $R_n(-n - t) = -R_n(t)$, so $a_{i,n-k} = (-1)^{i+1} a_{i,k}$ and
$\rho_i = \sum_{k} a_{i,k}$ vanishes for even $i$; also $\rho_1 = 0$. The main result is that,
for $1 \le j \le D$, the series $r_{n,j} = \sum_{m \ge 1} R_n(m + j/D)$ converges to
$\rho_{0,j} + \sum_{3 \le i \le s,\ i \text{ odd}} \rho_i\, \zeta(i, j/D)$, a linear form in
values of the Hurwitz zeta function with rational coefficients.

## Main definitions

* `FischlerSprangZudilin.ratFun`: the rational function $R_n$.
* `FischlerSprangZudilin.coeff`: its partial-fraction coefficients $a_{i,k}$.
* `FischlerSprangZudilin.rho`, `FischlerSprangZudilin.rhoZero`: the coefficients $\rho_i$ and
  $\rho_{0,j}$ of the linear forms.
* `FischlerSprangZudilin.linearForm`: the shifted series $r_{n,j}$.

## Main results

* `FischlerSprangZudilin.ratFun_eq_sum`, `FischlerSprangZudilin.coeff_unique`: existence and
  uniqueness of the partial-fraction expansion.
* `FischlerSprangZudilin.ratFun_neg_sub`, `FischlerSprangZudilin.coeff_reflect`,
  `FischlerSprangZudilin.rho_eq_zero_of_even`, `FischlerSprangZudilin.sum_coeff_one`: the
  symmetry and the vanishing coefficients.
* `FischlerSprangZudilin.hasSum_linearForm`, `FischlerSprangZudilin.linearForm_eq`: the linear
  forms in Hurwitz zeta values.

## Implementation notes

The coefficients $a_{i,k}$ are chosen with `Classical.choose` from an existence proof; by
`FischlerSprangZudilin.coeff_unique` they are the only real coefficients of the expansion, so the
choice does not matter. Existence and uniqueness come from Mathlib's partial-fraction theorems
`Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow` and
`Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique` for the monic, pairwise coprime
polynomials $X + k$; the quotient vanishes because the numerator has smaller degree, and the pole
of order $s + 1$ at $-k$ cancels because the numerator vanishes there. The relation
$\sum_k a_{1,k} = 0$ compares the coefficients of degree $(s + 1)(n + 1) - 1$ of the numerators.
The source's proof of Lemma 1 (p. 4) evaluates the series through Lerch functions and the limit
$z \to 1^-$; here the terms of order $1$ are summed by telescoping instead, using
$\sum_k a_{1,k} = 0$, and the terms of order $i \ge 2$ come from the Dirichlet series of
`HurwitzZeta.hurwitzZeta` (`HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re`), which equals
$\sum_{m \ge 0} (m + \alpha)^{-i}$ for $0 < \alpha \le 1$ and $i \ge 2$ (here $\alpha = j/D$).

## References

* [S. Fischler, J. Sprang and W. Zudilin, *Many odd zeta values are irrational*
  (§1, pp. 3–4)][fischler2018oddzeta]
-/

public section

namespace FischlerSprangZudilin

open Finset Polynomial

/-- **The Fischler–Sprang–Zudilin rational function.** For natural numbers $s$, $D$, $n$ and a real
number $t$,

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}},$$

where the exponent $s + 1 - 3D$ is read as $0$ when $s + 1 < 3D$, $j/D$ is read as $0$ when $D = 0$,
and the quotient is read as $0$ at the poles $t \in \{0, -1, \dots, -n\}$.

Source: introduced here, for the rational function $R_n$ of [Fischler, Sprang and Zudilin, *Many odd
zeta values are irrational* (§1, p. 3)][fischler2018oddzeta], which is defined there for positive
integers $s$, $D$, $n$ with $s \ge 3D$, $s$ odd and $Dn$ even. -/
noncomputable def ratFun (s D n : ℕ) (t : ℝ) : ℝ :=
  (D : ℝ) ^ (3 * D * n) * (n.factorial : ℝ) ^ (s + 1 - 3 * D) *
      (∏ j ∈ range (3 * D * n + 1), (t - n + j / D)) /
    ∏ k ∈ range (n + 1), (t + k) ^ (s + 1)

open Classical in
/-- **Partial-fraction coefficients of the Fischler–Sprang–Zudilin function.** For natural numbers
$s$, $D$, $n$ and real $t$, let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$. If there are rational numbers $c_{i,k}$
($1 \le i \le s$, $0 \le k \le n$) with

$$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} \frac{c_{i,k}}{(t + k)^i}$$

for every real $t \notin \{0, -1, \dots, -n\}$, one such family is fixed by a choice and
$a_{i,k} = c_{i,k}$ for $1 \le i \le s$ and $0 \le k \le n$. In every other case $a_{i,k} = 0$.

Source: introduced here, for the coefficients $a_{i,k}$ of the partial-fraction expansion (1.1) of
[Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (§1,
p. 3)][fischler2018oddzeta], which is stated there for positive integers $s$, $D$, $n$ with
$s \ge 3D$, $s$ odd and $Dn$ even. -/
noncomputable def coeff (s D n i k : ℕ) : ℚ :=
  if h : ∃ a : ℕ → ℕ → ℚ, ∀ t : ℝ, (∀ k ∈ range (n + 1), t + k ≠ 0) →
      ratFun s D n t = ∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), (a i k : ℝ) / (t + k) ^ i then
    if i ∈ Icc 1 s ∧ k ∈ range (n + 1) then h.choose i k else 0
  else 0

/-- **The coefficients $\rho_i$ of the Fischler–Sprang–Zudilin linear forms.** For natural numbers
$s$, $D$, $n$, $i$, $\rho_i = \sum_{k=0}^{n} a_{i,k}$, where, for real $t$,

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j'=0}^{3Dn} (t - n + j'/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j'/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$. Here $a_{i,k}$ are the partial-fraction
coefficients of $R_n$: if there are rational numbers with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, then $a_{i,k}$ ($1 \le i \le s$, $0 \le k \le n$) are such numbers,
fixed by a choice; otherwise they are $0$; and $a_{i,k} = 0$ for every other pair of indices.

Source: introduced here, for the coefficients $\rho_i$ of [Fischler, Sprang and Zudilin, *Many odd
zeta values are irrational* (Lemma 1, p. 4)][fischler2018oddzeta], which are defined there for odd
$i$ with $3 \le i \le s$, under the standing assumptions of §1 (p. 3): positive integers $s$, $D$,
$n$ with $s \ge 3D$, $s$ odd and $Dn$ even. -/
noncomputable def rho (s D n i : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), coeff s D n i k

/-- **The constant terms $\rho_{0,j}$ of the Fischler–Sprang–Zudilin linear forms.** For natural
numbers $s$, $D$, $n$, $j$,

$$\rho_{0,j} = -\sum_{k=0}^{n} \sum_{\ell=0}^{k} \sum_{i=1}^{s}
  \frac{a_{i,k}}{(\ell + j/D)^i},$$

with $j/D$ read as $0$ when $D = 0$ and a quotient by $0$ read as $0$, where, for real $t$,

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j'=0}^{3Dn} (t - n + j'/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j'/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$. Here $a_{i,k}$ are the partial-fraction
coefficients of $R_n$: if there are rational numbers with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, then $a_{i,k}$ ($1 \le i \le s$, $0 \le k \le n$) are such numbers,
fixed by a choice; otherwise they are $0$; and $a_{i,k} = 0$ for every other pair of indices.

Source: introduced here, for $\rho_{0,j}$ of [Fischler, Sprang and Zudilin, *Many odd zeta values
are irrational* ((1.2), p. 4)][fischler2018oddzeta], which is defined there for
$j \in \{1, \dots, D\}$, under the standing assumptions of §1 (p. 3): positive integers $s$, $D$,
$n$ with $s \ge 3D$, $s$ odd and $Dn$ even. -/
noncomputable def rhoZero (s D n j : ℕ) : ℚ :=
  -∑ k ∈ range (n + 1), ∑ l ∈ range (k + 1), ∑ i ∈ Icc 1 s,
    coeff s D n i k / ((l : ℚ) + j / D) ^ i

/-- **The shifted series $r_{n,j}$ of Fischler, Sprang and Zudilin.** For natural numbers $s$, $D$,
$n$, $j$, $r_{n,j} = \sum_{m=1}^{\infty} R_n(m + j/D)$, where, for real $t$,

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j'=0}^{3Dn} (t - n + j'/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j'/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$; $j/D$ is read as $0$ when $D = 0$, and the
sum is read as $0$ when the series is not summable.

Source: introduced here, for the series $r_{n,j}$ of [Fischler, Sprang and Zudilin, *Many odd zeta
values are irrational* (§1, p. 4)][fischler2018oddzeta], which is defined there for
$j \in \{1, \dots, D\}$, under the standing assumptions of §1 (p. 3): positive integers $s$, $D$,
$n$ with $s \ge 3D$, $s$ odd and $Dn$ even. -/
noncomputable def linearForm (s D n j : ℕ) : ℝ :=
  ∑' m : ℕ, ratFun s D n (m + 1 + j / D)

/-! ### Polynomial bookkeeping -/

-- The monic linear polynomial `X + k`, written `X - C (-k)`.
private noncomputable abbrev lin (K : Type*) [Field K] (k : ℕ) : K[X] := X - C (-(k : K))

-- The numerator of `ratFun` as a polynomial.
private noncomputable def numPoly (K : Type*) [Field K] (s D n : ℕ) : K[X] :=
  C ((D : K) ^ (3 * D * n) * (n.factorial : K) ^ (s + 1 - 3 * D)) *
    ∏ j ∈ range (3 * D * n + 1), (X - C ((n : K) - j / D))

-- The numerator of a partial-fraction sum with poles of order at most `M` at `0, -1, …, -n`,
-- in the form of Mathlib's partial-fraction theorems: the pole of order `M - j` at `-k` carries
-- the coefficient `r k j`.
private noncomputable def pfPoly {K : Type*} [Field K] (M n : ℕ) (r : ℕ → ℕ → K) : K[X] :=
  ∑ k ∈ range (n + 1), ∑ j : Fin M, C (r k j) * lin K k ^ (j : ℕ) *
    ∏ k' ∈ (range (n + 1)).erase k, lin K k' ^ M

private lemma lin_monic {K : Type*} [Field K] (k : ℕ) : (lin K k).Monic := monic_X_sub_C _

private lemma lin_pairwise {K : Type*} [Field K] [CharZero K] (S : Finset ℕ) :
    Set.Pairwise (S : Set ℕ) fun i j => IsCoprime (lin K i) (lin K j) := by
  have hinj : Function.Injective fun k : ℕ => -(k : K) := fun a b h => by simpa using h
  exact (pairwise_coprime_X_sub_C hinj).set_pairwise _

private lemma eval_lin (k : ℕ) (t : ℝ) : (lin ℝ k).eval t = t + k := by simp [lin]

private lemma eval_pfPoly (M n : ℕ) (r : ℕ → ℕ → ℝ) {t : ℝ}
    (ht : ∀ k ∈ range (n + 1), t + k ≠ 0) :
    (pfPoly M n r).eval t = (∏ k ∈ range (n + 1), (t + k) ^ M) *
      ∑ k ∈ range (n + 1), ∑ j : Fin M, r k j / (t + k) ^ (M - j) := by
  simp only [pfPoly, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j _ => ?_
  have htk := ht k hk
  rw [← Finset.mul_prod_erase _ _ hk]
  simp only [eval_mul, eval_C, eval_pow, eval_prod, eval_lin]
  have hsplit : (t + k) ^ M = (t + k) ^ (j : ℕ) * (t + k) ^ (M - j) := by
    rw [← pow_add, Nat.add_sub_cancel' j.isLt.le]
  rw [hsplit]
  have : (t + k) ^ (M - j) ≠ 0 := pow_ne_zero _ htk
  field_simp

private lemma pfPoly_inj {K : Type*} [Field K] [CharZero K] {M n : ℕ} {r₁ r₂ : ℕ → ℕ → K}
    (h : pfPoly M n r₁ = pfPoly M n r₂) {k j : ℕ} (hk : k ∈ range (n + 1)) (hj : j < M) :
    r₁ k j = r₂ k j := by
  have hdeg (r : ℕ → ℕ → K) : ∀ k ∈ range (n + 1), ∀ j : Fin M,
      (C (r k j)).degree < (lin K k).degree := fun k _ j => by
    rw [degree_X_sub_C]; exact lt_of_le_of_lt degree_C_le zero_lt_one
  have := (quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique (fun k _ => lin_monic (K := K) k)
    (lin_pairwise (range (n + 1))) (n := fun _ => M) (q₁ := 0) (q₂ := 0)
    (r₁ := fun k j => C (r₁ k (j : ℕ))) (r₂ := fun k j => C (r₂ k (j : ℕ))) (hdeg r₁) (hdeg r₂)
    (by simpa [pfPoly] using h)).2 k hk
  simpa using congrFun this ⟨j, hj⟩

private lemma eval_neg_pfPoly {M n k : ℕ} (hM : 0 < M) (hk : k ∈ range (n + 1))
    (r : ℕ → ℕ → ℝ) :
    (pfPoly M n r).eval (-(k : ℝ)) =
      r k 0 * ∏ k' ∈ (range (n + 1)).erase k, (-(k : ℝ) + k') ^ M := by
  simp only [pfPoly, eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single (⟨0, hM⟩ : Fin M)]
    · simp [eval_prod]
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [zero_pow hj0]
    · simp
  · intro k' _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmem : k ∈ (range (n + 1)).erase k' := Finset.mem_erase.2 ⟨hne.symm, hk⟩
    rw [eval_mul, eval_prod, Finset.prod_eq_zero hmem (by simp [zero_pow hM.ne']),
      mul_zero]
  · intro h; exact absurd hk h

private lemma natDegree_numPoly_le (K : Type*) [Field K] (s D n : ℕ) :
    (numPoly K s D n).natDegree ≤ 3 * D * n + 1 := by
  unfold numPoly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  rw [Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
  simp

private lemma natDegree_lin_mul_prod {K : Type*} [Field K] {n k : ℕ} (hk : k ∈ range (n + 1))
    (e M : ℕ) :
    (lin K k ^ e * ∏ k' ∈ (range (n + 1)).erase k, lin K k' ^ M).natDegree = e + M * n := by
  rw [((lin_monic k).pow e).natDegree_mul
      (monic_prod_of_monic _ _ fun k' _ => (lin_monic k').pow M),
    (lin_monic k).natDegree_pow, natDegree_prod_of_monic _ _ fun k' _ => (lin_monic k').pow M]
  simp [Finset.card_erase_of_mem hk, mul_comm]

private lemma exists_numPoly_eq_pfPoly {s D n : ℕ} (hD : 0 < D) (hsD : 3 * D ≤ s) :
    ∃ r : ℕ → ℕ → ℚ, numPoly ℚ s D n = pfPoly (s + 1) n r := by
  classical
  obtain ⟨q, r, hr, hf⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (numPoly ℚ s D n)
    (fun k _ => lin_monic (K := ℚ) k) (lin_pairwise (range (n + 1))) (fun _ => s + 1)
  have hC : ∀ k ∈ range (n + 1), ∀ j, r k j = C ((r k j).coeff 0) := fun k hk j =>
    eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1
      (by simpa [degree_X_sub_C] using hr k hk j))
  set Q : ℚ[X] := ∏ k ∈ range (n + 1), lin ℚ k ^ (s + 1) with hQdef
  set T : ℚ[X] := ∑ k ∈ range (n + 1), ∑ j : Fin (s + 1), r k j * lin ℚ k ^ (j : ℕ) *
    ∏ k' ∈ (range (n + 1)).erase k, lin ℚ k' ^ (s + 1) with hTdef
  have hq : q = 0 := by
    by_contra hq
    have hQm : Q.Monic := monic_prod_of_monic _ _ fun k _ => (lin_monic k).pow _
    have hQd : Q.natDegree = (s + 1) * (n + 1) := by
      rw [hQdef, natDegree_prod_of_monic _ _ fun k _ => (lin_monic k).pow _]
      simp [mul_comm]
    have hTd : T.natDegree ≤ s + (s + 1) * n := by
      refine natDegree_sum_le_of_forall_le _ _ fun k hk =>
        natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      rw [hC k hk j, mul_assoc]
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_lin_mul_prod hk]
      have := j.isLt
      omega
    have h1 : (s + 1) * (n + 1) ≤ (q * Q).natDegree := by
      rw [natDegree_mul hq hQm.ne_zero, hQd]; omega
    have h2 : q * Q = numPoly ℚ s D n - T := by
      rw [hf]; ring
    have h3 : (numPoly ℚ s D n - T).natDegree < (s + 1) * (n + 1) := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · have h4 := natDegree_numPoly_le ℚ s D n
        have h5 : 3 * D * n ≤ s * n := Nat.mul_le_mul_right n hsD
        nlinarith
      · nlinarith
    rw [h2] at h1
    omega
  refine ⟨fun k j => if h : j < s + 1 then (r k ⟨j, h⟩).coeff 0 else 0, ?_⟩
  rw [hf, hq, zero_mul, zero_add]
  unfold pfPoly
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.is_lt, dite_true, Fin.eta]
  rw [← hC k hk j]

private lemma ratFun_eq_eval (s D n : ℕ) (t : ℝ) :
    ratFun s D n t = (numPoly ℝ s D n).eval t / ∏ k ∈ range (n + 1), (t + k) ^ (s + 1) := by
  simp only [ratFun, numPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

private lemma map_numPoly (s D n : ℕ) :
    (numPoly ℚ s D n).map (algebraMap ℚ ℝ) = numPoly ℝ s D n := by
  simp [numPoly, Polynomial.map_prod]

private lemma map_pfPoly (M n : ℕ) (r : ℕ → ℕ → ℚ) :
    (pfPoly M n r).map (algebraMap ℚ ℝ) = pfPoly M n (fun k j => (r k j : ℝ)) := by
  simp [pfPoly, lin, Polynomial.map_sum, Polynomial.map_prod]

private lemma eval_numPoly_neg {s D n k : ℕ} (hD : 0 < D) (hk : k ∈ range (n + 1)) :
    (numPoly ℝ s D n).eval (-(k : ℝ)) = 0 := by
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hmem : D * (n + k) ∈ range (3 * D * n + 1) := by
    rw [Finset.mem_range]; nlinarith
  simp only [numPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.prod_eq_zero hmem, mul_zero]
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  push_cast
  field_simp
  ring

private lemma sum_fin_eq_sum_Icc (s : ℕ) (F : ℕ → ℝ) (h0 : F 0 = 0) :
    ∑ j : Fin (s + 1), F j = ∑ i ∈ Icc 1 s, F (s + 1 - i) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => F j) (s + 1), Finset.sum_range_succ', h0, add_zero]
  refine Finset.sum_nbij' (fun j => s - j) (fun i => s - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
  · intro j hj; simp only [Finset.mem_range] at hj; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi; omega
  · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega

private lemma exists_expansion {s D n : ℕ} (hD : 0 < D) (hsD : 3 * D ≤ s) :
    ∃ a : ℕ → ℕ → ℚ, ∀ t : ℝ, (∀ k ∈ range (n + 1), t + k ≠ 0) →
      ratFun s D n t = ∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), (a i k : ℝ) / (t + k) ^ i := by
  obtain ⟨r, hr⟩ := exists_numPoly_eq_pfPoly (n := n) hD hsD
  have hR : numPoly ℝ s D n = pfPoly (s + 1) n (fun k j => (r k j : ℝ)) := by
    rw [← map_numPoly, hr, map_pfPoly]
  have h0 : ∀ k ∈ range (n + 1), r k 0 = 0 := by
    intro k hk
    have h1 := eval_neg_pfPoly (M := s + 1) (Nat.succ_pos s) hk (fun k j => (r k j : ℝ))
    rw [← hR, eval_numPoly_neg hD hk] at h1
    have hprod : ∏ k' ∈ (range (n + 1)).erase k, (-(k : ℝ) + k') ^ (s + 1) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun k' hk' => pow_ne_zero _ ?_
      have hne : k' ≠ k := (Finset.mem_erase.1 hk').1
      intro h
      apply hne
      have : (k' : ℝ) = k := by linarith
      exact_mod_cast this
    have := (mul_eq_zero.1 h1.symm).resolve_right hprod
    exact_mod_cast this
  refine ⟨fun i k => r k (s + 1 - i), fun t ht => ?_⟩
  have hQ : ∏ k ∈ range (n + 1), (t + k) ^ (s + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (ht k hk)
  rw [ratFun_eq_eval, hR, eval_pfPoly _ _ _ ht, mul_div_cancel_left₀ _ hQ]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sum_fin_eq_sum_Icc s (fun j => (r k j : ℝ) / (t + k) ^ (s + 1 - j)) (by simp [h0 k hk])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ s + 1 := by simp only [Finset.mem_Icc] at hi; omega
  simp only [Nat.sub_sub_self hi']

private lemma coeff_eq_choose {s D n : ℕ} (hD : 0 < D) (hsD : 3 * D ≤ s) {i k : ℕ}
    (hi : i ∈ Icc 1 s) (hk : k ∈ range (n + 1)) :
    coeff s D n i k = (exists_expansion (n := n) hD hsD).choose i k := by
  rw [coeff, dite_eq_left (exists_expansion hD hsD), ite_eq_left ⟨hi, hk⟩]

private lemma coeff_eq_zero {s D n i k : ℕ} (h : ¬(i ∈ Icc 1 s ∧ k ∈ range (n + 1))) :
    coeff s D n i k = 0 := by
  rw [coeff]
  split_ifs <;> rfl

/-- **Partial-fraction expansion of the Fischler–Sprang–Zudilin function.** Let $s$, $D$, $n$ be
natural numbers with $D \ge 1$ and $s \ge 3D$, and for real $t$ let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$. Rational numbers $c_{i,k}$ with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} c_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$ exist, and the partial-fraction coefficients $a_{i,k}$, a fixed
choice of such numbers, satisfy

$$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} \frac{a_{i,k}}{(t + k)^i}$$

for every real $t \notin \{0, -1, \dots, -n\}$.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* ((1.1),
p. 3)][fischler2018oddzeta], which states it for positive $s$, $D$, $n$ with $s \ge 3D$, $s$ odd and
$Dn$ even; the remaining cases ($n = 0$, or $s$ even, or $Dn$ odd) are derived here. -/
theorem ratFun_eq_sum {s D n : ℕ} (hD : 0 < D) (hsD : 3 * D ≤ s) {t : ℝ}
    (ht : ∀ k ∈ range (n + 1), t + k ≠ 0) :
    ratFun s D n t =
      ∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), (coeff s D n i k : ℝ) / (t + k) ^ i := by
  rw [(exists_expansion (n := n) hD hsD).choose_spec t ht]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_eq_choose hD hsD hi hk]

private lemma numPoly_eq_pfPoly_of_expansion {s D n : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : ∀ t : ℝ, 0 < t →
      ratFun s D n t = ∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), b i k / (t + k) ^ i) :
    numPoly ℝ s D n = pfPoly (s + 1) n (fun k j => if j = 0 then 0 else b (s + 1 - j) k) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  have ht' : ∀ k ∈ range (n + 1), t + k ≠ 0 := fun k _ => by positivity
  have hQ : ∏ k ∈ range (n + 1), (t + k) ^ (s + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (ht' k hk)
  have h1 := hb t ht0
  rw [ratFun_eq_eval, div_eq_iff hQ] at h1
  change (numPoly ℝ s D n).eval t = (pfPoly (s + 1) n _).eval t
  rw [h1, eval_pfPoly _ _ _ ht', mul_comm _ (∏ k ∈ range (n + 1), (t + k) ^ (s + 1))]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_fin_eq_sum_Icc s (fun j => (if j = 0 then 0 else b (s + 1 - j) k) /
    (t + k) ^ (s + 1 - j)) (by simp)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
  have hi2 : i ≤ s := (Finset.mem_Icc.1 hi).2
  have hne : s + 1 - i ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Nat.sub_sub_self (by omega : i ≤ s + 1)]

/-- **Uniqueness of the partial-fraction expansion.** Let $s$, $D$, $n$ be natural numbers with
$D \ge 1$ and $s \ge 3D$, for real $t$ let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$, and let $a_{i,k}$ ($1 \le i \le s$,
$0 \le k \le n$) be its partial-fraction coefficients, the rational numbers with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, and $a_{i,k} = 0$ for every other pair of indices. If real numbers
$b_{i,k}$ ($1 \le i \le s$, $0 \le k \le n$) satisfy
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} b_{i,k} (t + k)^{-i}$ for every real $t > 0$, then
$b_{i,k} = a_{i,k}$ for $1 \le i \le s$ and $0 \le k \le n$.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (proof of Lemma 1,
p. 4)][fischler2018oddzeta], which uses, for positive $s$, $D$, $n$ with $s \ge 3D$, $s$ odd and
$Dn$ even, that the expansion (1.1) is unique; the form that assumes the identity only for $t > 0$,
and the remaining cases ($n = 0$, or $s$ even, or $Dn$ odd), are derived here. -/
theorem coeff_unique {s D n : ℕ} (hD : 0 < D) (hsD : 3 * D ≤ s) {b : ℕ → ℕ → ℝ}
    (hb : ∀ t : ℝ, 0 < t →
      ratFun s D n t = ∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), b i k / (t + k) ^ i)
    {i k : ℕ} (hi : 1 ≤ i) (his : i ≤ s) (hk : k ≤ n) :
    b i k = coeff s D n i k := by
  have h₁ := numPoly_eq_pfPoly_of_expansion hb
  have h₂ := numPoly_eq_pfPoly_of_expansion (b := fun i k => (coeff s D n i k : ℝ))
    fun t ht => ratFun_eq_sum hD hsD fun k _ => by positivity
  have := pfPoly_inj (h₁.symm.trans h₂) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    (j := s + 1 - i) (by omega)
  simpa [show s + 1 - i ≠ 0 by omega, Nat.sub_sub_self (show i ≤ s + 1 by omega)] using this

/-- **Symmetry of the Fischler–Sprang–Zudilin function.** Let $s$, $D$, $n$ be natural numbers with
$D \ge 1$, $s$ odd and $Dn$ even, and for real $t$ let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$. Then $R_n(-n - t) = -R_n(t)$ for every real
number $t$.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (proof of Lemma 1,
p. 4)][fischler2018oddzeta], which states it for positive $s$, $D$, $n$ with $s \ge 3D$, $s$ odd and
$Dn$ even; the remaining cases ($n = 0$, or $s < 3D$) are derived here. -/
theorem ratFun_neg_sub {s D n : ℕ} (hD : 0 < D) (hs : Odd s) (hDn : Even (D * n)) (t : ℝ) :
    ratFun s D n (-n - t) = -ratFun s D n t := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hnum : ∏ j ∈ range (3 * D * n + 1), (-(n : ℝ) - t - n + j / D) =
      -∏ j ∈ range (3 * D * n + 1), (t - n + j / D) := by
    rw [← Finset.prod_range_reflect (fun j : ℕ => t - n + (j : ℝ) / D)]
    have hterm : ∀ j ∈ range (3 * D * n + 1), (-(n : ℝ) - t - n + j / D) =
        -(t - n + ((3 * D * n + 1 - 1 - j : ℕ) : ℝ) / D) := by
      intro j hj
      have hj' : j ≤ 3 * D * n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [Nat.add_sub_cancel, Nat.cast_sub hj']
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_neg, card_range]
    obtain ⟨m, hm⟩ := hDn
    have h3 : 3 * D * n + 1 = 2 * (3 * m) + 1 := by rw [mul_assoc, hm]; ring
    rw [h3, pow_succ, pow_mul]
    norm_num
  have hden : ∏ k ∈ range (n + 1), (-(n : ℝ) - t + k) ^ (s + 1) =
      ∏ k ∈ range (n + 1), (t + k) ^ (s + 1) := by
    rw [← Finset.prod_range_reflect (fun k : ℕ => (t + (k : ℝ)) ^ (s + 1))]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Nat.add_sub_cancel, Nat.cast_sub hk']
    obtain ⟨m, hm⟩ := hs
    rw [show s + 1 = 2 * (m + 1) by omega, pow_mul, pow_mul]
    congr 1
    ring
  unfold ratFun
  rw [hnum, hden]
  ring

/-- **Reflection of the partial-fraction coefficients.** Let $s$, $D$, $n$ be natural numbers with
$D \ge 1$, $s$ odd, $s \ge 3D$ and $Dn$ even, for real $t$ let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$, and let $a_{i,k}$ ($1 \le i \le s$,
$0 \le k \le n$) be its partial-fraction coefficients, the rational numbers with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, and $a_{i,k} = 0$ for every other pair of indices. Then
$a_{i,n-k} = (-1)^{i+1} a_{i,k}$ for $1 \le i \le s$ and $0 \le k \le n$.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (proof of Lemma 1,
p. 4)][fischler2018oddzeta], which states it for positive $n$; the case $n = 0$ is derived here. -/
theorem coeff_reflect {s D n : ℕ} (hD : 0 < D) (hs : Odd s) (hsD : 3 * D ≤ s)
    (hDn : Even (D * n)) {i k : ℕ} (hi : 1 ≤ i) (his : i ≤ s) (hk : k ≤ n) :
    coeff s D n i (n - k) = (-1) ^ (i + 1) * coeff s D n i k := by
  have h := coeff_unique hD hsD
    (b := fun i k => (-1) ^ (i + 1) * (coeff s D n i (n - k) : ℝ)) ?_ hi his (Nat.sub_le n k)
  · rw [Nat.sub_sub_self hk] at h
    exact_mod_cast h.symm
  · intro t ht
    have hpole : ∀ k ∈ range (n + 1), -(n : ℝ) - t + k ≠ 0 := by
      intro k hk
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      exact (by linarith : -(n : ℝ) - t + k < 0).ne
    rw [← neg_neg (ratFun s D n t), ← ratFun_neg_sub hD hs hDn t, ratFun_eq_sum hD hsD hpole,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Nat.add_sub_cancel, Nat.cast_sub hk']
    have h1 : -(n : ℝ) - t + (n - k) = -(t + k) := by ring
    rw [h1, neg_pow]
    rcases Nat.even_or_odd i with he | ho
    · rw [he.neg_one_pow, he.add_one.neg_one_pow]; ring
    · rw [ho.neg_one_pow, ho.add_one.neg_one_pow]; ring

/-- **Vanishing of the even coefficients.** Let $s$, $D$, $n$ be natural numbers with $D \ge 1$, $s$
odd, $s \ge 3D$ and $Dn$ even, for real $t$ let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$, and let $a_{i,k}$ ($1 \le i \le s$,
$0 \le k \le n$) be its partial-fraction coefficients, the rational numbers with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, and $a_{i,k} = 0$ for every other pair of indices. Then
$\rho_i = \sum_{k=0}^{n} a_{i,k} = 0$ for every even natural number $i$.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (proof of Lemma 1,
p. 4)][fischler2018oddzeta], which states it for even $i$ with $2 \le i \le s$ and positive $n$; the
remaining cases ($n = 0$, or $i = 0$, or $i > s$) are derived here. -/
theorem rho_eq_zero_of_even {s D n i : ℕ} (hD : 0 < D) (hs : Odd s) (hsD : 3 * D ≤ s)
    (hDn : Even (D * n)) (hi : Even i) : rho s D n i = 0 := by
  by_cases hmem : i ∈ Icc 1 s
  · obtain ⟨hi1, his⟩ := Finset.mem_Icc.1 hmem
    have h : rho s D n i = -rho s D n i := by
      unfold rho
      conv_lhs => rw [← Finset.sum_range_reflect]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [Nat.add_sub_cancel, coeff_reflect hD hs hsD hDn hi1 his hk', hi.add_one.neg_one_pow]
      ring
    linarith
  · unfold rho
    exact Finset.sum_eq_zero fun k _ => coeff_eq_zero fun h => hmem h.1

private lemma coeff_pfPoly_top {M n : ℕ} (hM : 0 < M) (r : ℕ → ℕ → ℝ) :
    (pfPoly M n r).coeff (M - 1 + M * n) = ∑ k ∈ range (n + 1), r k (M - 1) := by
  simp only [pfPoly, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single (⟨M - 1, by omega⟩ : Fin M)]
  · have hmon : (lin ℝ k ^ (M - 1) * ∏ k' ∈ (range (n + 1)).erase k, lin ℝ k' ^ M).Monic :=
      ((lin_monic k).pow _).mul (monic_prod_of_monic _ _ fun k' _ => (lin_monic k').pow M)
    have hdeg := natDegree_lin_mul_prod (K := ℝ) hk (M - 1) M
    rw [mul_assoc, coeff_C_mul, ← hdeg, hmon.coeff_natDegree, mul_one]
  · intro j _ hj
    have hj' : (j : ℕ) < M - 1 := by
      have := j.isLt
      have : (j : ℕ) ≠ M - 1 := fun h => hj (Fin.ext h)
      omega
    rw [mul_assoc, coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [natDegree_lin_mul_prod hk]
    omega
  · simp

/-- **The first-order coefficients sum to zero.** Let $s$, $D$, $n$ be natural numbers with
$D \ge 1$ and $s \ge 3D$, for real $t$ let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j=0}^{3Dn} (t - n + j/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$, and let $a_{i,k}$ ($1 \le i \le s$,
$0 \le k \le n$) be its partial-fraction coefficients, the rational numbers with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, and $a_{i,k} = 0$ for every other pair of indices. Then
$\sum_{k=0}^{n} a_{1,k} = 0$.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (proof of Lemma 1,
p. 4)][fischler2018oddzeta], which states it for positive $s$, $D$, $n$ with $s \ge 3D$, $s$ odd and
$Dn$ even; the remaining cases ($n = 0$, or $s$ even, or $Dn$ odd) are derived here. -/
theorem sum_coeff_one {s D n : ℕ} (hD : 0 < D) (hsD : 3 * D ≤ s) :
    ∑ k ∈ range (n + 1), coeff s D n 1 k = 0 := by
  have hs0 : 3 ≤ s := by omega
  have h := congrArg (fun p => p.coeff (s + 1 - 1 + (s + 1) * n))
    (numPoly_eq_pfPoly_of_expansion (b := fun i k => (coeff s D n i k : ℝ))
      fun t ht => ratFun_eq_sum hD hsD fun k _ => by positivity)
  rw [coeff_pfPoly_top (Nat.succ_pos s), coeff_eq_zero_of_natDegree_lt] at h
  · have hne : s ≠ 0 := by omega
    simp only [Nat.succ_sub_one, hne, ↓reduceIte, Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  · have h4 := natDegree_numPoly_le ℝ s D n
    have h5 : 3 * D * n ≤ s * n := Nat.mul_le_mul_right n hsD
    rw [Nat.add_sub_cancel]
    nlinarith

/-! ### The shifted series -/

open Filter Topology in
private lemma hasSum_telescope {α : ℝ} (hα : 0 < α) (k : ℕ) :
    HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1 + α) - 1 / ((m : ℝ) + 1 + α + k))
      (∑ l ∈ range k, 1 / ((l : ℝ) + 1 + α)) := by
  set g : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1 + α) with hg
  have hshift : ∀ m : ℕ, 1 / ((m : ℝ) + 1 + α + k) = g (m + k) := fun m => by
    simp only [hg]; push_cast; ring_nf
  have hnn : ∀ m : ℕ, 0 ≤ 1 / ((m : ℝ) + 1 + α) - 1 / ((m : ℝ) + 1 + α + k) := fun m => by
    have h1 : 0 < (m : ℝ) + 1 + α := by positivity
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ N : ℕ, ∑ m ∈ range N, (1 / ((m : ℝ) + 1 + α) - 1 / ((m : ℝ) + 1 + α + k)) =
      ∑ l ∈ range k, g l - ∑ l ∈ range k, g (N + l) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hshift]
      have h1 := Finset.sum_range_succ' (fun l => g (N + l)) k
      rw [Finset.sum_range_succ] at h1
      have h2 : ∑ l ∈ range k, g (N + 1 + l) = ∑ l ∈ range k, g (N + (l + 1)) :=
        Finset.sum_congr rfl fun l _ => by rw [Nat.add_assoc, Nat.add_comm 1 l]
      rw [h2]
      simp only [Nat.add_zero] at h1
      have h3 : g N = 1 / ((N : ℝ) + 1 + α) := rfl
      linarith
  rw [show (fun N : ℕ => ∑ m ∈ range N, (1 / ((m : ℝ) + 1 + α) - 1 / ((m : ℝ) + 1 + α + k))) =
    fun N : ℕ => ∑ l ∈ range k, g l - ∑ l ∈ range k, g (N + l) from funext hpart]
  have hterm : ∀ l ∈ range k, Tendsto (fun N : ℕ => g (N + l)) atTop (𝓝 0) := by
    intro l _
    simp only [hg]
    refine tendsto_const_nhds.div_atTop ?_
    have : Tendsto (fun N : ℕ => ((N + l : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat l)
    exact (this.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  have h0 := tendsto_finsetSum (range k) hterm
  rw [Finset.sum_const_zero] at h0
  simpa using tendsto_const_nhds.sub h0

private lemma hasSum_first_order {α : ℝ} (hα : 0 < α) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∑ k ∈ range (n + 1), c k = 0) :
    HasSum (fun m : ℕ => ∑ k ∈ range (n + 1), c k / ((m : ℝ) + 1 + α + k))
      (-∑ k ∈ range (n + 1), c k * ∑ l ∈ range k, 1 / ((l : ℝ) + 1 + α)) := by
  have h := (hasSum_sum fun k (_ : k ∈ range (n + 1)) =>
    (hasSum_telescope hα k).mul_left (c k)).neg
  convert h using 1
  funext m
  rw [Finset.sum_congr rfl fun k _ => mul_sub (c k) _ _, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hc, zero_mul, zero_sub, neg_neg]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma hasSum_hurwitz_tail {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {i : ℕ} (hi : 2 ≤ i)
    (k : ℕ) :
    HasSum (fun m : ℕ => ((1 / ((m : ℝ) + 1 + α + k) ^ i : ℝ) : ℂ))
      (HurwitzZeta.hurwitzZeta α i - ∑ l ∈ range (k + 1), ((1 / ((l : ℝ) + α) ^ i : ℝ) : ℂ)) := by
  have h := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hα (s := (i : ℂ))
    (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < i))
  have hf : (fun m : ℕ => 1 / ((m : ℂ) + α) ^ (i : ℂ)) =
      fun m : ℕ => ((1 / ((m : ℝ) + α) ^ i : ℝ) : ℂ) := by
    funext m; rw [Complex.cpow_natCast]; push_cast; ring
  rw [hf] at h
  convert (hasSum_nat_add_iff' (k + 1)).2 h using 1
  funext m
  push_cast
  ring_nf

/-- **Fischler–Sprang–Zudilin linear forms in Hurwitz zeta values.** Let $s$, $D$, $n$ be natural
numbers with $D \ge 1$, $s$ odd, $s \ge 3D$ and $Dn$ even, let $j \in \{1, \dots, D\}$, and for real
$t$ let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j'=0}^{3Dn} (t - n + j'/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j'/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$, let $a_{i,k}$ ($1 \le i \le s$,
$0 \le k \le n$) be its partial-fraction coefficients, the rational numbers with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, and $a_{i,k} = 0$ for every other pair of indices. Let
$\rho_i = \sum_{k=0}^{n} a_{i,k}$ and
$\rho_{0,j} = -\sum_{k=0}^{n} \sum_{\ell=0}^{k} \sum_{i=1}^{s} a_{i,k} (\ell + j/D)^{-i}$. Then the
series $\sum_{m=1}^{\infty} R_n(m + j/D)$ converges, with sum

$$r_{n,j} = \rho_{0,j} + \sum_{\substack{3 \le i \le s \\ i \text{ odd}}} \rho_i\,
  \zeta\left(i, \frac{j}{D}\right),$$

where $\zeta(i, \alpha) = \sum_{m=0}^{\infty} (m + \alpha)^{-i}$ is the Hurwitz zeta function.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (Lemma 1 and (1.2),
p. 4)][fischler2018oddzeta], which states it for positive $n$; the case $n = 0$ is derived here. -/
theorem hasSum_linearForm {s D n j : ℕ} (hD : 0 < D) (hs : Odd s) (hsD : 3 * D ≤ s)
    (hDn : Even (D * n)) (hj : 1 ≤ j) (hjD : j ≤ D) :
    HasSum (fun m : ℕ => (ratFun s D n (m + 1 + j / D) : ℂ))
      ((rhoZero s D n j : ℂ) +
        ∑ i ∈ (Icc 3 s).filter Odd,
          (rho s D n i : ℂ) * HurwitzZeta.hurwitzZeta (j / D : ℝ) i) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set α : ℝ := j / D with hαdef
  have hα0 : 0 < α := div_pos (by exact_mod_cast hj) hDpos
  have hα1 : α ≤ 1 := (div_le_one hDpos).2 (by exact_mod_cast hjD)
  have hs1 : 1 ≤ s := by omega
  have hexp : ∀ m : ℕ, ratFun s D n (m + 1 + α) =
      ∑ k ∈ range (n + 1), (coeff s D n 1 k : ℝ) / ((m : ℝ) + 1 + α + k) +
      ∑ i ∈ Ioc 1 s, ∑ k ∈ range (n + 1),
        (coeff s D n i k : ℝ) * (1 / ((m : ℝ) + 1 + α + k) ^ i) := by
    intro m
    rw [ratFun_eq_sum hD hsD fun k _ => by positivity, ← Finset.add_sum_Ioc_eq_sum_Icc hs1]
    simp only [pow_one, mul_one_div]
  have hfirst := Complex.hasSum_ofReal.2 (hasSum_first_order hα0 n
    (fun k => (coeff s D n 1 k : ℝ)) (by exact_mod_cast sum_coeff_one (n := n) hD hsD))
  have hrest : HasSum (fun m : ℕ => ∑ i ∈ Ioc 1 s, ∑ k ∈ range (n + 1),
        (coeff s D n i k : ℂ) * ((1 / ((m : ℝ) + 1 + α + k) ^ i : ℝ) : ℂ))
      (∑ i ∈ Ioc 1 s, ∑ k ∈ range (n + 1), (coeff s D n i k : ℂ) *
        (HurwitzZeta.hurwitzZeta α i - ∑ l ∈ range (k + 1), ((1 / ((l : ℝ) + α) ^ i : ℝ) : ℂ))) :=
    hasSum_sum fun i hi => hasSum_sum fun k _ =>
      (hasSum_hurwitz_tail ⟨hα0.le, hα1⟩ (by simp only [Finset.mem_Ioc] at hi; omega) k).mul_left _
  convert hfirst.add hrest using 1
  · funext m
    rw [hexp m]
    push_cast
    rfl
  · have hcR : ∑ k ∈ range (n + 1), (coeff s D n 1 k : ℝ) = 0 := by
      exact_mod_cast sum_coeff_one (n := n) hD hsD
    have e1 : ∀ k : ℕ, ∑ l ∈ range (k + 1), ∑ i ∈ Icc 1 s,
          (coeff s D n i k : ℝ) / ((l : ℝ) + α) ^ i =
        (coeff s D n 1 k : ℝ) / α +
          (coeff s D n 1 k : ℝ) * ∑ l ∈ range k, 1 / ((l : ℝ) + 1 + α) +
          ∑ i ∈ Ioc 1 s, (coeff s D n i k : ℝ) * ∑ l ∈ range (k + 1), 1 / ((l : ℝ) + α) ^ i := by
      intro k
      have ha : ∀ l : ℕ, ∑ i ∈ Icc 1 s, (coeff s D n i k : ℝ) / ((l : ℝ) + α) ^ i =
          (coeff s D n 1 k : ℝ) / ((l : ℝ) + α) +
            ∑ i ∈ Ioc 1 s, (coeff s D n i k : ℝ) / ((l : ℝ) + α) ^ i := by
        intro l; rw [← Finset.add_sum_Ioc_eq_sum_Icc hs1, pow_one]
      rw [Finset.sum_congr rfl fun l _ => ha l, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun l => (coeff s D n 1 k : ℝ) / ((l : ℝ) + α)) k,
        Finset.sum_comm (s := range (k + 1))]
      simp only [Finset.mul_sum, Nat.cast_zero, zero_add, Nat.cast_succ, mul_one_div]
      ring
    have hzero : (rhoZero s D n j : ℝ) =
        -∑ k ∈ range (n + 1), (coeff s D n 1 k : ℝ) * ∑ l ∈ range k, 1 / ((l : ℝ) + 1 + α) -
          ∑ i ∈ Ioc 1 s, ∑ k ∈ range (n + 1),
            (coeff s D n i k : ℝ) * ∑ l ∈ range (k + 1), 1 / ((l : ℝ) + α) ^ i := by
      unfold rhoZero
      push_cast
      rw [← hαdef, Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_div, hcR, zero_div, zero_add,
        Finset.sum_comm (s := range (n + 1)) (t := Ioc 1 s)]
      ring
    have hsplit : ∑ i ∈ Ioc 1 s, (rho s D n i : ℂ) * HurwitzZeta.hurwitzZeta α i =
        ∑ i ∈ (Icc 3 s).filter Odd, (rho s D n i : ℂ) * HurwitzZeta.hurwitzZeta α i := by
      rw [← Finset.sum_filter_add_sum_filter_not (Ioc 1 s) Odd,
        Finset.sum_eq_zero (s := (Ioc 1 s).filter fun i => ¬Odd i), add_zero]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨r, hr⟩⟩; exact ⟨⟨by omega, h2⟩, ⟨r, hr⟩⟩
        · rintro ⟨⟨h1, h2⟩, ⟨r, hr⟩⟩; exact ⟨⟨by omega, h2⟩, ⟨r, hr⟩⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        rw [rho_eq_zero_of_even hD hs hsD hDn (Nat.not_odd_iff_even.1 hi.2)]
        simp
    rw [← hsplit]
    have hrho : ∀ i, (rho s D n i : ℂ) = ∑ k ∈ range (n + 1), (coeff s D n i k : ℂ) := fun i => by
      unfold rho; push_cast; rfl
    simp only [hrho, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← Complex.ofReal_ratCast, hzero]
    push_cast
    ring

/-- **Value of the Fischler–Sprang–Zudilin shifted series.** Let $s$, $D$, $n$ be natural numbers
with $D \ge 1$, $s$ odd, $s \ge 3D$ and $Dn$ even, let $j \in \{1, \dots, D\}$, and for real $t$ let

$$R_n(t) = D^{3Dn}\, n!^{\,s+1-3D}\,
  \frac{\prod_{j'=0}^{3Dn} (t - n + j'/D)}{\prod_{k=0}^{n} (t + k)^{s+1}}$$

with $s + 1 - 3D$ read as $0$ when $s + 1 < 3D$, $j'/D$ read as $0$ when $D = 0$, and the quotient
read as $0$ at its poles $t \in \{0, -1, \dots, -n\}$, let $a_{i,k}$ ($1 \le i \le s$,
$0 \le k \le n$) be its partial-fraction coefficients, the rational numbers with
$R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} (t + k)^{-i}$ for every real
$t \notin \{0, -1, \dots, -n\}$, and $a_{i,k} = 0$ for every other pair of indices. Let
$\rho_i = \sum_{k=0}^{n} a_{i,k}$ and
$\rho_{0,j} = -\sum_{k=0}^{n} \sum_{\ell=0}^{k} \sum_{i=1}^{s} a_{i,k} (\ell + j/D)^{-i}$. Then

$$\sum_{m=1}^{\infty} R_n\left(m + \frac{j}{D}\right) = \rho_{0,j} +
  \sum_{\substack{3 \le i \le s \\ i \text{ odd}}} \rho_i\, \zeta\left(i, \frac{j}{D}\right),$$

where $\zeta(i, \alpha) = \sum_{m=0}^{\infty} (m + \alpha)^{-i}$ is the Hurwitz zeta function.

Source: [Fischler, Sprang and Zudilin, *Many odd zeta values are irrational* (Lemma 1 and (1.2),
p. 4)][fischler2018oddzeta], which states it for positive $n$; the case $n = 0$ is derived here. -/
theorem linearForm_eq {s D n j : ℕ} (hD : 0 < D) (hs : Odd s) (hsD : 3 * D ≤ s)
    (hDn : Even (D * n)) (hj : 1 ≤ j) (hjD : j ≤ D) :
    (linearForm s D n j : ℂ) = (rhoZero s D n j : ℂ) +
      ∑ i ∈ (Icc 3 s).filter Odd,
        (rho s D n i : ℂ) * HurwitzZeta.hurwitzZeta (j / D : ℝ) i := by
  rw [linearForm, Complex.ofReal_tsum]
  exact (hasSum_linearForm hD hs hsD hDn hj hjD).tsum_eq

end FischlerSprangZudilin
