/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.List.GetD
public import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerIdeal
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Elementary symmetric congruences from deep power-sum congruences

Newton's recurrence gives a differential equation for the signed elementary symmetric series.
A power-sum difference of `d * c` contributes a factor `exp(-c T^d)` to its solution.
We construct that factor directly in the original ring: the divided-power condition supplies
its coefficients, and additive torsion-freeness makes them satisfy the exponential recurrence.
-/

open scoped Polynomial

namespace MetaMathlibExt

@[expose] public section

/-- **Elementary symmetric functions of a polynomial.** Let $P$ be a polynomial of degree $d$ over
a commutative ring, with $d = 0$ for $P = 0$. For a natural number $n$, $e_n(P)$ is $(-1)^n$ times
the coefficient of $X^{d - n}$ in $P$ if $n \le d$, and $0$ if $n > d$. In particular
$e_0(P) = 1$ when $P$ is monic.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
noncomputable def polyElemSymm {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) : A :=
  if n ≤ P.natDegree then (-1) ^ n * P.coeff (P.natDegree - n) else 0

/-- **The zeroth elementary symmetric function of a monic polynomial.** For every monic
polynomial $P$ over a commutative ring, $e_0(P) = 1$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyElemSymm_zero {A : Type*} [CommRing A] {P : A[X]} (hP : P.Monic) :
    polyElemSymm P 0 = 1 := by
  simp [polyElemSymm, hP.coeff_natDegree]

-- The list `[p_0, …, p_n]` of the first power sums of a polynomial, built by Newton's identities
-- from the list for `n - 1`; `polyPowerSum` reads its last entry.
noncomputable def polyPowerSumList {A : Type*} [CommRing A] (P : A[X]) : ℕ → List A
  | 0 => [(P.natDegree : A)]
  | n + 1 => polyPowerSumList P n ++
      [(-1) ^ n * ((n + 1 : ℕ) : A) * polyElemSymm P (n + 1) +
        ∑ i : Fin n, (-1) ^ (i : ℕ) * polyElemSymm P (i + 1) *
          (polyPowerSumList P n).getD (n - i) 0]

/-- **Power sums of a polynomial.** For a polynomial $P$ over a commutative ring $A$, with
elementary symmetric functions $e_i = e_i(P)$, the power sums $p_n = p_n(P) \in A$ are defined
recursively: $p_0$ is the degree of $P$ as a natural number ($0$ for $P = 0$), and for
$n \ge 1$ Newton's identity holds:

$$p_n = \sum_{i=1}^{n-1} (-1)^{i-1} e_i\, p_{n-i} + (-1)^{n-1} n\, e_n.$$

If $P$ is monic and $P = (X - \alpha_1) \cdots (X - \alpha_d)$, then
$p_n = \alpha_1^n + \cdots + \alpha_d^n$ for every $n$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Sections 2.1 and 3.2 (Newton's identities,
Macdonald I.2.11'). -/
noncomputable def polyPowerSum {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) : A :=
  (polyPowerSumList P n).getD n 0

-- The list of power sums `[p_0, …, p_n]` has `n + 1` entries.
theorem polyPowerSumList_length {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) :
    (polyPowerSumList P n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polyPowerSumList, List.length_append, ih]
    rfl

-- Extending the list of power sums keeps its earlier entries.
theorem polyPowerSumList_getD_succ {A : Type*} [CommRing A] (P : A[X]) (n k : ℕ) (hk : k ≤ n) :
    (polyPowerSumList P (n + 1)).getD k 0 = (polyPowerSumList P n).getD k 0 := by
  rw [polyPowerSumList]
  exact List.getD_append _ _ _ _ ((polyPowerSumList_length P n).symm ▸ Nat.lt_succ_of_le hk)

-- Each entry of the list of power sums is the corresponding power sum.
theorem polyPowerSumList_getD {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) :
    ∀ k, k ≤ n → (polyPowerSumList P n).getD k 0 = polyPowerSum P k := by
  induction n with
  | zero =>
    intro k hk
    rw [Nat.le_zero.mp hk]
    rfl
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with h | h
    · rw [polyPowerSumList_getD_succ P n k (Nat.lt_succ_iff.mp h)]
      exact ih k (Nat.lt_succ_iff.mp h)
    · rw [h]
      rfl

/-- **Newton's recurrence for the power sums of a polynomial.** For every polynomial $P$ over a
commutative ring and every $n \ge 0$, writing $e_i = e_i(P)$ and $p_i = p_i(P)$ for the
elementary symmetric functions and power sums of $P$,

$$p_{n+1} = (-1)^n (n+1)\, e_{n+1} + \sum_{i=0}^{n-1} (-1)^i e_{i+1}\, p_{n-i}.$$

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2 (Newton's identities). -/
theorem polyPowerSum_succ {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) :
    polyPowerSum P (n + 1) = (-1) ^ n * ((n + 1 : ℕ) : A) * polyElemSymm P (n + 1) +
      ∑ i : Fin n, (-1) ^ (i : ℕ) * polyElemSymm P (i + 1) * polyPowerSum P (n - i) := by
  have hlen : (polyPowerSumList P n).length ≤ n + 1 := (polyPowerSumList_length P n).le
  rw [polyPowerSum, polyPowerSumList, List.getD_append_right _ _ _ _ hlen,
    polyPowerSumList_length P n, Nat.sub_self]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [polyPowerSumList_getD P n (n - i) (Nat.sub_le n i)]

end

open Finset PowerSeries

private noncomputable def elemSeries {A : Type*} [CommRing A] (P : A[X]) : PowerSeries A :=
  .mk fun n => (-1) ^ n * polyElemSymm P n

private noncomputable def negSums {A : Type*} [CommRing A] (P : A[X]) : PowerSeries A :=
  .mk fun n => -polyPowerSum P (n + 1)

-- The logarithmic derivative identity, without inverting a power series.
private theorem derivative_elemSeries {A : Type*} [CommRing A] {P : A[X]} (hP : P.Monic) :
    derivative (elemSeries P) = elemSeries P * negSums P := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (elemSeries P) * coeff j (negSums P)) n, sum_range_succ']
  have hs : (∑ i ∈ range n, coeff (i + 1) (elemSeries P) * coeff (n - (i + 1)) (negSums P)) =
      ∑ i : Fin n, (-1) ^ (i : ℕ) * polyElemSymm P (i + 1) * polyPowerSum P (n - i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      (-1 : A) ^ i * polyElemSymm P (i + 1) * polyPowerSum P (n - i))]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have he : n - (i + 1) + 1 = n - i := by omega
    simp only [elemSeries, negSums, coeff_mk, he, pow_succ]
    ring
  rw [hs]
  simp only [elemSeries, negSums, coeff_mk, tsub_zero, pow_zero, polyElemSymm_zero hP, one_mul,
    polyPowerSum_succ P n, Nat.cast_succ, pow_succ]
  ring

-- Both coefficient recurrences only require cancellation of positive natural scalars.
private abbrev NatCastCancel (A : Type*) [CommRing A] : Prop :=
  ∀ n : ℕ, n ≠ 0 → Function.Injective (fun x : A => (n : A) * x)

private theorem cancel_nat {A : Type*} [CommRing A] [IsAddTorsionFree A] {n : ℕ} (hn : n ≠ 0)
    {x y : A} (h : (n : A) * x = (n : A) * y) : x = y := by
  obtain ⟨hinj⟩ := ‹IsAddTorsionFree A›
  exact hinj hn (show AddCommute x y from add_comm x y) (by simpa only [nsmul_eq_mul] using h)

private theorem coeff_single_mul {A : Type*} [CommRing A] (d n : ℕ) (a : A) (F : PowerSeries A) :
    coeff n (monomial d a * F) = if d ≤ n then a * coeff (n - d) F else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (monomial d a) * coeff j F) n]
  simp [coeff_monomial, ite_mul]

-- The sparse series exp(a T^(k+1)) has constant term one and reduces to one modulo I.
private theorem exists_exp_factor {A : Type*} [CommRing A] (cancel : NatCastCancel A)
    {I : Ideal A} (hI : IsDividedPowerIdeal I) {a : A} (ha : a ∈ I) (k : ℕ) :
    ∃ F : PowerSeries A, constantCoeff F = 1 ∧ map (Ideal.Quotient.mk I) F = 1 ∧
      derivative F = monomial k (((k + 1 : ℕ) : A) * a) * F := by
  have ex (j : ℕ) : ∃ b : A, (j = 0 → b = 1) ∧ (0 < j → b ∈ I) ∧
      (j.factorial : A) * b = a ^ j := by
    cases j with
    | zero => exact ⟨1, fun _ => rfl, by omega, by simp⟩
    | succ j =>
      obtain ⟨b, hb, he⟩ := hI a ha (j + 1) (Nat.succ_pos _)
      exact ⟨b, by omega, fun _ => hb, he.symm⟩
  choose b hb0 hbI hb using ex
  have step (j : ℕ) : ((j + 1 : ℕ) : A) * b (j + 1) = a * b j := by
    apply cancel j.factorial (Nat.factorial_ne_zero j)
    calc
      _ = ((j + 1).factorial : A) * b (j + 1) := by rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ = _ := by rw [hb, pow_succ, ← hb j]; ring
  let d := k + 1
  have hd : 0 < d := Nat.succ_pos _
  let F : PowerSeries A := .mk fun n => if d ∣ n then b (n / d) else 0
  refine ⟨F, by simp [F, hb0 0 rfl], ?_, ?_⟩
  · apply PowerSeries.ext
    intro n
    rw [coeff_map, coeff_one]
    by_cases hn : n = 0
    · simp [hn, F, hb0 0 rfl]
    rw [ite_eq_right hn]
    by_cases hv : d ∣ n
    · simp only [F, coeff_mk, ite_eq_left hv]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (hbI _ (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hv) hd))
    · simp [F, hv]
  · apply PowerSeries.ext
    intro n
    rw [coeff_derivative, coeff_single_mul]
    by_cases hk : k ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have hs : k + m + 1 = d + m := by dsimp [d]; omega
      simp only [F, coeff_mk, hs]
      by_cases hm : d ∣ m
      · obtain ⟨j, rfl⟩ := hm
        have hj : d + d * j = d * (j + 1) := by ring
        have he : ((k + d * j : ℕ) : A) + 1 = (d : A) * ((j + 1 : ℕ) : A) := by
          calc
            _ = ((k + d * j + 1 : ℕ) : A) := (Nat.cast_succ _).symm
            _ = _ := by rw [hs, hj, Nat.cast_mul]
        simp only [hj, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hd, he]
        change b (j + 1) * ((d : A) * _) = ((d : A) * a) * b j
        linear_combination (d : A) * step j
      · have hdm : ¬ d ∣ d + m := by simpa using hm
        simp [hm, hdm]
    · have hsmall : n + 1 < d := by dsimp [d]; omega
      have hnot : ¬ d ∣ n + 1 := fun h =>
        (Nat.not_le.mpr hsmall) (Nat.le_of_dvd (Nat.succ_pos _) h)
      simp [hk, F, hnot]

private theorem correction_series {A : Type*} [CommRing A] (cancel : NatCastCancel A)
    {I : Ideal A} (hI : IsDividedPowerIdeal I) (c : ℕ → A) (hc : ∀ i, c i ∈ I) (N : ℕ) :
    ∃ F : PowerSeries A, constantCoeff F = 1 ∧ map (Ideal.Quotient.mk I) F = 1 ∧
      derivative F = F * ∑ i ∈ range N, monomial i (((i + 1 : ℕ) : A) * c i) := by
  induction N with
  | zero => exact ⟨1, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨F, hF, hFI, hdF⟩ := ih
    obtain ⟨G, hG, hGI, hdG⟩ := exists_exp_factor cancel hI (hc n) n
    refine ⟨F * G, by simp [hF, hG], by simp [hFI, hGI], ?_⟩
    rw [Derivation.leibniz, sum_range_succ, hdF, hdG]
    simp only [smul_eq_mul]
    ring

private theorem coeff_eq_of_derivative {A : Type*} [CommRing A] (cancel : NatCastCancel A)
    {F G U V : PowerSeries A} (hF : derivative F = F * U) (hG : derivative G = G * V)
    (h0 : constantCoeff F = constantCoeff G) {N : ℕ} (hUV : ∀ i < N, coeff i U = coeff i V) :
    ∀ i ≤ N, coeff i F = coeff i G := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ i =>
      have hp : coeff i (F * U) = coeff i (G * V) := by
        rw [coeff_mul, coeff_mul]
        refine sum_congr rfl fun j hj => ?_
        have he := mem_antidiagonal.mp hj
        rw [ih j.1 (by omega) (by omega), hUV j.2 (by omega)]
      have he := (congrArg (coeff i) hF).trans (hp.trans (congrArg (coeff i) hG).symm)
      rw [coeff_derivative, coeff_derivative] at he
      apply cancel (i + 1) (Nat.succ_ne_zero i)
      simpa only [Nat.cast_succ, mul_comm] using he

-- The integral argument works without a prime or a prime-to-p unit hypothesis.
private theorem elemSymm_sub_mem_of_deep_congruences
    {A : Type*} [CommRing A] (cancel : NatCastCancel A)
    {I : Ideal A} (hI : IsDividedPowerIdeal I) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    {N : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ N → ∃ c ∈ I, polyPowerSum P n - polyPowerSum Q n = (n : A) * c) :
    ∀ n, 1 ≤ n → n ≤ N → polyElemSymm P n - polyElemSymm Q n ∈ I := by
  have ex (i : ℕ) : ∃ a ∈ I, i < N → -polyPowerSum P (i + 1) =
      -polyPowerSum Q (i + 1) + ((i + 1 : ℕ) : A) * a := by
    by_cases hi : i < N
    · obtain ⟨b, hb, he⟩ := h (i + 1) (Nat.succ_pos _) (by omega)
      exact ⟨-b, I.neg_mem hb, fun _ => by linear_combination -he⟩
    · exact ⟨0, I.zero_mem, fun hlt => (hi hlt).elim⟩
  choose c hc he using ex
  let S : PowerSeries A := ∑ i ∈ range N, monomial i (((i + 1 : ℕ) : A) * c i)
  obtain ⟨F, hF0, hFI, hdF⟩ := correction_series cancel hI c hc N
  change derivative F = F * S at hdF
  have hd : derivative (elemSeries Q * F) = (elemSeries Q * F) * (negSums Q + S) := by
    rw [Derivation.leibniz, derivative_elemSeries hQ, hdF]
    simp only [smul_eq_mul]
    ring
  have hcoeff (i : ℕ) (hi : i < N) : coeff i (negSums P) = coeff i (negSums Q + S) := by
    simpa [negSums, S, coeff_monomial, hi] using he i hi
  have h0 : constantCoeff (elemSeries P) = constantCoeff (elemSeries Q * F) := by
    simp [elemSeries, hF0, polyElemSymm_zero hP, polyElemSymm_zero hQ]
  have hmap : map (Ideal.Quotient.mk I) (elemSeries Q * F) = map (Ideal.Quotient.mk I)
      (elemSeries Q) := by rw [map_mul, hFI, mul_one]
  intro n _ hn
  have heq := coeff_eq_of_derivative cancel (derivative_elemSeries hP) hd h0 hcoeff n hn
  have hm := congrArg (coeff n) hmap
  simp only [coeff_map] at hm
  rw [← heq] at hm
  have hs : (-1 : A) ^ n * (polyElemSymm P n - polyElemSymm Q n) ∈ I := by
    simpa only [elemSeries, coeff_mk, mul_sub] using Ideal.Quotient.eq.mp hm
  simpa only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] using
    I.mul_mem_left ((-1 : A) ^ n) hs

/-- **Power-sum congruences imply elementary symmetric congruences.** Let $p$ be a prime and $A$ a
torsion-free commutative ring in which every natural number not divisible by $p$ is a unit (a
torsion-free $\mathbb{Z}_{(p)}$-algebra). Let $\mathfrak{a}$ be a divided-power ideal of $A$, let
$P, Q \in A[X]$ be monic and let $N$ be a natural number. Suppose that for every $n$ with
$1 \le n \le N$ there is $c \in \mathfrak{a}$ with $p_n(P) - p_n(Q) = n c$, that is,
$p_n(P) \equiv p_n(Q) \pmod{n \mathfrak{a}}$. Then $e_n(P) - e_n(Q) \in \mathfrak{a}$ for every $n$
with $1 \le n \le N$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Proposition 13 (`integers-2024-A46-prop-13`). -/
public theorem polyElemSymm_sub_mem_of_polyPowerSum_sub_mem {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [IsAddTorsionFree A] (hA : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : A))
    {I : Ideal A} (hI : IsDividedPowerIdeal I) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    {N : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ N → ∃ c ∈ I, polyPowerSum P n - polyPowerSum Q n = (n : A) * c) :
    ∀ n, 1 ≤ n → n ≤ N → polyElemSymm P n - polyElemSymm Q n ∈ I := by
  refine elemSymm_sub_mem_of_deep_congruences ?_ hI hP hQ h
  intro n hn x y hxy
  by_cases hpn : p ∣ n
  · exact cancel_nat hn hxy
  · exact (hA n hpn).mul_left_cancel hxy

end MetaMathlibExt
