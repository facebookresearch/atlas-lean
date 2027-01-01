/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
import MathlibExt.NumberTheory.CompletelyAdditiveHeightMeinardusAsymptotic

/-!
# Meinardus asymptotics for the levels of a height function

For a height function $H$, let $\pi_k$ be the number of primes of height $k$ and $N_n$ the number
of positive integers of height $n$. Counting the triples $(m, p, j)$ with $m \ge 1$, $H(m) = n$,
$p$ prime, $j \ge 1$ and $p^j \mid m$ in two ways, each with weight $H(p)$, gives
$n N_n = \sum_{d=1}^{n} \bigl(\sum_{k \mid d} k \pi_k\bigr) N_{n-d}$.
This is the recurrence defining the weighted partition coefficients with weights $\pi_k$.
When the weights satisfy Meinardus' hypotheses with positive exponent and residue,
Meinardus' theorem for those coefficients gives the asymptotics of $N_n$.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers

open Finset

variable {H : ℕ → ℕ}

private lemma card_level_zero (hH : IsHeightFunction H) :
    Nat.card {m : ℕ // 0 < m ∧ H m = 0} = 1 := by
  rw [heightLevel_card_eq_multipartitions hH]
  simp

private lemma level_finite (hH : IsHeightFunction H) (n : ℕ) :
    {m : ℕ | 0 < m ∧ H m = n}.Finite := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Nat.finite_of_card_ne_zero ((card_level_zero hH).trans_ne one_ne_zero)
    rw [heightLevel_eq_products_union_primes hH hn]
    refine .union (((Set.finite_Icc 1 (n / 2)).biUnion fun ℓ hℓ =>
      (hH.finite_primes ℓ hℓ.1).image2 (· * ·) (ih (n - ℓ) ?_)).subset ?_) (hH.finite_primes n hn)
    · have := hℓ.1
      omega
    · rintro _ ⟨ℓ, h1, h2, p, m, hp, hpℓ, hm, hmℓ, rfl⟩
      exact Set.mem_biUnion (x := ℓ) ⟨h1, h2⟩ ⟨p, ⟨hp, hpℓ⟩, m, ⟨hm, hmℓ⟩, rfl⟩

private lemma height_eq_sum (hH : IsCompletelyAdditiveNat H) {m : ℕ} (hm : 0 < m) :
    H m = ∑ p ∈ m.primeFactors, m.factorization p * H p := by
  induction m using induction_on_primes with
  | zero => omega
  | one => simp [hH.map_one]
  | prime_mul p a hp ih =>
    have ha := Nat.pos_of_mul_pos_left hm
    have h := isCompletelyAdditiveNat_additiveOfPrimeValues H p a hp.pos ha
    rw [additiveOfPrimeValues_prime _ hp] at h
    exact (hH p a hp.pos ha).trans ((congrArg _ (ih ha)).trans h.symm)

private lemma height_pow_mul (hH : IsCompletelyAdditiveNat H) {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (j : ℕ) : H (p ^ j * m) = j * H p + H m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, hH p _ hp (by positivity), ih]
    ring

-- For a height function `H`, sum the heights of the positive integers of height `n`, counting
-- `H p` for each prime power `p ^ j` dividing the integer with `j ≥ 1`. For fixed prime `p`
-- and `j ≥ 1` with `d = j * H p ≤ n`, the multiples of `p ^ j` at this level are exactly the
-- products of `p ^ j` with the positive integers of height `n - d`.
private lemma mul_card_level (hH : IsHeightFunction H) (n : ℕ) :
    n * Nat.card {m : ℕ // 0 < m ∧ H m = n} =
      ∑ d ∈ Icc 1 n, (∑ k ∈ d.divisors, k * {p : ℕ | p.Prime ∧ H p = k}.ncard) *
        Nat.card {m : ℕ // 0 < m ∧ H m = n - d} := by
  let s (n : ℕ) : Finset ℕ := (level_finite hH n).toFinset
  have hs (n m : ℕ) : m ∈ s n ↔ 0 < m ∧ H m = n := Set.Finite.mem_toFinset _
  have hN (n : ℕ) : Nat.card {m : ℕ // 0 < m ∧ H m = n} = #(s n) := Nat.subtype_card _ (hs n)
  have hπ (k : ℕ) : {p : ℕ | p.Prime ∧ H p = k}.ncard = #{p ∈ s k | p.Prime} :=
    (Set.ncard_ofPred _).trans (Nat.subtype_card _ fun p => by
      rw [mem_filter, hs]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩)
  simp only [hN, hπ]
  calc n * #(s n) = ∑ m ∈ s n, ∑ p ∈ m.primeFactors, ∑ _j ∈ Icc 1 (m.factorization p), H p := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        refine sum_congr rfl fun m hm => ?_
        obtain ⟨hm0, rfl⟩ := (hs n m).mp hm
        simpa using height_eq_sum hH.additive hm0
    _ = ∑ d ∈ Icc 1 n, ∑ k ∈ d.divisors, ∑ p ∈ s k with p.Prime, ∑ _m ∈ s (n - d), k := by
        simp only [sum_sigma']
        refine sum_nbij' (fun ⟨m, p, j⟩ => ⟨j * H p, H p, p, m / p ^ j⟩)
          (fun ⟨d, k, p, m⟩ => ⟨p ^ (d / k) * m, p, d / k⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
          simp only [Sigma.forall, mem_sigma, mem_Icc, mem_filter, hs, Nat.mem_divisors,
            Nat.mem_primeFactors]
        · rintro m p j ⟨⟨hm, hn⟩, ⟨hp, -, -⟩, hj, hv⟩
          obtain ⟨a, rfl⟩ := (hp.pow_dvd_iff_le_factorization hm.ne').mpr hv
          have ha := Nat.pos_of_mul_pos_left hm
          have hd := Nat.mul_pos hj (hH.prime_pos p hp)
          rw [height_pow_mul hH.additive hp.pos ha] at hn
          rw [Nat.mul_div_cancel_left a (pow_pos hp.pos j)]
          exact ⟨⟨hd, by omega⟩, ⟨dvd_mul_left _ _, hd.ne'⟩, ⟨⟨hp.pos, trivial⟩, hp⟩, ha, by omega⟩
        · rintro _ _ p m ⟨⟨-, hdn⟩, ⟨⟨j, rfl⟩, hd⟩, ⟨⟨-, rfl⟩, hp⟩, hm, hmn⟩
          have hj := right_ne_zero_of_mul hd
          have h0 := Nat.mul_pos (pow_pos hp.pos j) hm
          rw [Nat.mul_div_cancel_left j (hH.prime_pos p hp), height_pow_mul hH.additive hp.pos hm]
          exact ⟨⟨h0, by rw [hmn, mul_comm]; omega⟩,
            ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self p hj) m, h0.ne'⟩, Nat.one_le_iff_ne_zero.mpr hj,
            (hp.pow_dvd_iff_le_factorization h0.ne').mp (dvd_mul_right _ m)⟩
        · rintro m p j ⟨-, ⟨hp, -, hm⟩, -, hv⟩
          rw [Nat.mul_div_cancel j (hH.prime_pos p hp),
            Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization hm).mpr hv)]
        · rintro d _ p m ⟨-, ⟨hk, -⟩, ⟨⟨-, rfl⟩, hp⟩, -⟩
          rw [Nat.div_mul_cancel hk, Nat.mul_div_cancel_left m (pow_pos hp.pos _)]
    _ = _ := by simp [sum_mul, mul_assoc, mul_left_comm, mul_comm (#(s _))]

-- For a height function `H`, the weighted partition coefficients of its prime profile count
-- the positive integers at each height.
private lemma card_level_eq (hH : IsHeightFunction H) (n : ℕ) :
    (Nat.card {m : ℕ // 0 < m ∧ H m = n} : ℝ) =
      weightedPartitionCoeff (fun k => ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · rw [card_level_zero hH, weightedPartitionCoeff_zero, Nat.cast_one]
    have h := congrArg (Nat.cast (R := ℝ)) (mul_card_level hH (n + 1))
    push_cast at h
    rw [weightedPartitionCoeff, eq_div_iff (by positivity), mul_comm, h,
      ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, sum_range]
    refine sum_congr rfl fun m _ => ?_
    rw [← ih (n - m) (by omega), add_comm 1 m.1, Nat.add_sub_add_right]

end Helpers

/-- **Meinardus asymptotics for the levels of a height function.** Let $H$ be a height function,
for $k \ge 0$ let $\pi_k$ be the number of primes $p$ with $H(p) = k$, and for $n \ge 0$ let $N_n$
be the number of integers $m \ge 1$ with $H(m) = n$. Let $\alpha > 0$ and $C > 0$ be real numbers
and suppose that the weights $(\pi_k)$ satisfy Meinardus' hypotheses with exponent $\alpha$,
residue $C$ and some continuation $G$. Put
$C_2 = (1 + 1/\alpha)\bigl(C\,\Gamma(\alpha + 1)\,\zeta(\alpha + 1)\bigr)^{1/(\alpha+1)}$. Then
there are real numbers $C_1 > 0$ and $\kappa$ with
$N_n \sim C_1 n^{\kappa} \exp\bigl(C_2 n^{\alpha/(\alpha+1)}\bigr)$ as $n \to \infty$, and
$\log N_n \sim C_2 n^{\alpha/(\alpha+1)}$ as $n \to \infty$.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Theorem 4 (`integers-2026-A116-thm-4`). -/
public theorem heightLevel_card_meinardus {H : ℕ → ℕ} (hH : IsHeightFunction H)
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C) {G : ℂ → ℂ}
    (hM : MeinardusHypotheses (fun k => ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ)) α C G) :
    let C₂ := (1 + 1 / α) *
      (C * Real.Gamma (α + 1) * (riemannZeta (α + 1)).re) ^ (1 / (α + 1))
    (∃ C₁ κ : ℝ, 0 < C₁ ∧ Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (Nat.card {m : ℕ // 0 < m ∧ H m = n} : ℝ))
      (fun n : ℕ => C₁ * (n : ℝ) ^ κ * Real.exp (C₂ * (n : ℝ) ^ (α / (α + 1))))) ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => Real.log (Nat.card {m : ℕ // 0 < m ∧ H m = n} : ℝ))
        (fun n : ℕ => C₂ * (n : ℝ) ^ (α / (α + 1))) := by
  have h2 := hH.prime_pos 2 Nat.prime_two
  have hπ : ∃ k, 1 ≤ k ∧ ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ) ≠ 0 :=
    ⟨H 2, h2, Nat.cast_ne_zero.mpr
      ((Set.ncard_pos (hH.finite_primes _ h2)).mpr ⟨2, Nat.prime_two, rfl⟩).ne'⟩
  obtain ⟨⟨C₁, hC₁, h⟩, hlog⟩ := meinardus_asymptotic (fun _ => Nat.cast_nonneg _) hπ hα hC hM
  simp only [← card_level_eq hH] at h hlog
  exact ⟨⟨C₁, _, hC₁, h⟩, hlog⟩

end

end MetaMathlibExt
