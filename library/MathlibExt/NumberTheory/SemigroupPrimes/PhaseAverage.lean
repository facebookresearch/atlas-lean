/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.RoughCounts

/-!
# Finite character sums of block polynomials

For a primitive additive character modulo positive `q`, sum over multiples
of each selected divisor. If `N` is divisible by `q` times the product of primes
up to `exp r`, the full expansion is exact on `(0,N]`. For `r ≥ 0` the rounding
terms in the truncated expansion also vanish on these intervals.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real

variable {q N K : ℕ} [NeZero q] {r A : ℝ} {ψ : AddChar (ZMod q) ℂ}

/-- The product of all primes at most `exp r`. -/
def primeProduct (r : ℝ) : ℕ := ∏ p ∈ primes r, p

/-- The interval length `N` is divisible by `q` times the product of all primes up to `exp r`. -/
def complete (r : ℝ) (q N : ℕ) := primeProduct r * q ∣ N

/-- Divisibility by the product of `q` and the primes up to `exp r` is decidable. -/
instance instDecidableComplete (r : ℝ) (q N : ℕ) : Decidable (complete r q N) := by
  unfold complete; infer_instance

/-- The rounding allowance is zero for a complete period and `q` otherwise. -/
def rounding (r : ℝ) (q N : ℕ) : ℝ := if complete r q N then 0 else q

private theorem rounding_nonneg (r : ℝ) (q N : ℕ) : 0 ≤ rounding r q N := by
  unfold rounding; split <;> positivity

/-- For every cutoff and interval length, the rounding allowance is at most `q`. -/
theorem rounding_le (r : ℝ) (q N : ℕ) : rounding r q N ≤ q := by
  unfold rounding; split <;> first | positivity | exact le_rfl

private theorem phase_atom (hψ : ψ.IsPrimitive) {t : Finset ℕ} (ht : t ⊆ primes r) (N : ℕ) :
    ‖(∑ n ∈ Ioc 0 N, (↑(∏ p ∈ t, -hit n p) : ℂ) * ψ n) -
      ↑((N : ℝ) * coefficient q t)‖ ≤ rounding r q N := by
  let D := ∏ p ∈ t, p
  have hp (p) (h : p ∈ t) := (mem_primes.mp (ht h)).2
  have hD : 0 < D := prod_pos fun p h => (hp p h).pos
  have ha : ‖(∑ n ∈ Ioc 0 N, if D ∣ n then ψ n else 0) -
      (if q ∣ D then (N : ℂ) / D else 0)‖ ≤ rounding r q N := by
    unfold rounding
    by_cases h : complete r q N
    · rw [ite_eq_left h]
      have hd : D * q ∣ N := dvd_trans (mul_dvd_mul_right
        (prod_dvd_prod_of_subset _ _ _ ht) q) h
      rw [phase_multiples_exact hψ N hD hd, sub_self, norm_zero]
    · rw [ite_eq_right h]; exact phase_multiples hψ N hD
  have he : (∑ n ∈ Ioc 0 N, (↑(∏ p ∈ t, -hit n p) : ℂ) * ψ n) -
      ↑((N : ℝ) * coefficient q t) =
      (-1 : ℂ) ^ t.card * ((∑ n ∈ Ioc 0 N, if D ∣ n then ψ n else 0) -
        (if q ∣ D then (N : ℂ) / D else 0)) := by
    rw [mul_sub, mul_sum]
    congr 1
    · refine sum_congr rfl fun n _ => ?_
      rw [prod_hit t hp]
      unfold D
      split <;> simp
    · rw [coefficient, prod_recip]
      unfold D
      split <;> push_cast <;> ring
  rw [he, norm_mul]
  simpa using ha

private theorem phase_sum {ι : Type*} (hψ : ψ.IsPrimitive) (s : Finset ι)
    (u : ι → Finset ℕ) (hu : ∀ i ∈ s, u i ⊆ primes r) (N : ℕ) :
    ‖(∑ n ∈ Ioc 0 N, (↑(∑ i ∈ s, ∏ p ∈ u i, -hit n p) : ℂ) * ψ n) -
      ↑((N : ℝ) * ∑ i ∈ s, coefficient q (u i))‖ ≤ s.card * rounding r q N := by
  simp only [Complex.ofReal_sum, sum_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hb := sum_le_sum (s := s) (fun i hi => phase_atom hψ (hu i hi) N)
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, sum_const, nsmul_eq_mul] using hb

/-- Sum the coefficients at modulus `q` of the unions of the selected subsets in the expansion for
the upper polynomial or the specified correction at cutoff `r` and parameter `K`. -/
def mainTerm (r : ℝ) (K q : ℕ) (e : Option (Fin (depth r))) :=
  ∑ t ∈ expansion (blocks r) K e, coefficient q (univ.biUnion t)

/-- For `r ≥ 0` and a primitive additive character modulo positive `q`, the sum over `(0,N]` of
the character times a block term on divisibility indicators differs from `N` times its main term
by at most `exp (4 * (K + 1) * r) * rounding r q N` in norm. -/
theorem phase_block (hψ : ψ.IsPrimitive) (hr : 0 ≤ r) (K N : ℕ)
    (e : Option (Fin (depth r))) :
    ‖(∑ n ∈ Ioc 0 N, (blockTerm (blocks r) K e (hit n) : ℂ) * ψ n) -
      ↑((N : ℝ) * mainTerm r K q e)‖ ≤
      exp (4 * (K + 1 : ℝ) * r) * rounding r q N := by
  simp_rw [blockTerm_expansion _ K (blocks_disjoint hr)]
  refine (phase_sum hψ _ _ ?_ N).trans (mul_le_mul_of_nonneg_right
    (expansion_card K hr e) (rounding_nonneg _ _ _))
  intro t ht p hp
  rw [← blocks_union hr]
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨i, hi, (expansion_subset _ _ ht i).1 h⟩

/-- If `N` is divisible by positive `q` times the product of primes up to `exp r`, the sum of a
primitive additive character modulo `q` over `sifted r N` is `N` times the sum of the coefficients
at `q` of all subsets of these primes. -/
theorem full_period (hψ : ψ.IsPrimitive) (h : complete r q N) :
    (∑ n ∈ sifted r N, ψ n) =
      ↑((N : ℝ) * ∑ t ∈ (primes r).powerset, coefficient q t) := by
  have ha := phase_sum hψ (primes r).powerset id (fun _ ht => mem_powerset.mp ht) N
  have he (n : ℕ) (hn : 0 < n) : (∑ t ∈ (primes r).powerset, ∏ p ∈ id t, -hit n p) =
      if n.IsRough ⌊exp r⌋₊ then (1 : ℝ) else 0 := by
    rw [← density_hit r hn]
    simp only [id_eq, ← prod_one_add, density, sub_eq_add_neg]
  simp only [rounding, h, ↓reduceIte, mul_zero, norm_le_zero_iff, sub_eq_zero] at ha
  refine Eq.trans ?_ ha
  rw [sifted, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rw [he n (mem_Ioc.mp hn).1]
  split <;> simp

private theorem block_average (hr : 0 ≤ r) (K N : ℕ) (e : Option (Fin (depth r))) :
    |(∑ n ∈ Ioc 0 N, blockTerm (blocks r) K e (hit n)) -
      N * blockTerm (blocks r) K e recip| ≤
      exp (4 * (K + 1 : ℝ) * r) * rounding r 1 N := by
  have h : (1 : AddChar (ZMod 1) ℂ).IsPrimitive :=
    fun _ hn => (hn (Subsingleton.elim _ _)).elim
  have ha := phase_block h hr K N e
  have he : mainTerm r K 1 e = blockTerm (blocks r) K e recip := by
    simp only [mainTerm, coefficient_one, blockTerm_expansion _ K (blocks_disjoint hr)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_sum]
  simpa only [he, one_apply, mul_one] using ha

/-- For `r ≥ 0`, the sum on `(0,N]` of the remainder on divisibility indicators is at most `N`
times the remainder at reciprocal weights plus
`depth r * exp (4 * (K + 1) * r) * rounding r 1 N`. -/
theorem remainder_average (hr : 0 ≤ r) (K N : ℕ) :
    ∑ n ∈ Ioc 0 N, remainder (blocks r) K (hit n) ≤
      N * remainder (blocks r) K recip +
        depth r * (exp (4 * (K + 1 : ℝ) * r) * rounding r 1 N) := by
  unfold remainder
  rw [sum_comm, mul_sum, ← sub_le_iff_le_add', ← sum_sub_distrib]
  have h := sum_le_sum (s := univ) fun i _ => (abs_le.mp (block_average hr K N (some i))).2
  simpa only [blockTerm, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using h

end MetaMathlibExt.SemigroupPrimes
