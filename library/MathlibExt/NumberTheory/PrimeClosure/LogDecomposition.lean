/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.RoughFourier
public import MathlibExt.NumberTheory.RoughNumbers
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Splitting rough numbers into factors

For `N > 0` and sieve threshold `Y ≥ 0`, apply the divisor sum of the von Mangoldt function to
rough numbers through `N`. One factor equal to one gives the prime-power sum. Keep the other
terms in a bilinear sum. The prime powers that are not primes cost at most `ψ(N) - ϑ(N)` in
the first sum.
-/

open Finset Real
open ArithmeticFunction hiding log
open scoped FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

/-- Membership in the sifted initial interval agrees with `Nat.IsRough`
and the upper bound `N`. -/
public theorem mem_rough {N n : ℕ} {Y : ℝ} :
    n ∈ rough N Y ↔ n.IsRough ⌊Y⌋₊ ∧ n ≤ N := by
  rw [rough, sift, mem_filter, mem_Ico, Nat.lt_succ_iff, ← disjoint_iff_inter_eq_empty]
  constructor
  · rintro ⟨⟨hn, hn'⟩, h⟩
    refine ⟨⟨(Nat.ne_of_gt hn), fun p hp hd => lt_of_not_ge fun hle => ?_⟩, hn'⟩
    exact disjoint_left.mp h (Nat.mem_primesLE.mpr ⟨hle, hp⟩)
      (Nat.mem_primeFactors.mpr ⟨hp, hd, (Nat.ne_of_gt hn)⟩)
  · rintro ⟨h, hn⟩
    refine ⟨⟨h.pos, hn⟩, disjoint_left.mpr fun p hp hp' => ?_⟩
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact (h.lt_of_prime_dvd hpr (Nat.mem_primeFactors.mp hp').2.1).not_ge hle

/-- Every nonunit `⌊Y⌋₊`-rough number exceeds `Y`, by
`Nat.IsRough.lt_of_prime_dvd` applied to its least prime factor. -/
public theorem rough_lt {n : ℕ} {Y : ℝ} (hn : n.IsRough ⌊Y⌋₊) (h : n ≠ 1) :
    Y < n := Nat.lt_of_floor_lt ((hn.lt_of_prime_dvd (Nat.minFac_prime h)
      (Nat.minFac_dvd n)).trans_le (Nat.minFac_le hn.pos))

/-- The logarithmically weighted Fourier sum over primes through `N`. -/
@[expose] public noncomputable def primeSum (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ p ∈ N.primesLE, (log p : ℂ) * (𝐞 (θ * p) : ℂ)

/-- Bilinear phase on a set of ordered pairs, with the von Mangoldt
weight on the first coordinate. -/
@[expose] public noncomputable def pairSum (W : Finset (ℕ × ℕ)) (θ : ℝ) : ℂ :=
  ∑ z ∈ W, (Λ z.1 : ℂ) * (𝐞 (θ * (z.1 * z.2 : ℕ)) : ℂ)

/-- For `N > 0`, a bound `E` on the norm of the sum of `f` over
`Y`-rough numbers through each `m ≤ N` yields a bound of `2 E log N`
through `N` with log weights, by partial summation. -/
public theorem log_rough {N : ℕ} (hn : 0 < N) (Y : ℝ) (f : ℕ → ℂ) {E : ℝ}
    (h : ∀ m ≤ N, ‖∑ n ∈ rough m Y, f n‖ ≤ E) :
    ‖∑ n ∈ rough N Y, (log n : ℂ) * f n‖ ≤ 2 * log N * E := by
  let d (m : ℕ) := log (m + 1) - log m
  have hd (m : ℕ) (hm : 0 < m) : 0 ≤ d m := sub_nonneg.mpr
    (log_le_log (by positivity) (by linarith))
  have ht {n : ℕ} (h : n ≤ N) : ∑ m ∈ Ico n N, d m = log N - log n := by
    simpa [d] using sum_Ico_sub (fun i => log i) h
  have h₁ : ∑ m ∈ Ico 1 N, d m = log N := by simpa using ht hn
  have he : (∑ n ∈ rough N Y, (log n : ℂ) * f n) =
      (log N : ℂ) * (∑ n ∈ rough N Y, f n) -
        ∑ m ∈ Ico 1 N, (d m : ℂ) * ∑ n ∈ rough m Y, f n := by
    rw [eq_sub_iff_add_eq, mul_sum]
    have hm (m : ℕ) (hm : m ∈ Ico 1 N) : rough m Y = (rough N Y).filter (· ≤ m) := by
      ext n
      simp only [mem_filter, mem_rough]
      have := (mem_Ico.mp hm).2
      grind
    rw [sum_congr (s₁ := Ico 1 N) rfl
      (g := fun m => (d m : ℂ) * ∑ n ∈ rough N Y with n ≤ m, f n)
      (fun m h => by rw [hm m h])]
    simp_rw [sum_filter, mul_sum, mul_ite_zero]
    rw [sum_comm (s := Ico 1 N), ← sum_add_distrib]
    refine sum_congr rfl fun n hn' => ?_
    obtain ⟨hn₁, hn₂⟩ := mem_rough.mp hn'
    have hs : (Ico 1 N).filter (n ≤ ·) = Ico n N := by
      ext m
      simp only [mem_filter, mem_Ico]
      have := hn₁.pos
      omega
    rw [← sum_filter, hs, ← sum_mul, ← Complex.ofReal_sum, ht hn₂]
    push_cast
    ring
  rw [he]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (log_nonneg (by exact_mod_cast hn))]
  have hh : ‖∑ m ∈ Ico 1 N, (d m : ℂ) * ∑ n ∈ rough m Y, f n‖ ≤ log N * E := by
    rw [← h₁, sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun m hm => ?_)
    have h₀ := hd m (mem_Ico.mp hm).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (h m (mem_Ico.mp hm).2.le) h₀
  linarith [mul_le_mul_of_nonneg_left (h N le_rfl) (log_nonneg (by exact_mod_cast hn :
    (1 : ℝ) ≤ N))]

/-- A set of ordered pairs of nonunit rough numbers covers all such
pairs of product at most `N` and includes none of product above `G`. -/
@[expose] public def Covers (W : Finset (ℕ × ℕ)) (N G : ℕ) (Y : ℝ) : Prop :=
  (∀ z ∈ W, z.1 ≠ 1 ∧ z.2 ≠ 1 ∧ z.1 * z.2 ∈ rough G Y) ∧
  ∀ z : ℕ × ℕ, z.1 ≠ 1 → z.2 ≠ 1 → z.1 * z.2 ∈ rough N Y → z ∈ W

variable {N G : ℕ} {Y : ℝ} {W : Finset (ℕ × ℕ)}

private def fiber (W : Finset (ℕ × ℕ)) (n : ℕ) := W.filter fun z => z.1 * z.2 = n

private theorem fiber_bounds (h : Covers W N G Y) (n : ℕ) (hn : n ∈ rough G Y) :
    (∑ z ∈ fiber W n, Λ z.1) ≤ log n - Λ n ∧
    (n ∈ rough N Y → (∑ z ∈ fiber W n, Λ z.1) = log n - Λ n) := by
  have hn₀ := (mem_rough.mp hn).1.ne_zero
  have hs : fiber W n ⊆ n.divisorsAntidiagonal.erase (n, 1) := by
    intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun hf => (h.1 z hz).2.1 (congr_arg Prod.snd hf),
      Nat.mem_divisorsAntidiagonal.mpr ⟨he, hn₀⟩⟩
  have he : (∑ z ∈ n.divisorsAntidiagonal.erase (n, 1), Λ z.1) = log n - Λ n := by
    rw [eq_sub_iff_add_eq]
    exact (sum_erase_add _ (fun z : ℕ × ℕ => Λ z.1)
      (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn₀⟩)).trans
      ((Nat.sum_divisorsAntidiagonal (fun i _ => Λ i)).trans vonMangoldt_sum)
  rw [← he]
  refine ⟨sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg),
    fun hn' => sum_subset hs ?_⟩
  rintro ⟨d, m⟩ hz hnot
  obtain ⟨hne, hh⟩ := mem_erase.mp hz
  have hdm : d * m = n := (Nat.mem_divisorsAntidiagonal.mp hh).1
  by_cases hd : d = 1
  · simp [hd]
  have hm : m ≠ 1 := by
    intro hm
    rw [hm, mul_one] at hdm
    exact hne (Prod.ext hdm hm)
  exact (hnot (mem_filter.mpr ⟨h.2 (d, m) hd hm (hdm.symm ▸ hn'), hdm⟩)).elim

private theorem pair_approx (h : Covers W N G Y) (hg : N ≤ G) (θ : ℝ) :
    ‖pairSum W θ - ∑ n ∈ rough N Y, ((log n - Λ n : ℝ) : ℂ) * (𝐞 (θ * n) : ℂ)‖ ≤
      ((rough G Y \ rough N Y).card : ℝ) * log G := by
  let c (n : ℕ) := ∑ z ∈ fiber W n, Λ z.1
  let f (n : ℕ) := (c n : ℂ) * (𝐞 (θ * n) : ℂ)
  have he : pairSum W θ = ∑ n ∈ rough G Y, f n := by
    unfold pairSum
    rw [← sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1 * z.2)
      (fun z hz => (h.1 z hz).2.2)]
    refine sum_congr rfl fun n _ => ?_
    unfold f c fiber
    rw [Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  have hs : rough N Y ⊆ rough G Y := by
    intro n hn
    exact mem_rough.mpr (And.imp_right (fun h => h.trans hg) (mem_rough.mp hn))
  have hf : (∑ n ∈ rough N Y, ((log n - Λ n : ℝ) : ℂ) * (𝐞 (θ * n) : ℂ)) =
      ∑ n ∈ rough N Y, f n := by
    refine sum_congr rfl fun n hn => ?_
    rw [← (fiber_bounds h n (hs hn)).2 hn]
  rw [he, hf, ← sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => log G) (fun n hn => ?_)).trans
    (by simp))
  have hn' := (mem_sdiff.mp hn).1
  obtain ⟨hr, hl⟩ := mem_rough.mp hn'
  have hc : 0 ≤ c n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Circle.norm_coe, mul_one]
  exact (fiber_bounds h n hn').1.trans ((sub_le_self _ vonMangoldt_nonneg).trans
    (log_le_log (by exact_mod_cast hr.pos) (by exact_mod_cast hl)))

private theorem prime_approx (hy : 0 ≤ Y) (θ : ℝ) :
    ‖primeSum N θ - ∑ n ∈ rough N Y, (Λ n : ℂ) * (𝐞 (θ * n) : ℂ)‖ ≤
      log 4 * Y + (Chebyshev.psi N - Chebyshev.theta N) := by
  let f (n : ℕ) := (Λ n : ℂ) * (𝐞 (θ * n) : ℂ)
  have hf (n : ℕ) : ‖f n‖ = Λ n := by
    simp [f, Real.norm_of_nonneg vonMangoldt_nonneg]
  have he : primeSum N θ = ∑ n ∈ N.primesLE, f n :=
    sum_congr rfl fun n hn => by unfold f; rw [vonMangoldt_apply_prime (Nat.mem_primesLE.mp hn).2]
  have hs : (rough N Y).filter Nat.Prime ⊆ N.primesLE := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_rough.mp hp).2, hp'⟩
  have h₁ : N.primesLE \ (rough N Y).filter Nat.Prime ⊆ ⌊Y⌋₊.primesLE := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    obtain ⟨h₁, h₂⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun ht => hn (mem_filter.mpr
      ⟨mem_rough.mpr ⟨h₂.isRough_iff.mpr ht, h₁⟩, h₂⟩), h₂⟩
  have h₂ : (rough N Y).filter (fun n => ¬n.Prime) ⊆
      (Ioc 0 N).filter (fun n => ¬n.Prime) := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_rough.mp hp).1.pos, (mem_rough.mp hp).2⟩, hp'⟩
  rw [he, ← sum_filter_add_sum_filter_not (rough N Y) Nat.Prime f, ← sub_sub,
    ← sum_sdiff_eq_sub hs, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le ..).trans ?_
    simp_rw [hf]
    refine (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    refine le_trans (le_of_eq ?_) (Chebyshev.theta_le_log4_mul_x hy)
    rw [Chebyshev.theta_eq_sum_primesLE]
    exact sum_congr rfl fun _ hp => vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2
  · refine (norm_sum_le ..).trans ?_
    simp_rw [hf]
    exact sum_le_sum_of_subset_of_nonneg h₂ (fun _ _ _ => vonMangoldt_nonneg)

/-- For `1 ≤ N ≤ G` and a nonnegative sieve threshold `Y`, a cover `W` of
the nonunit rough factor pairs and a bound `E` on the unweighted
Fourier sums over rough prefixes through each `m ≤ N` control the
log-weighted prime sum at the same frequency. The error for excess
pairs is bounded by `log G` times the count of rough numbers in `(N,G]`. -/
public theorem prime_decomposition (hn : 0 < N) (hg : N ≤ G) (hy : 0 ≤ Y)
    (h : Covers W N G Y) (θ : ℝ) {E : ℝ}
    (he : ∀ m ≤ N, ‖∑ n ∈ rough m Y, (𝐞 (θ * n) : ℂ)‖ ≤ E) :
    ‖primeSum N θ‖ ≤
      log 4 * Y + (Chebyshev.psi N - Chebyshev.theta N) + 2 * log N * E +
      ((rough G Y \ rough N Y).card : ℝ) * log G + ‖pairSum W θ‖ := by
  have h₁ := prime_approx (N := N) hy θ
  have h₂ := pair_approx h hg θ
  have h₃ := log_rough hn Y (fun n => (𝐞 (θ * n) : ℂ)) he
  simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib] at h₂
  have aux (a b c d : ℂ) : ‖a‖ ≤ ‖a - b‖ + ‖c‖ + ‖d - (c - b)‖ + ‖d‖ := by
    calc
      _ = ‖a - b + c + (d - (c - b)) - d‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le ..).trans (add_le_add_left
        ((norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)) _)
  exact (aux _ _ _ _).trans (add_le_add (add_le_add (add_le_add h₁ h₃) h₂) le_rfl)

end MathlibExt.NumberTheory.PrimeClosure
