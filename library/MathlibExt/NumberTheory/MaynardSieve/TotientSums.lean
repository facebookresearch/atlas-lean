/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sums of `1/φ(u)` over squarefree `u` coprime to `W`

For natural numbers `W` and `M` this module studies
`A_W(M) = ∑_{u ≤ M} μ(u)² 1_{(u, W) = 1} / φ(u)` and
`T_W(M) = ∑_{2 ≤ s ≤ M} μ(s)² 1_{(s, W) = 1} / φ(s)²`, which carry the main terms and the errors
of Maynard's sieve.

## Main results

* `exists_abs_sqfreeTotientSum_sub_le`: `A_W(M) = (φ(W)/W) log M + O_W(1)`.
* `sqfreeTotientSqTail_primorial_le`: `T_W(M) ≤ 4/D₀` for `W = ∏_{p ≤ D₀} p` with `D₀ ≥ 2`.
* `sum_sqfreeWeight_multiples_le`: the part of `A_W(M)` carried by the multiples of `d`.
* `sum_inv_totient_le`: `∑_{t ≤ M} 1/φ(t) ≤ e² (1 + log M)`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology

/-- The weight `1/φ(u)` on squarefree `u` coprime to `W`, and `0` elsewhere. -/
noncomputable def sqfreeWeight (W u : ℕ) : ℝ :=
  if Squarefree u ∧ Nat.Coprime u W then 1 / (Nat.totient u : ℝ) else 0

/-- The sum `A_W(M) = ∑_{1 ≤ u ≤ M} μ(u)² 1_{(u, W) = 1} / φ(u)`. -/
noncomputable def sqfreeTotientSum (W M : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 M, sqfreeWeight W u

/-- The sum `T_W(M) = ∑_{2 ≤ s ≤ M} μ(s)² 1_{(s, W) = 1} / φ(s)²`. -/
noncomputable def sqfreeTotientSqTail (W M : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 2 M, sqfreeWeight W s ^ 2

theorem sqfreeWeight_nonneg (W u : ℕ) : 0 ≤ sqfreeWeight W u := by
  unfold sqfreeWeight
  split_ifs
  · positivity
  · exact le_rfl

/-- **The weights `μ(u)² 1_{(u, W) = 1} / φ(u)` are multiplicative.** -/
private theorem sqfreeWeight_mul (W : ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    sqfreeWeight W (m * n) = sqfreeWeight W m * sqfreeWeight W n := by
  unfold sqfreeWeight
  by_cases h : Squarefree (m * n) ∧ Nat.Coprime (m * n) W
  · have hm : Squarefree m ∧ Nat.Coprime m W :=
      ⟨h.1.of_mul_left, Nat.Coprime.coprime_mul_right h.2⟩
    have hn : Squarefree n ∧ Nat.Coprime n W :=
      ⟨h.1.of_mul_right, Nat.Coprime.coprime_mul_left h.2⟩
    rw [ite_eq_left h, ite_eq_left hm, ite_eq_left hn, Nat.totient_mul hmn]
    push_cast
    rw [one_div_mul_one_div]
  · rw [ite_eq_right h]
    by_cases hm : Squarefree m ∧ Nat.Coprime m W
    · by_cases hn : Squarefree n ∧ Nat.Coprime n W
      · exact absurd ⟨(Nat.squarefree_mul hmn).mpr ⟨hm.1, hn.1⟩,
          Nat.coprime_mul_iff_left.mpr ⟨hm.2, hn.2⟩⟩ h
      · rw [ite_eq_right hn, mul_zero]
    · rw [ite_eq_right hm, zero_mul]

theorem sqfreeWeight_one (W : ℕ) : sqfreeWeight W 1 = 1 := by
  simp [sqfreeWeight]

/-- **`sqfreeWeight` at a prime.** -/
private theorem sqfreeWeight_prime (W : ℕ) {p : ℕ} (hp : p.Prime) :
    sqfreeWeight W p = if p ∣ W then 0 else 1 / ((p : ℝ) - 1) := by
  unfold sqfreeWeight
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases h : p ∣ W
  · rw [ite_eq_left h, ite_eq_right]
    exact fun h' => (Nat.Prime.coprime_iff_not_dvd hp).mp h'.2 h
  · rw [ite_eq_right h, ite_eq_left ⟨hp.squarefree, (Nat.Prime.coprime_iff_not_dvd hp).mpr h⟩]

/-- **`sqfreeWeight` at higher prime powers.** -/
private theorem sqfreeWeight_prime_pow (W : ℕ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 2 ≤ j) :
    sqfreeWeight W (p ^ j) = 0 := by
  unfold sqfreeWeight
  refine ite_eq_right fun h => ?_
  have h2 : p * p ∣ p ^ j := by
    rw [← sq]; exact pow_dvd_pow p hj
  exact hp.one_lt.ne' (Nat.isUnit_iff.mp (h.1 p h2))

/- `φ(s) = ∏_{p ∣ s} (p - 1)` for squarefree `s`. -/
theorem totient_eq_prod_primeFactors_of_squarefree {s : ℕ} (hs : Squarefree s) :
    (Nat.totient s : ℝ) = ∏ p ∈ s.primeFactors, ((p : ℝ) - 1) := by
  have hs0 : s ≠ 0 := hs.ne_zero
  rw [Nat.totient_eq_prod_factorization hs0, Finsupp.prod, Nat.support_factorization]
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h1 : s.factorization p = 1 := by
    have hle := (Nat.squarefree_iff_factorization_le_one hs0).mp hs p
    have hpos : 0 < s.factorization p :=
      (Nat.Prime.factorization_pos_of_dvd hp' hs0 (Nat.dvd_of_mem_primeFactors hp))
    omega
  rw [h1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hp'.one_le, Nat.cast_one]

/- `n/φ(n) = ∏_{p ∣ n} (1 + 1/(p - 1))` for `n ≠ 0`. -/
theorem self_div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / Nat.totient n = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hcast : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hφ : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp1 : ∀ p ∈ n.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    have : (1 : ℝ) < p := by exact_mod_cast this
    linarith
  have hprod1 : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := Finset.prod_pos hp1
  rw [div_eq_iff hφ.ne']
  have e : ∀ p ∈ n.primeFactors, 1 + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have := hp1 p hp
    field_simp
    ring
  rw [Finset.prod_congr rfl e, Finset.prod_div_distrib]
  field_simp
  linarith [hcast]

/-- **A tail of `∑ 1/n²`.** For `D ≥ 2`, `∑_{D ≤ n < D + M} 1/n² ≤ 1/(D - 1)`. -/
private theorem sum_inv_sq_Ico_le {D : ℕ} (hD : 2 ≤ D) (M : ℕ) :
    ∑ n ∈ Finset.Ico D (D + M), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((D : ℝ) - 1) := by
  have h : Finset.Ico D (D + M) = Finset.Ioc (D - 1) (D - 1 + M) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have h1 := sum_Ioc_inv_sq_le_sub (α := ℝ) (show D - 1 ≠ 0 by omega) (Nat.le_add_right (D - 1) M)
  rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one] at h1
  simp only [h, one_div]
  exact h1.trans (sub_le_self _ (by positivity))

/-- **`∑ 1/n² ≤ 2`.** For every `M`, `∑_{1 ≤ n < M} 1/n² ≤ 2`. -/
private theorem sum_inv_sq_Ico_one_le (M : ℕ) :
    ∑ n ∈ Finset.Ico 1 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  have h : Finset.Ico 1 M = Finset.Ioo 0 M := by
    ext n
    simp [Nat.succ_le_iff]
  simpa [h] using sum_Ioo_inv_sq_le (α := ℝ) 0 M

/- An Euler product bound for sums over rough squarefree numbers. For `x ≥ 0`,
`∑_s ∏_{p ∣ s} x(p) ≤ exp(∑_{D₀ < p ≤ M} x(p)) - 1`, where `s` runs over the squarefree integers
`2 ≤ s ≤ M` coprime to every prime `p ≤ D₀`. -/
theorem sum_rough_squarefree_prod_le (D₀ M : ℕ) {x : ℕ → ℝ} (hx0 : ∀ p, 0 ≤ x p) :
    ∑ s ∈ (Finset.Icc 2 M).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D₀)),
        ∏ p ∈ s.primeFactors, x p ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 M).filter (fun p => p.Prime ∧ D₀ < p), x p) - 1 := by
  classical
  set Ps := (Finset.Icc 1 M).filter fun p => p.Prime ∧ D₀ < p with hPs
  set S := (Finset.Icc 2 M).filter fun s => Squarefree s ∧ Nat.Coprime s (primorial D₀) with hS
  have hsub : ∀ s ∈ S, s.primeFactors ∈ Ps.powerset.erase ∅ := by
    intro s hs
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs2, hsM⟩, hsq, hcop⟩ := hs
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr fun p hp => ?_⟩
    · intro h
      rw [Nat.primeFactors_eq_empty] at h
      omega
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      rw [hPs, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hpp.one_le, le_trans (Nat.le_of_dvd (by omega) hpd) hsM⟩, hpp, ?_⟩
      by_contra hle
      push Not at hle
      have : p ∣ primorial D₀ := (hpp.dvd_primorial_iff).mpr hle
      have hcp : Nat.Coprime p (primorial D₀) := Nat.Coprime.coprime_dvd_left hpd hcop
      exact hpp.one_lt.ne' (hcp.eq_one_of_dvd this)
  have hinj : Set.InjOn Nat.primeFactors (S : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, hS, Finset.mem_filter] at ha hb
    rw [← Nat.prod_primeFactors_of_squarefree ha.2.1, ← Nat.prod_primeFactors_of_squarefree hb.2.1,
      hab]
  rw [← Finset.sum_image (f := fun t => ∏ p ∈ t, x p) hinj]
  calc ∑ t ∈ S.image Nat.primeFactors, ∏ p ∈ t, x p
      ≤ ∑ t ∈ Ps.powerset.erase ∅, ∏ p ∈ t, x p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ =>
          Finset.prod_nonneg fun p _ => hx0 p
        intro t ht
        rw [Finset.mem_image] at ht
        obtain ⟨s, hs, rfl⟩ := ht
        exact hsub s hs
    _ = ∏ p ∈ Ps, (1 + x p) - 1 := by
        rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset Ps), Finset.prod_one_add,
          Finset.prod_empty]
    _ ≤ Real.exp (∑ p ∈ Ps, x p) - 1 := by
        have := Real.prod_one_add_le_exp_sum Ps hx0
        linarith

/- `∑_{D₀ < p ≤ M} 1/(p - 1)² ≤ 1/(D₀ - 1)`, the sum over primes `p`, for `D₀ ≥ 2`. -/
theorem sum_primes_inv_sub_one_sq_le {D₀ : ℕ} (hD₀ : 2 ≤ D₀) (M : ℕ) :
    ∑ p ∈ (Finset.Icc 1 M).filter (fun p => p.Prime ∧ D₀ < p), 1 / ((p : ℝ) - 1) ^ 2 ≤
      1 / ((D₀ : ℝ) - 1) := by
  set Ps := (Finset.Icc 1 M).filter fun p => p.Prime ∧ D₀ < p with hPs
  have himg : ∑ p ∈ Ps, 1 / ((p : ℝ) - 1) ^ 2 =
      ∑ n ∈ Ps.image (fun p : ℕ => (p - 1 : ℕ)), (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [hPs, Finset.mem_filter] at hp
      rw [Nat.cast_sub hp.2.1.one_le, Nat.cast_one]
    · intro a ha b hb hab
      rw [Finset.mem_coe, hPs, Finset.mem_filter] at ha hb
      have := ha.2.1.one_le
      have := hb.2.1.one_le
      simp only at hab
      omega
  rw [himg]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => by positivity)
    (sum_inv_sq_Ico_le hD₀ M)
  intro n hn
  rw [Finset.mem_image] at hn
  obtain ⟨p, hp, rfl⟩ := hn
  rw [hPs, Finset.mem_filter, Finset.mem_Icc] at hp
  rw [Finset.mem_Ico]
  omega

/-- For `D₀ ≥ 2` and every `M`, the tail `sqfreeTotientSqTail (primorial D₀) M` is at most
`4 / D₀`, where `primorial D₀` is the product of the primes `p ≤ D₀`. -/
theorem sqfreeTotientSqTail_primorial_le {D₀ : ℕ} (hD₀ : 2 ≤ D₀) (M : ℕ) :
    sqfreeTotientSqTail (primorial D₀) M ≤ 4 / D₀ := by
  classical
  set x : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) ^ 2 with hx
  have hx0 : ∀ p, 0 ≤ x p := fun p => by positivity
  have hsum : sqfreeTotientSqTail (primorial D₀) M =
      ∑ s ∈ (Finset.Icc 2 M).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D₀)),
        ∏ p ∈ s.primeFactors, x p := by
    unfold sqfreeTotientSqTail
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    unfold sqfreeWeight
    split_ifs with h
    · rw [totient_eq_prod_primeFactors_of_squarefree h.1, hx]
      simp only
      rw [div_pow, one_pow, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [one_div]
    · simp
  have hD' : (2 : ℝ) ≤ D₀ := by exact_mod_cast hD₀
  have hxs := sum_primes_inv_sub_one_sq_le hD₀ M
  have hprod := sum_rough_squarefree_prod_le D₀ M hx0
  set E := ∑ p ∈ (Finset.Icc 1 M).filter (fun p => p.Prime ∧ D₀ < p), x p with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun p _ => hx0 p
  have hE1 : E ≤ 1 := hxs.trans (by rw [div_le_one (by linarith)]; linarith)
  rw [hsum]
  calc _ ≤ Real.exp E - 1 := hprod
    _ ≤ 2 * E := by
        have := Real.abs_exp_sub_one_le (x := E) (by rw [abs_of_nonneg hE0]; exact hE1)
        rw [abs_of_nonneg hE0] at this
        exact (le_abs_self _).trans this
    _ ≤ 2 * (1 / ((D₀ : ℝ) - 1)) := by gcongr
    _ ≤ 4 / D₀ := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith

/- The primes `p ≤ M` with `p ∤ W` contribute `∑ 1/(p - 1)²` to `T_W(M)`. -/
theorem sum_inv_sub_one_sq_le_sqfreeTotientSqTail (W M : ℕ) :
    ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ Nat.Coprime p W),
      (1 / ((p : ℝ) - 1)) ^ 2 ≤ sqfreeTotientSqTail W M := by
  unfold sqfreeTotientSqTail
  calc _ = ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ Nat.Coprime p W),
          sqfreeWeight W p ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp
        unfold sqfreeWeight
        rw [ite_eq_left ⟨hp.2.1.squarefree, hp.2.2⟩, Nat.totient_prime hp.2.1,
          Nat.cast_sub hp.2.1.one_le, Nat.cast_one]
    _ ≤ ∑ s ∈ Finset.Icc 2 M, sqfreeWeight W s ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => sq_nonneg _

/-- **Harmonic sums over multiples.** For `m ≥ 1`, `∑_{t ≤ M, m ∣ t} 1/t = (1/m) H_{⌊M/m⌋}`. -/
private theorem sum_inv_multiples_eq {m : ℕ} (hm : 0 < m) (M : ℕ) :
    ∑ t ∈ (Finset.Icc 1 M).filter (fun t => m ∣ t), (1 : ℝ) / t =
      1 / m * ((harmonic (M / m) : ℚ) : ℝ) := by
  have himg : (Finset.Icc 1 M).filter (fun t => m ∣ t) =
      (Finset.Icc 1 (M / m)).image (fun s => m * s) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, hM⟩, ⟨s, rfl⟩⟩
      refine ⟨s, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos s with h0 | h0
        · subst h0; simp at h1
        · exact h0
      · exact (Nat.le_div_iff_mul_le hm).mpr (by linarith [Nat.mul_comm m s])
    · rintro ⟨s, ⟨h1, hs⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm.ne' (by omega)), ?_⟩,
        dvd_mul_right _ _⟩
      have := (Nat.le_div_iff_mul_le hm).mp hs
      linarith [Nat.mul_comm m s]
  rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h),
    harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  rw [← one_div, one_div_mul_one_div]

/-- **Harmonic sums over multiples, bounded.** For `m ≥ 1`,
`∑_{t ≤ M, m ∣ t} 1/t ≤ (1/m)(1 + log M)`. -/
private theorem sum_inv_multiples_le {m : ℕ} (hm : 0 < m) (M : ℕ) :
    ∑ t ∈ (Finset.Icc 1 M).filter (fun t => m ∣ t), (1 : ℝ) / t ≤ 1 / m * (1 + Real.log M) := by
  rw [sum_inv_multiples_eq hm]
  refine mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log _).trans ?_) (by positivity)
  rcases Nat.eq_zero_or_pos (M / m) with h0 | h0
  · rw [h0]
    simpa using Real.log_natCast_nonneg M
  · have := Real.log_le_log (by exact_mod_cast h0 : (0 : ℝ) < ((M / m : ℕ) : ℝ))
      (by exact_mod_cast Nat.div_le_self M m : ((M / m : ℕ) : ℝ) ≤ M)
    linarith

/-- **Sums of `1/φ`.** For every `M`, `∑_{1 ≤ t ≤ M} 1/φ(t) ≤ e² (1 + log M)`. -/
theorem sum_inv_totient_le (M : ℕ) :
    ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / Nat.totient t ≤ Real.exp 2 * (1 + Real.log M) := by
  classical
  set P := (Finset.Icc 1 M).filter Nat.Prime with hP
  set x : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) with hx
  have hx0 : ∀ p ∈ P, 0 ≤ x p := fun p hp => by
    rw [hP, Finset.mem_filter] at hp
    have : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
    simp only [hx]
    exact div_nonneg zero_le_one (by linarith)
  have hlog0 : 0 ≤ 1 + Real.log M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; simp
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      linarith [Real.log_nonneg this]
  -- expand `n/φ(n)` as an Euler product
  have h1 : ∀ t ∈ Finset.Icc 1 M, (1 : ℝ) / Nat.totient t =
      ∑ S ∈ P.powerset, if S ⊆ t.primeFactors then (1 / (t : ℝ)) * ∏ p ∈ S, x p else 0 := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht0 : t ≠ 0 := by omega
    have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have hφ : (0 : ℝ) < Nat.totient t := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have e1 : (1 : ℝ) / Nat.totient t = 1 / (t : ℝ) * ((t : ℝ) / Nat.totient t) := by
      field_simp
    rw [e1, self_div_totient_eq_prod ht0, Finset.prod_one_add, Finset.mul_sum, ← Finset.sum_filter]
    have hfil : P.powerset.filter (fun S => S ⊆ t.primeFactors) = t.primeFactors.powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · exact fun h => h.2
      · intro hS
        refine ⟨fun p hp => ?_, hS⟩
        have hpt := hS hp
        rw [hP, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨(Nat.prime_of_mem_primeFactors hpt).one_le,
          le_trans (Nat.le_of_mem_primeFactors hpt) ht.2⟩, Nat.prime_of_mem_primeFactors hpt⟩
    rw [hfil]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  clear_value x
  have hS : ∀ S ∈ P.powerset, ∑ t ∈ Finset.Icc 1 M,
      (if S ⊆ t.primeFactors then (1 / (t : ℝ)) * ∏ p ∈ S, x p else 0) ≤
        (1 + Real.log M) * ∏ p ∈ S, (x p / p) := by
    intro S hSP
    rw [Finset.mem_powerset] at hSP
    have hSprime : ∀ p ∈ S, p.Prime := fun p hp => by
      have := hSP hp
      rw [hP, Finset.mem_filter] at this
      exact this.2
    set m := ∏ p ∈ S, p with hm
    have hm0 : 0 < m := Finset.prod_pos fun p hp => (hSprime p hp).pos
    have hxS : 0 ≤ ∏ p ∈ S, x p := Finset.prod_nonneg fun p hp => hx0 p (hSP hp)
    calc ∑ t ∈ Finset.Icc 1 M, (if S ⊆ t.primeFactors then (1 / (t : ℝ)) * ∏ p ∈ S, x p else 0)
        ≤ ∑ t ∈ Finset.Icc 1 M, (if m ∣ t then (1 / (t : ℝ)) * ∏ p ∈ S, x p else 0) := by
          refine Finset.sum_le_sum fun t ht => ?_
          by_cases h1 : S ⊆ t.primeFactors
          · have h2 : m ∣ t := by
              rw [hm]
              exact Finset.prod_primes_dvd t (fun p hp => (hSprime p hp).prime)
                fun p hp => Nat.dvd_of_mem_primeFactors (h1 hp)
            simp only [h1, h2, ite_true, le_refl]
          · by_cases h2 : m ∣ t
            · simp only [h1, h2, ite_true, ite_false]
              exact mul_nonneg (by positivity) hxS
            · simp only [h1, h2, ite_false, le_refl]
      _ = (∑ t ∈ (Finset.Icc 1 M).filter (fun t => m ∣ t), (1 : ℝ) / t) * ∏ p ∈ S, x p := by
          rw [Finset.sum_mul, Finset.sum_filter]
      _ ≤ (1 / m * (1 + Real.log M)) * ∏ p ∈ S, x p := by
          gcongr
          exact sum_inv_multiples_le hm0 M
      _ = (1 + Real.log M) * ∏ p ∈ S, (x p / p) := by
          rw [Finset.prod_div_distrib,
            show ((m : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) by rw [hm]; push_cast; rfl]
          ring
  have hsumx : ∑ p ∈ P, x p / p ≤ 2 := by
    have himg : ∑ p ∈ P, x p / p ≤
        ∑ n ∈ P.image (fun p : ℕ => (p - 1 : ℕ)), (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_le_sum fun p hp => ?_
        rw [hP, Finset.mem_filter] at hp
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
        simp only [hx]
        rw [Nat.cast_sub hp.2.one_le, Nat.cast_one]
        rw [div_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      · intro a ha b hb hab
        rw [Finset.mem_coe, hP, Finset.mem_filter] at ha hb
        have := ha.2.one_le
        have := hb.2.one_le
        simp only at hab
        omega
    refine himg.trans (le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => by
      positivity) (sum_inv_sq_Ico_one_le M))
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    rw [hP, Finset.mem_filter, Finset.mem_Icc] at hp
    have := hp.2.two_le
    rw [Finset.mem_Ico]
    omega
  calc ∑ S ∈ P.powerset, ∑ t ∈ Finset.Icc 1 M,
        (if S ⊆ t.primeFactors then (1 / (t : ℝ)) * ∏ p ∈ S, x p else 0)
      ≤ ∑ S ∈ P.powerset, (1 + Real.log M) * ∏ p ∈ S, (x p / p) := Finset.sum_le_sum hS
    _ = (1 + Real.log M) * ∏ p ∈ P, (1 + x p / p) := by
        rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ (1 + Real.log M) * Real.exp (∑ p ∈ P, x p / p) := by
        gcongr
        refine Real.prod_one_add_le_exp_sum P fun p => ?_
        rcases Nat.lt_or_ge p 2 with hp | hp
        · interval_cases p <;> simp [hx]
        · have : (2 : ℝ) ≤ p := by exact_mod_cast hp
          simp only [hx]
          exact div_nonneg (div_nonneg zero_le_one (by linarith)) (by linarith)
    _ ≤ (1 + Real.log M) * Real.exp 2 := by gcongr
    _ = Real.exp 2 * (1 + Real.log M) := by ring

/- `d ∑_{r ≤ M, d ∣ r, r squarefree} 1/φ(r) ≤ ∑_{n ≤ M} 1/φ(n)` for squarefree `d`. -/
theorem mul_sum_dvd_inv_totient_le {d M : ℕ} (hd : Squarefree d) :
    (d : ℝ) * ∑ r ∈ (Finset.Icc 1 M).filter (fun r => d ∣ r ∧ Squarefree r),
        (1 : ℝ) / Nat.totient r ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / Nat.totient n := by
  classical
  have hd0 : d ≠ 0 := hd.ne_zero
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  set Rs := (Finset.Icc 1 M).filter (fun r => d ∣ r ∧ Squarefree r) with hRs
  set Pw := d.primeFactors.powerset with hPw
  set g : ℕ × Finset ℕ → ℕ := fun x => (∏ p ∈ x.2, p) * (x.1 / d) with hg
  have hSprime : ∀ S ∈ Pw, ∀ p ∈ S, p.Prime := fun S hS p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
  have hSdvd : ∀ S ∈ Pw, (∏ p ∈ S, p) ∣ d := fun S hS =>
    Finset.prod_primes_dvd d (fun p hp => (hSprime S hS p hp).prime)
      fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
  have hstep : ∀ r ∈ Rs, (d : ℝ) * ((1 : ℝ) / Nat.totient r) =
      ∑ S ∈ Pw, (1 : ℝ) / Nat.totient (g (r, S)) := by
    intro r hr
    rw [hRs, Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hr1, hrM⟩, ⟨t, rfl⟩, hsq⟩ := hr
    have hcop : Nat.Coprime d t := Nat.coprime_of_squarefree_mul hsq
    have ht0 : t ≠ 0 := by rintro rfl; simp at hr1
    have hφd : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hdpos
    have hφt : (0 : ℝ) < Nat.totient t := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero ht0)
    simp only [hg, Nat.mul_div_cancel_left t hdpos]
    rw [Nat.totient_mul hcop]
    have e1 : (d : ℝ) * ((1 : ℝ) / ((Nat.totient d * Nat.totient t : ℕ) : ℝ)) =
        ((d : ℝ) / Nat.totient d) * (1 / Nat.totient t) := by
      push_cast; field_simp
    rw [e1, self_div_totient_eq_prod hd0, Finset.prod_one_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcopS : Nat.Coprime (∏ p ∈ S, p) t := Nat.Coprime.coprime_dvd_left (hSdvd S hS) hcop
    have hsqS : Squarefree (∏ p ∈ S, p) := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hSprime S hS p hp) (hSprime S hS q hq)).mpr hpq))
      fun p hp => (hSprime S hS p hp).squarefree
    rw [Nat.totient_mul hcopS]
    have hφS : (Nat.totient (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
      rw [totient_eq_prod_primeFactors_of_squarefree hsqS, Nat.primeFactors_prod (hSprime S hS)]
    push_cast
    rw [hφS, Finset.prod_div_distrib, Finset.prod_const_one]
    have hpos : (0 : ℝ) < ∏ p ∈ S, ((p : ℝ) - 1) := Finset.prod_pos fun p hp => by
      have : (1 : ℝ) < p := by exact_mod_cast (hSprime S hS p hp).one_lt
      linarith
    field_simp
  have hinj : Set.InjOn g ((Rs ×ˢ Pw : Finset (ℕ × Finset ℕ)) : Set (ℕ × Finset ℕ)) := by
    rintro ⟨r, S⟩ hx ⟨r', S'⟩ hy hxy
    rw [Finset.mem_coe, Finset.mem_product] at hx hy
    obtain ⟨hr, hS⟩ := hx
    obtain ⟨hr', hS'⟩ := hy
    rw [hRs, Finset.mem_filter] at hr hr'
    obtain ⟨-, ⟨t, rfl⟩, hsq⟩ := hr
    obtain ⟨-, ⟨t', rfl⟩, hsq'⟩ := hr'
    have hcop : Nat.Coprime t d := (Nat.coprime_of_squarefree_mul hsq).symm
    have hcop' : Nat.Coprime t' d := (Nat.coprime_of_squarefree_mul hsq').symm
    simp only [hg, Nat.mul_div_cancel_left _ hdpos] at hxy
    have hgcd : ∏ p ∈ S, p = ∏ p ∈ S', p := by
      have h1 := congrArg (fun n => Nat.gcd n d) hxy
      rw [Nat.Coprime.gcd_mul_right_cancel _ hcop, Nat.Coprime.gcd_mul_right_cancel _ hcop',
        Nat.gcd_eq_left (hSdvd S hS), Nat.gcd_eq_left (hSdvd S' hS')] at h1
      exact h1
    have hSS : S = S' := by
      rw [← Nat.primeFactors_prod (hSprime S hS), ← Nat.primeFactors_prod (hSprime S' hS'), hgcd]
    subst hSS
    have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSprime S hS p hp).pos
    have htt : t = t' := Nat.eq_of_mul_eq_mul_left hpos hxy
    rw [htt]
  calc (d : ℝ) * ∑ r ∈ Rs, (1 : ℝ) / Nat.totient r
      = ∑ r ∈ Rs, ∑ S ∈ Pw, (1 : ℝ) / Nat.totient (g (r, S)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hstep
    _ = ∑ x ∈ Rs ×ˢ Pw, (1 : ℝ) / Nat.totient (g x) := (Finset.sum_product' _ _ _).symm
    _ = ∑ n ∈ (Rs ×ˢ Pw).image g, (1 : ℝ) / Nat.totient n :=
        (Finset.sum_image (f := fun n => (1 : ℝ) / Nat.totient n) hinj).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / Nat.totient n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => by positivity
        intro n hn
        rw [Finset.mem_image] at hn
        obtain ⟨⟨r, S⟩, hx, rfl⟩ := hn
        rw [Finset.mem_product] at hx
        obtain ⟨hr, hS⟩ := hx
        rw [hRs, Finset.mem_filter, Finset.mem_Icc] at hr
        obtain ⟨⟨hr1, hrM⟩, ⟨t, rfl⟩, -⟩ := hr
        simp only [hg, Nat.mul_div_cancel_left _ hdpos]
        have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSprime S hS p hp).pos
        have hle : ∏ p ∈ S, p ≤ d := Nat.le_of_dvd hdpos (hSdvd S hS)
        have ht : 0 < t := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · subst h0; simp at hr1
          · exact h0
        rw [Finset.mem_Icc]
        exact ⟨Nat.mul_pos hpos ht, le_trans (Nat.mul_le_mul_right t hle) hrM⟩

/-- For `d ≥ 1`, the sum of `sqfreeWeight W v` over the multiples `v` of `d` in `[1, M]` is at most
`sqfreeWeight W d * sqfreeTotientSum W M`. -/
theorem sum_sqfreeWeight_multiples_le {W M d : ℕ} (hd : 0 < d) :
    ∑ v ∈ (Finset.Icc 1 M).filter (fun v => d ∣ v), sqfreeWeight W v ≤
      sqfreeWeight W d * sqfreeTotientSum W M := by
  classical
  have key : ∀ v ∈ (Finset.Icc 1 M).filter (fun v => d ∣ v),
      sqfreeWeight W v ≤ sqfreeWeight W d * sqfreeWeight W (v / d) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨w, rfl⟩ := hv.2
    rw [Nat.mul_div_cancel_left w hd]
    by_cases hsq : Squarefree (d * w)
    · rw [sqfreeWeight_mul W (Nat.coprime_of_squarefree_mul hsq)]
    · have : sqfreeWeight W (d * w) = 0 := ite_eq_right fun h => hsq h.1
      rw [this]
      exact mul_nonneg (sqfreeWeight_nonneg W d) (sqfreeWeight_nonneg W w)
  have hinj : Set.InjOn (fun v => v / d) (((Finset.Icc 1 M).filter (fun v => d ∣ v)) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    obtain ⟨a', rfl⟩ := ha.2
    obtain ⟨b', rfl⟩ := hb.2
    simp only [Nat.mul_div_cancel_left _ hd] at hab
    rw [hab]
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sqfreeWeight_nonneg W d)
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => sqfreeWeight_nonneg W w
  intro w hw
  rw [Finset.mem_image] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [Finset.mem_filter, Finset.mem_Icc] at hv
  obtain ⟨⟨hv1, hvM⟩, ⟨c, rfl⟩⟩ := hv
  rw [Nat.mul_div_cancel_left _ hd, Finset.mem_Icc]
  constructor
  · rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hv1
    · exact h0
  · exact le_trans (Nat.le_mul_of_pos_left c hd) hvM

/- `∑_{v ≤ M, p ∣ v} w(v) ≤ A_W(M) / (p - 1)` for a prime `p`, with `w = sqfreeWeight W`. -/
theorem sum_sqfreeWeight_dvd_le {W M p : ℕ} (hp : p.Prime) :
    ∑ v ∈ (Finset.Icc 1 M).filter (fun v => p ∣ v), sqfreeWeight W v ≤
      sqfreeTotientSum W M / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hA0 : 0 ≤ sqfreeTotientSum W M := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  have hle : sqfreeWeight W p ≤ 1 / ((p : ℝ) - 1) := by
    rw [sqfreeWeight_prime W hp]
    split_ifs
    · exact div_nonneg zero_le_one (by linarith)
    · exact le_rfl
  calc _ ≤ sqfreeWeight W p * sqfreeTotientSum W M := sum_sqfreeWeight_multiples_le hp.pos
    _ ≤ 1 / ((p : ℝ) - 1) * sqfreeTotientSum W M := mul_le_mul_of_nonneg_right hle hA0
    _ = sqfreeTotientSum W M / ((p : ℝ) - 1) := by ring

/-- The arithmetic function `u μ(u)² 1_{(u, W) = 1} / φ(u)`. -/
private noncomputable def sqfreeRatio (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun u => u * sqfreeWeight W u, by simp⟩

/-- **`u μ(u)² 1_{(u, W) = 1} / φ(u)` is multiplicative.** -/
private theorem isMultiplicative_sqfreeRatio (W : ℕ) : (sqfreeRatio W).IsMultiplicative := by
  refine ⟨by simp [sqfreeRatio, sqfreeWeight_one], fun {m n} hmn => ?_⟩
  simp only [sqfreeRatio, ArithmeticFunction.coe_mk]
  rw [sqfreeWeight_mul W hmn]
  push_cast
  ring

/-- The Möbius transform of `u μ(u)² 1_{(u, W) = 1} / φ(u)`. -/
private noncomputable def sqfreeRatioMoebius (W : ℕ) : ArithmeticFunction ℝ :=
  sqfreeRatio W * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

private theorem isMultiplicative_sqfreeRatioMoebius (W : ℕ) :
    (sqfreeRatioMoebius W).IsMultiplicative :=
  (isMultiplicative_sqfreeRatio W).mul ArithmeticFunction.isMultiplicative_moebius.intCast

/-- **Möbius inversion for `sqfreeRatio`.** -/
private theorem sum_divisors_sqfreeRatioMoebius (W n : ℕ) :
    ∑ d ∈ n.divisors, sqfreeRatioMoebius W d = n * sqfreeWeight W n := by
  have h : sqfreeRatioMoebius W * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      sqfreeRatio W := by
    rw [sqfreeRatioMoebius, mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  have := congrArg (fun f : ArithmeticFunction ℝ => f n) h
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at this
  rw [this]
  rfl

/-- **`sqfreeRatioMoebius` at prime powers, as a difference.** -/
private theorem sqfreeRatioMoebius_prime_pow_succ (W : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    sqfreeRatioMoebius W (p ^ (j + 1)) =
      ((p ^ (j + 1) : ℕ) : ℝ) * sqfreeWeight W (p ^ (j + 1)) -
        ((p ^ j : ℕ) : ℝ) * sqfreeWeight W (p ^ j) := by
  have h1 := sum_divisors_sqfreeRatioMoebius W (p ^ (j + 1))
  have h2 := sum_divisors_sqfreeRatioMoebius W (p ^ j)
  rw [Nat.sum_divisors_prime_pow hp] at h1 h2
  rw [Finset.sum_range_succ] at h1
  rw [← h1, ← h2]
  ring

/-- **`sqfreeRatioMoebius` at a prime.** -/
private theorem sqfreeRatioMoebius_prime (W : ℕ) {p : ℕ} (hp : p.Prime) :
    sqfreeRatioMoebius W p = if p ∣ W then -1 else 1 / ((p : ℝ) - 1) := by
  have h := sqfreeRatioMoebius_prime_pow_succ W hp 0
  simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, sqfreeWeight_one] at h
  rw [h, sqfreeWeight_prime W hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  split_ifs
  · ring
  · field_simp
    ring

/-- **`sqfreeRatioMoebius` at the square of a prime.** -/
private theorem sqfreeRatioMoebius_prime_sq (W : ℕ) {p : ℕ} (hp : p.Prime) :
    sqfreeRatioMoebius W (p ^ 2) = if p ∣ W then 0 else -((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := sqfreeRatioMoebius_prime_pow_succ W hp 1
  norm_num only at h
  rw [h, pow_one, sqfreeWeight_prime_pow W hp le_rfl, sqfreeWeight_prime W hp]
  split_ifs
  · ring
  · ring

/-- **`sqfreeRatioMoebius` at higher prime powers.** -/
private theorem sqfreeRatioMoebius_prime_pow (W : ℕ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 3 ≤ j) :
    sqfreeRatioMoebius W (p ^ j) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [sqfreeRatioMoebius_prime_pow_succ W hp i, sqfreeWeight_prime_pow W hp (by omega),
    sqfreeWeight_prime_pow W hp (by omega)]
  ring

/-- **Weighted absolute summability of `sqfreeRatioMoebius`.**
`∑_d |g(d)| d^{-3/4}` converges. -/
private theorem summable_abs_sqfreeRatioMoebius_mul_rpow {W : ℕ} (hW : 0 < W) :
    Summable fun d : ℕ => |sqfreeRatioMoebius W d| * (d : ℝ) ^ (-(3 / 4) : ℝ) := by
  classical
  set F : ℕ → ℝ := fun d => |sqfreeRatioMoebius W d| * (d : ℝ) ^ (-(3 / 4) : ℝ) with hF
  have hmul := isMultiplicative_sqfreeRatioMoebius W
  have hF0 : ∀ d, 0 ≤ F d := fun d => mul_nonneg (abs_nonneg _) (by positivity)
  have hF1 : F 1 = 1 := by simp [hF, hmul.1]
  have hFmul : ∀ {m n : ℕ}, Nat.Coprime m n → F (m * n) = F m * F n := by
    intro m n hmn
    simp only [hF]
    rw [hmul.2 hmn, abs_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hzero : ∀ p : ℕ, p.Prime → ∀ j ∉ Finset.range 3, F (p ^ j) = 0 := by
    intro p hp j hj
    rw [Finset.mem_range, not_lt] at hj
    simp only [hF, sqfreeRatioMoebius_prime_pow W hp hj, abs_zero, zero_mul]
  set b : ℕ → ℝ := fun p => 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ + if p ∣ W then 1 else 0 with hb
  have hb0 : ∀ p, 0 ≤ b p := fun p => by
    simp only [hb]
    split_ifs <;> positivity
  have hfac : ∀ p : ℕ, p.Prime → ∑' n : ℕ, F (p ^ n) ≤ 1 + b p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [tsum_eq_sum (hzero p hp), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, hF1, pow_one]
    have hinv : 1 / ((p : ℝ) - 1) ≤ 2 / p := by
      rw [div_le_div_iff₀ hp1 hp0]; linarith
    have hratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hp1]; linarith
    have h32 : ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ = (p : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_neg hp0.le]
    have hsq : ((p ^ 2 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) = (p : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      norm_num
    have h74 : 2 / (p : ℝ) * (p : ℝ) ^ (-(3 / 4) : ℝ) ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
      have : 2 / (p : ℝ) * (p : ℝ) ^ (-(3 / 4) : ℝ) = 2 * (p : ℝ) ^ (-(7 / 4) : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hp0]
        norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
    have hle1 : (p : ℝ) ^ (-(3 / 4) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hr0 : 0 ≤ (p : ℝ) ^ (-(3 / 4) : ℝ) := by positivity
    have hr1 : 0 ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
    simp only [hF, hb]
    rw [sqfreeRatioMoebius_prime W hp, sqfreeRatioMoebius_prime_sq W hp, hsq, h32]
    split_ifs with hpW
    · rw [abs_neg, abs_one, abs_zero, zero_mul, one_mul]
      linarith
    · rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have e1 : 1 / ((p : ℝ) - 1) * (p : ℝ) ^ (-(3 / 4) : ℝ) ≤
          2 / (p : ℝ) * (p : ℝ) ^ (-(3 / 4) : ℝ) := by gcongr
      have e2 : (p : ℝ) / ((p : ℝ) - 1) * (p : ℝ) ^ (-(3 / 2) : ℝ) ≤
          2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by gcongr
      linarith
  have hsum32 : Summable fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set K : ℝ := Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ + W) with hK
  refine summable_of_sum_range_le hF0 (c := K) fun N => ?_
  have hE := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum (f := F) hF1
    hFmul (fun {p} hp => (summable_of_ne_finset_zero (s := Finset.range 3) (fun j hj => by
      rw [hzero p hp j hj, norm_zero]))) N
  have hsub : ∑ i ∈ Finset.range N, F i ≤ ∑' m : N.smoothNumbers, F m := by
    have hsupp : ∑ i ∈ Finset.range N, F i = ∑ i ∈ (Finset.range N).erase 0, F i := by
      by_cases hN : 0 ∈ Finset.range N
      · rw [← Finset.add_sum_erase _ _ hN]
        simp [hF]
      · rw [Finset.erase_eq_of_notMem hN]
    rw [hsupp]
    have hmem : ∀ i ∈ (Finset.range N).erase 0, i ∈ N.smoothNumbers := fun i hi => by
      rw [Finset.mem_erase, Finset.mem_range] at hi
      exact Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hi.1) hi.2
    rw [← Finset.sum_subtype_of_mem F hmem]
    exact hE.2.summable.sum_le_tsum _ (fun i _ => hF0 i)
  calc ∑ i ∈ Finset.range N, F i ≤ ∑' m : N.smoothNumbers, F m := hsub
    _ = ∏ p ∈ N.primesBelow, ∑' n : ℕ, F (p ^ n) := hE.2.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, (1 + b p) :=
        Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun n => hF0 _)
          fun p hp => hfac p (Nat.prime_of_mem_primesBelow hp)
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, b p) := Real.prod_one_add_le_exp_sum _ hb0
    _ ≤ K := by
        rw [hK]
        refine Real.exp_le_exp.mpr ?_
        simp only [hb]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ p ∈ N.primesBelow, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
            ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          hsum32.sum_le_tsum _ (fun i _ => by positivity)
        have h2 : ∑ p ∈ N.primesBelow, (if p ∣ W then (1 : ℝ) else 0) ≤ W := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : (N.primesBelow.filter (· ∣ W)).card ≤ W := by
            calc (N.primesBelow.filter (· ∣ W)).card ≤ (Finset.Icc 1 W).card := by
                  refine Finset.card_le_card fun p hp => ?_
                  rw [Finset.mem_filter] at hp
                  rw [Finset.mem_Icc]
                  exact ⟨(Nat.prime_of_mem_primesBelow hp.1).one_le, Nat.le_of_dvd hW hp.2⟩
              _ = W := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
        linarith

/-- **`1 + log d ≤ 4 d^{1/4}`.** -/
private theorem one_add_log_le_rpow {d : ℕ} (hd : 1 ≤ d) :
    1 + Real.log d ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd0 (1 / 4))
  rw [Real.log_rpow hd0] at h
  linarith

/-- **Absolute summability of `g(d)/d` with a logarithmic weight.** -/
private theorem summable_sqfreeRatioMoebius_div_mul_log {W : ℕ} (hW : 0 < W) :
    Summable fun d : ℕ => |sqfreeRatioMoebius W d| / d * (1 + Real.log d) := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_abs_sqfreeRatioMoebius_mul_rpow hW).mul_left 4)
  · have := Real.log_natCast_nonneg d
    positivity
  · rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp
    · have hd0 : (0 : ℝ) < d := by exact_mod_cast h0
      have h1 := one_add_log_le_rpow h0
      have h2 : (d : ℝ) ^ (-(3 / 4) : ℝ) = (d : ℝ) ^ (1 / 4 : ℝ) / d := by
        rw [← Real.rpow_sub_one hd0.ne']; norm_num
      rw [h2]
      calc |sqfreeRatioMoebius W d| / d * (1 + Real.log d)
          ≤ |sqfreeRatioMoebius W d| / d * (4 * (d : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = 4 * (|sqfreeRatioMoebius W d| * ((d : ℝ) ^ (1 / 4 : ℝ) / d)) := by ring

/-- **Each term of `∑ g(d)/d` is dominated by its logarithmic weighting.** -/
private theorem abs_sqfreeRatioMoebius_div_le (W d : ℕ) :
    |sqfreeRatioMoebius W d / d| ≤ |sqfreeRatioMoebius W d| / d * (1 + Real.log d) := by
  rw [abs_div, Nat.abs_cast]
  have := Real.log_natCast_nonneg d
  exact le_mul_of_one_le_right (by positivity) (by linarith)

/-- **Absolute summability of `g(d)/d`.** -/
private theorem summable_norm_sqfreeRatioMoebius_div {W : ℕ} (hW : 0 < W) :
    Summable fun d : ℕ => ‖sqfreeRatioMoebius W d / d‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (abs_sqfreeRatioMoebius_div_le W)
    (summable_sqfreeRatioMoebius_div_mul_log hW)

/-- **The Euler product `∑_d g(d)/d = φ(W)/W`.** -/
private theorem tsum_sqfreeRatioMoebius_div {W : ℕ} (hW : 0 < W) :
    ∑' d : ℕ, sqfreeRatioMoebius W d / d = (Nat.totient W : ℝ) / W := by
  classical
  have hmul := isMultiplicative_sqfreeRatioMoebius W
  have hprod := EulerProduct.eulerProduct_hasProd (f := fun d : ℕ => sqfreeRatioMoebius W d / d)
    (by simp [hmul.1]) (fun {m n} hmn => by
      rw [hmul.2 hmn]; push_cast; rw [mul_div_mul_comm])
    (summable_norm_sqfreeRatioMoebius_div hW) (by simp)
  have hfac : ∀ p : Nat.Primes,
      ∑' e : ℕ, sqfreeRatioMoebius W ((p : ℕ) ^ e) / (((p : ℕ) ^ e : ℕ) : ℝ) =
        if (p : ℕ) ∣ W then 1 - ((p : ℕ) : ℝ)⁻¹ else 1 := by
    intro p
    have hp := p.2
    have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
    have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
    have hp10 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    rw [tsum_eq_sum (s := Finset.range 3) (fun j hj => by
        rw [Finset.mem_range, not_lt] at hj
        rw [sqfreeRatioMoebius_prime_pow W hp hj, zero_div]),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      hmul.1, sqfreeRatioMoebius_prime W hp, sqfreeRatioMoebius_prime_sq W hp]
    split_ifs
    · push_cast; field_simp; ring
    · push_cast; field_simp; ring
  have hprod2 : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ W then 1 - ((p : ℕ) : ℝ)⁻¹ else 1)
      (∏ p ∈ W.primeFactors.subtype Nat.Prime,
        if (p : ℕ) ∣ W then 1 - ((p : ℕ) : ℝ)⁻¹ else 1) := by
    refine hasProd_prod_of_ne_finset_one fun p hp => ?_
    exact ite_eq_right fun hpW => hp
      (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hpW, hW.ne'⟩))
  have heq := (hprod.congr_fun (fun p => (hfac p).symm)).unique hprod2
  rw [heq, Finset.prod_subtype_of_mem (fun p : ℕ => if p ∣ W then 1 - (p : ℝ)⁻¹ else 1)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have h1 : ∏ p ∈ W.primeFactors, (if p ∣ W then 1 - (p : ℝ)⁻¹ else 1) =
      ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => ite_eq_left (Nat.dvd_of_mem_primeFactors hp)
  have h2 := Nat.totient_eq_mul_prod_factors W
  have h3 : (Nat.totient W : ℝ) = W * ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast (K := ℝ)) h2
    push_cast at this
    exact this
  have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  rw [h1, h3]
  field_simp

/-- **`A_W` as a sum of harmonic numbers.** `A_W(M) = ∑_{d ≤ M} (g(d)/d) H_{⌊M/d⌋}`. -/
private theorem sqfreeTotientSum_eq_sum_harmonic (W M : ℕ) :
    sqfreeTotientSum W M =
      ∑ d ∈ Finset.Icc 1 M, sqfreeRatioMoebius W d / d * ((harmonic (M / d) : ℚ) : ℝ) := by
  classical
  unfold sqfreeTotientSum
  have h1 : ∀ u ∈ Finset.Icc 1 M, sqfreeWeight W u =
      ∑ d ∈ Finset.Icc 1 M, if d ∣ u then sqfreeRatioMoebius W d * ((1 : ℝ) / u) else 0 := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hu0 : (u : ℝ) ≠ 0 := by
      have : (0 : ℝ) < u := by exact_mod_cast hu.1
      exact this.ne'
    have hdiv : (Finset.Icc 1 M).filter (fun d => d ∣ u) = u.divisors := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨h, by omega⟩
      · rintro ⟨h, h0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h hu.1, le_trans (Nat.le_of_dvd hu.1 h) hu.2⟩, h⟩
    have h2 := sum_divisors_sqfreeRatioMoebius W u
    rw [← Finset.sum_filter, hdiv, ← Finset.sum_mul, h2]
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_inv_multiples_eq hd.1]
  ring

/-- **Harmonic numbers of quotients.** For `1 ≤ d ≤ M`, `|H_{⌊M/d⌋} - log M| ≤ 1 + log d`. -/
private theorem abs_harmonic_div_sub_log_le {d M : ℕ} (hd : 1 ≤ d) (hdM : d ≤ M) :
    |((harmonic (M / d) : ℚ) : ℝ) - Real.log M| ≤ 1 + Real.log d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (le_trans hd hdM)
  have hq1 : 1 ≤ M / d := (Nat.one_le_div_iff hd).mpr hdM
  have h1 := harmonic_le_one_add_log (M / d)
  have h2 := log_add_one_le_harmonic (M / d)
  have h3 : Real.log ((M / d : ℕ) : ℝ) ≤ Real.log M :=
    Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast Nat.div_le_self _ _)
  have h4 : Real.log M - Real.log d ≤ Real.log (((M / d + 1 : ℕ)) : ℝ) := by
    rw [← Real.log_div hM0.ne' hd0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hd0]
    have e1 := Nat.div_add_mod M d
    have e2 := Nat.mod_lt M hd
    have e3 : M ≤ (M / d + 1) * d := by nlinarith
    exact_mod_cast e3
  have hlogd := Real.log_natCast_nonneg d
  rw [abs_le]
  constructor <;> linarith

/-- **Tail of `∑ g(d)/d`.** -/
private theorem abs_tsum_tail_mul_log_le {W : ℕ} (hW : 0 < W) {M : ℕ} (hM : 1 ≤ M) :
    |∑' i : ℕ, sqfreeRatioMoebius W (i + (M + 1)) / ((i + (M + 1) : ℕ) : ℝ)| * Real.log M ≤
      ∑' d : ℕ, |sqfreeRatioMoebius W d| / d * (1 + Real.log d) := by
  set H : ℕ → ℝ := fun d => |sqfreeRatioMoebius W d| / d * (1 + Real.log d) with hH
  have hHsum : Summable H := summable_sqfreeRatioMoebius_div_mul_log hW
  have hH0 : ∀ d, 0 ≤ H d := fun d => le_trans (abs_nonneg _) (abs_sqfreeRatioMoebius_div_le W d)
  have hlogM : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hHt : Summable fun i : ℕ => H (i + (M + 1)) := (summable_nat_add_iff (M + 1)).mpr hHsum
  have hs : Summable fun i : ℕ =>
      ‖sqfreeRatioMoebius W (i + (M + 1)) / ((i + (M + 1) : ℕ) : ℝ)‖ :=
    (summable_nat_add_iff (f := fun d : ℕ => ‖sqfreeRatioMoebius W d / d‖) (M + 1)).mpr
      (summable_norm_sqfreeRatioMoebius_div hW)
  have h1 := norm_tsum_le_tsum_norm hs
  rw [Real.norm_eq_abs] at h1
  have h2 : (∑' i : ℕ, ‖sqfreeRatioMoebius W (i + (M + 1)) / ((i + (M + 1) : ℕ) : ℝ)‖) *
      Real.log M ≤ ∑' i : ℕ, H (i + (M + 1)) := by
    rw [← tsum_mul_right]
    refine (hs.mul_right _).tsum_le_tsum (fun i => ?_) hHt
    have h3 : Real.log M ≤ Real.log ((i + (M + 1) : ℕ) : ℝ) :=
      Real.log_le_log hM0 (by exact_mod_cast (by omega : M ≤ i + (M + 1)))
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : ∑' i : ℕ, H (i + (M + 1)) ≤ ∑' d, H d := by
    rw [← hHsum.sum_add_tsum_nat_add (M + 1)]
    have : 0 ≤ ∑ i ∈ Finset.range (M + 1), H i := Finset.sum_nonneg fun i _ => hH0 i
    linarith
  exact (mul_le_mul_of_nonneg_right h1 hlogM).trans (h2.trans h3)

/-- **Asymptotic of `A_W`.** For `W ≥ 1` there is `C` such that, for every `M ≥ 1`, the sum
`A_W(M) = ∑_{u ≤ M} μ(u)² 1_{(u, W) = 1} / φ(u)` is within `C` of `(φ(W)/W) log M`. -/
theorem exists_abs_sqfreeTotientSum_sub_le {W : ℕ} (hW : 0 < W) :
    ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
      |sqfreeTotientSum W M - (Nat.totient W : ℝ) / W * Real.log M| ≤ C := by
  set H : ℕ → ℝ := fun d => |sqfreeRatioMoebius W d| / d * (1 + Real.log d) with hH
  have hHsum : Summable H := summable_sqfreeRatioMoebius_div_mul_log hW
  have hH0 : ∀ d, 0 ≤ H d := fun d => le_trans (abs_nonneg _) (abs_sqfreeRatioMoebius_div_le W d)
  refine ⟨2 * ∑' d, H d, fun M hM => ?_⟩
  have hsplit := (summable_norm_sqfreeRatioMoebius_div hW).of_norm.sum_add_tsum_nat_add (M + 1)
  have hrange : ∑ d ∈ Finset.range (M + 1), sqfreeRatioMoebius W d / d =
      ∑ d ∈ Finset.Icc 1 M, sqfreeRatioMoebius W d / d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [ArithmeticFunction.map_zero, zero_div, zero_add]
    rfl
  have htailb := abs_tsum_tail_mul_log_le hW hM
  rw [hrange, tsum_sqfreeRatioMoebius_div hW] at hsplit
  set tail := ∑' i : ℕ, sqfreeRatioMoebius W (i + (M + 1)) / ((i + (M + 1) : ℕ) : ℝ) with htail
  have hlogM : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  have hfirst : |∑ d ∈ Finset.Icc 1 M, sqfreeRatioMoebius W d / d *
      (((harmonic (M / d) : ℚ) : ℝ) - Real.log M)| ≤ ∑' d, H d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun d hd => ?_)
      (hHsum.sum_le_tsum (Finset.Icc 1 M) fun d _ => hH0 d)
    rw [Finset.mem_Icc] at hd
    rw [abs_mul, abs_div, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_harmonic_div_sub_log_le hd.1 hd.2) (by positivity)
  have hdecomp : sqfreeTotientSum W M - (Nat.totient W : ℝ) / W * Real.log M =
      ∑ d ∈ Finset.Icc 1 M, sqfreeRatioMoebius W d / d *
        (((harmonic (M / d) : ℚ) : ℝ) - Real.log M) - tail * Real.log M := by
    rw [sqfreeTotientSum_eq_sum_harmonic, ← hsplit]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hdecomp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hlogM]
  linarith

/- If `∑_{n ≤ M} a(n) = c log M + O(1)` with `c > 0`, then `∑_{n ≤ R} a(n) / (c log R) → 1`. -/
theorem tendsto_sum_div_log {a : ℕ → ℝ} {c C₀ : ℝ} (hc : 0 < c)
    (hA : ∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Icc 1 M, a n - c * Real.log M| ≤ C₀) :
    Tendsto (fun R : ℝ => (∑ n ∈ Finset.Icc 1 ⌊R⌋₊, a n) / (c * Real.log R)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun R : ℝ => Real.log R) atTop atTop := Real.tendsto_log_atTop
  have hkey : ∀ᶠ R : ℝ in atTop, ‖(∑ n ∈ Finset.Icc 1 ⌊R⌋₊, a n) / (c * Real.log R) - 1‖ ≤
      (C₀ + c * Real.log 2) / (c * Real.log R) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hfl1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hflpos : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast hfl1
    have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
    have h1 : Real.log ⌊R⌋₊ ≤ Real.log R := Real.log_le_log hflpos (Nat.floor_le (by linarith))
    have h2 : Real.log R ≤ Real.log 2 + Real.log ⌊R⌋₊ := by
      rw [← Real.log_mul (by norm_num) hflpos.ne']
      refine Real.log_le_log (by linarith) ?_
      have := Nat.lt_floor_add_one R
      have h1' : (1 : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast hfl1
      linarith
    have hA' := hA ⌊R⌋₊ hfl1
    have hcl : 0 < c * Real.log R := mul_pos hc hlogR
    rw [Real.norm_eq_abs, div_sub_one hcl.ne', abs_div, abs_of_pos hcl]
    refine div_le_div_of_nonneg_right ?_ hcl.le
    have hc' : c * Real.log R - c * Real.log ⌊R⌋₊ ≤ c * Real.log 2 := by nlinarith
    have hc'' : 0 ≤ c * Real.log R - c * Real.log ⌊R⌋₊ := by nlinarith
    rw [abs_le] at hA' ⊢
    constructor <;> linarith
  have h0 : Tendsto (fun R : ℝ => (C₀ + c * Real.log 2) / (c * Real.log R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hlog.const_mul_atTop hc)
  have := squeeze_zero_norm' hkey h0
  simpa using this.add_const 1

/- `A_W(⌊R⌋)^k ≤ 2 (φ(W)/W · log R)^k` for `W ≥ 1` and all large `R`. -/
theorem eventually_sqfreeTotientSum_pow_le {W : ℕ} (hW : 0 < W) (k : ℕ) :
    ∀ᶠ R : ℝ in atTop, sqfreeTotientSum W ⌊R⌋₊ ^ k ≤
      2 * ((Nat.totient W : ℝ) / W * Real.log R) ^ k := by
  obtain ⟨C, hC⟩ := exists_abs_sqfreeTotientSum_sub_le hW
  set c : ℝ := (Nat.totient W : ℝ) / W with hc
  have hc0 : 0 < c := by
    have : 0 < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
    positivity
  have hpow := (tendsto_sum_div_log (a := sqfreeWeight W) hc0 (fun M hM => hC M hM)).pow k
  rw [one_pow] at hpow
  filter_upwards [hpow.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with R hR hlogR
  have hpos : 0 < (c * Real.log R) ^ k := by positivity
  rw [div_pow, div_lt_iff₀ hpos] at hR
  exact hR.le

end MathlibExt.NumberTheory.MaynardSieve
