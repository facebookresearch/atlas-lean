/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadratic
import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticGaussianQuadPrimeNormPowLtQuadPrimorialNorm
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# The first three Gaussian Schatunowsky sets

For a number field of discriminant `-4`, we describe the first three Schatunowsky sets and
identify the unique associate class of largest norm in each.

## References

* [H. Nakai, K. Sasaki and K. Yoshida, *Schatunowsky-type Theorems for Imaginary Quadratic
  Integer Rings of Class Number One* (Corollary 1, p. 9)][NakaiSasakiYoshida2026]
-/

open NumberField

namespace MetaMathlibExt

namespace GaussianLayers

local notation "G" => QuadraticAlgebra ℤ (-1) 0

variable {K : Type*} [Field K] [NumberField K]

local notation "N" x:max => Ideal.absNorm (Ideal.span {x})

private lemma field_data (hK : discr K = -4) (e : G ≃ₐ[ℤ] 𝓞 K) :
    Module.finrank ℚ K = 2 ∧ IsTotallyComplex K ∧ classNumber K = 1 := by
  have hd : Module.finrank ℚ K = 2 := by
    rw [← RingOfIntegers.rank, ← e.toLinearEquiv.finrank_eq, QuadraticAlgebra.finrank_eq_two]
  have hs := sign_discr K
  have hr := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hc : InfinitePlace.nrComplexPlaces K = 1 := by
    by_contra h
    have hz : InfinitePlace.nrComplexPlaces K = 0 := by omega
    rw [hK, hz] at hs
    exact absurd hs (by decide)
  refine ⟨hd, nrRealPlaces_eq_zero_iff.mp (by omega), classNumber_eq_one_iff.mpr ?_⟩
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [hK, hd, hc]
  norm_num [Nat.factorial]
  nlinarith [Real.pi_gt_three]

private def primeNormAt (n : ℕ) : ℕ := [1, 2, 5, 9, 13, 17][n]!

private lemma primeNorm_table (e : G ≃ₐ[ℤ] 𝓞 K) {n : ℕ} (hn : n ≤ 5) :
    quadPrimeNorm K n = primeNormAt n := by
  cases n with
  | zero => exact quadPrimeNorm_zero K
  | succ n =>
    rw [quadPrimeNorm_succ_eq_nth, gaussian_primeNorm_predicate e]
    let p := fun x : ℕ => ∃ q < x + 1, (if q % 4 = 3 then q ^ 2 else q) = x ∧ q.Prime
    change Nat.nth p n = primeNormAt (n + 1)
    suffices p (primeNormAt (n + 1)) ∧ Nat.count p (primeNormAt (n + 1)) = n by
      simpa only [this.2] using Nat.nth_count this.1
    have : n ≤ 4 := by omega
    interval_cases n <;> decide +kernel

private def smallPrimesDivide (t : ℕ) (x : 𝓞 K) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → Ideal.absNorm P ≤ t → x ∈ P

private lemma norm_cast (hd : Module.finrank ℚ K = 2) (n : ℕ) : N (n : 𝓞 K) = n ^ 2 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hd]

private lemma three_mem_of_norm_nine {P : Ideal (𝓞 K)} (hp : P.IsPrime) (hn : Ideal.absNorm P = 9) :
    (3 : 𝓞 K) ∈ P := by
  apply hp.mem_of_pow_mem (n := 2)
  simpa only [hn, Nat.cast_ofNat, show (3 : 𝓞 K) ^ 2 = 9 by norm_num] using Ideal.absNorm_mem P

private lemma span_three_prime (e : G ≃ₐ[ℤ] 𝓞 K) (hd : Module.finrank ℚ K = 2) :
    (Ideal.span {(3 : 𝓞 K)}).IsPrime := by
  have h := congrFun (gaussian_primeNorm_predicate e) 9
  obtain ⟨P, hp, -, hn⟩ := h.mpr (by decide +kernel)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr
    (three_mem_of_norm_nine hp hn))
  have he := congrArg Ideal.absNorm hJ
  rw [map_mul, hn] at he
  have h₃ : N (3 : 𝓞 K) = 9 := norm_cast hd 3
  change N (3 : 𝓞 K) = _ at he
  have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rwa [hJ, htop, Ideal.mul_top]

-- Adjoin a coprime Gaussian prime to a product known to divide the element.
omit [NumberField K] in
private lemma combine (e : G ≃ₐ[ℤ] 𝓞 K) {x : 𝓞 K} {u v w : G} (a b : G)
    (bez : a * u + b * v = 1) (hw : u * v = w) (hu : e u ∣ x) (hv : e v ∣ x) : e w ∣ x := by
  have hcop : IsCoprime u v := ⟨a, b, bez⟩
  rw [← hw, map_mul]
  exact (hcop.map e.toRingHom).mul_dvd hu hv

private lemma dvd_primorial (e : G ≃ₐ[ℤ] 𝓞 K) (hd : Module.finrank ℚ K = 2)
    {t : ℕ} {x : 𝓞 K} (hs : smallPrimesDivide t x) :
    (2 ≤ t → e ⟨1, 1⟩ ∣ x) ∧ (5 ≤ t → e ⟨5, 5⟩ ∣ x) ∧
      (9 ≤ t → e ⟨15, 15⟩ ∣ x) ∧ (13 ≤ t → e ⟨195, 195⟩ ∣ x) := by
  have factor (a b : ℤ) (n : ℕ) (hn : (a ^ 2 + b ^ 2).natAbs = n) (hp : n.Prime) (ht : n ≤ t) :
      e ⟨a, b⟩ ∣ x := by
    have hN := (absNorm_span_gauss_mk e a b).trans hn
    apply Ideal.mem_span_singleton.mp
    apply hs _ (Ideal.isPrime_of_irreducible_absNorm (hN ▸ hp)) _ (hN ▸ ht)
    rw [ne_eq, ← Ideal.absNorm_eq_zero_iff, hN]
    exact hp.ne_zero
  have h₂ := factor 1 1 2 rfl (by decide)
  have h₅ (h : 5 ≤ t) : e ⟨5, 5⟩ ∣ x := by
    have h' : e ⟨1, 3⟩ ∣ x := combine e ⟨-1, 0⟩ 1 (by decide) (by decide)
      (h₂ (by omega)) (factor 2 1 5 rfl (by decide) h)
    exact combine e ⟨0, -1⟩ (-1) (by decide) (by decide) h' (factor 2 (-1) 5 rfl (by decide) h)
  have h₉ (h : 9 ≤ t) : e ⟨15, 15⟩ ∣ x := by
    have h₃ : e (3 : G) ∣ x := by
      rw [map_ofNat, ← Ideal.mem_span_singleton]
      apply hs _ (span_three_prime e hd) (by simp) (le_trans (le_of_eq (norm_cast hd 3)) h)
    exact combine e ⟨1, -1⟩ (-3) (by decide) (by decide) (h₅ (by omega)) h₃
  refine ⟨h₂, h₅, h₉, fun h => ?_⟩
  have h' : e ⟨15, 75⟩ ∣ x := combine e (-1) ⟨6, 1⟩ (by decide) (by decide)
    (h₉ (by omega)) (factor 3 2 13 rfl (by decide) h)
  exact combine e ⟨0, -2⟩ ⟨-39, -16⟩ (by decide) (by decide) h'
    (factor 3 (-2) 13 rfl (by decide) h)

private def primorialAt (j : ℕ) : G := [1, ⟨1, 1⟩, ⟨5, 5⟩, ⟨15, 15⟩, ⟨195, 195⟩][j]!

private lemma ramified_mem (e : G ≃ₐ[ℤ] 𝓞 K) {P : Ideal (𝓞 K)} (hp : P.IsPrime)
    (hn : Ideal.absNorm P = 2) : e ⟨1, 1⟩ ∈ P := by
  apply hp.mem_of_pow_mem (n := 2)
  rw [← map_pow, show (⟨1, 1⟩ : G) ^ 2 = 2 * ⟨0, 1⟩ by decide, map_mul, map_ofNat]
  exact P.mul_mem_right _ (by simpa only [hn, Nat.cast_ofNat] using Ideal.absNorm_mem P)

-- At each cutoff, simultaneous membership in the small prime ideals is divisibility by
-- their product. The rational factors 5 and 13 include both conjugate primes.
private lemma small_iff (e : G ≃ₐ[ℤ] 𝓞 K) (hd : Module.finrank ℚ K = 2) {j : ℕ} (hj : j ≤ 4)
    (x : 𝓞 K) : smallPrimesDivide (primeNormAt j) x ↔ e (primorialAt j) ∣ x := by
  constructor
  · intro h
    obtain ⟨h₂, h₅, h₉, h₁₃⟩ := dvd_primorial e hd h
    interval_cases j
    · change e 1 ∣ x
      simp
    · exact h₂ (by decide)
    · exact h₅ (by decide)
    · exact h₉ (by decide)
    · exact h₁₃ (by decide)
  · intro hx P hp hb ht
    apply P.mem_of_dvd hx
    let n := Ideal.absNorm P
    have hn : ∃ q < n + 1, (if q % 4 = 3 then q ^ 2 else q) = n ∧ q.Prime :=
      (congrFun (gaussian_primeNorm_predicate e) n).mp ⟨P, hp, hb, rfl⟩
    have hn₁₄ : n < 14 := by
      have : primeNormAt j ≤ 13 := by interval_cases j <;> decide
      exact Nat.lt_succ_of_le (ht.trans this)
    have H : ∀ k < 14, (∃ q < k + 1, (if q % 4 = 3 then q ^ 2 else q) = k ∧ q.Prime) →
        k = 2 ∨ k = 5 ∨ k = 9 ∨ k = 13 := by decide
    have step (a b : G) (ha : e a ∈ P) (heq : primorialAt j = a * b) : e (primorialAt j) ∈ P := by
      rw [heq, map_mul]
      exact P.mul_mem_right _ ha
    have natmem (k : ℕ) (heq : n = k) : e (k : G) ∈ P := by
      rw [map_natCast, ← heq]
      exact Ideal.absNorm_mem P
    have indices : (n = 2 → 1 ≤ j) ∧ (n = 5 → 2 ≤ j) ∧ (n = 9 → 3 ≤ j) ∧ (n = 13 → 4 ≤ j) := by
      interval_cases j <;> change n ≤ _ at ht <;> norm_num [primeNormAt] at ht <;> omega
    obtain ⟨i₂, i₅, i₉, i₁₃⟩ := indices
    rcases H n hn₁₄ hn with h | h | h | h
    · have hπ := ramified_mem e hp h
      have hj' := i₂ h
      interval_cases j
      · exact hπ
      · exact step _ 5 hπ (by decide)
      · exact step _ 15 hπ (by decide)
      · exact step _ 195 hπ (by decide)
    · have hj' := i₅ h
      interval_cases j
      · exact step _ ⟨1, 1⟩ (natmem 5 h) (by decide)
      · exact step _ ⟨3, 3⟩ (natmem 5 h) (by decide)
      · exact step _ ⟨39, 39⟩ (natmem 5 h) (by decide)
    · have h₃ : e (3 : G) ∈ P := by
        rw [map_ofNat]
        exact three_mem_of_norm_nine hp h
      have hj' := i₉ h
      interval_cases j
      · exact step _ ⟨5, 5⟩ h₃ (by decide)
      · exact step _ ⟨65, 65⟩ h₃ (by decide)
    · have hj' := i₁₃ h
      interval_cases j
      exact step _ ⟨15, 15⟩ (natmem 13 h) (by decide)

private def layer (e : G ≃ₐ[ℤ] 𝓞 K) (ℓ j : ℕ) (x : 𝓞 K) : Prop :=
  primeNormAt j ^ (ℓ + 1) < N x ∧ N x ≤ primeNormAt (j + 1) ^ (ℓ + 1) ∧ e (primorialAt j) ∣ x

private lemma mem_iff_layer (hK : discr K = -4) (e : G ≃ₐ[ℤ] 𝓞 K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h₃ : ℓ ≤ 3) (x : 𝓞 K) : x ∈ quadSchatunowskySet K ℓ ↔ ∃ j < ℓ + 2, layer e ℓ j x := by
  obtain ⟨hd, hc, hpid⟩ := field_data hK e
  have hthreshold := gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (ℓ, ℓ + 2)
    (by interval_cases ℓ <;> decide)
  rw [quadSchatunowskySet_eq_iUnion hd hpid ℓ (ℓ + 2) hthreshold, Set.mem_iUnion₂]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨j, by omega, ?_⟩
    change _ ∧ _ ∧ smallPrimesDivide _ x at h
    simpa only [layer, Nat.succ_sub_one, primeNorm_table e (show j ≤ 5 by omega),
      primeNorm_table e (show j + 1 ≤ 5 by omega), small_iff e hd (show j ≤ 4 by omega)] using h
  · rintro ⟨j, hj, h⟩
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    change _ ∧ _ ∧ smallPrimesDivide _ x
    simpa only [layer, Nat.succ_sub_one, primeNorm_table e (show j ≤ 5 by omega),
      primeNorm_table e (show j + 1 ≤ 5 by omega), small_iff e hd (show j ≤ 4 by omega)] using h

private lemma norm_ramified (e : G ≃ₐ[ℤ] 𝓞 K) : N (e ⟨1, 1⟩) = 2 := absNorm_span_gauss_mk e 1 1

private lemma associated_ramified (e : G ≃ₐ[ℤ] 𝓞 K) {π : 𝓞 K} (hn : N π = 2) :
    Associated (e ⟨1, 1⟩) π := by
  apply Associated.symm (associated_of_dvd_of_absNorm_eq _ (hn.trans (norm_ramified e).symm))
  apply Ideal.mem_span_singleton.mp
  have hprime : (N π).Prime := hn ▸ Nat.prime_two
  exact ramified_mem e (Ideal.isPrime_of_irreducible_absNorm hprime) hn

private def piece (x : 𝓞 K) (c a b : ℕ) : Prop :=
  ∃ γ π : 𝓞 K, N π = 2 ∧ a ≤ N γ ∧ N γ ≤ b ∧ x = γ * (c * π)

private lemma layer_zero (e : G ≃ₐ[ℤ] 𝓞 K) (ℓ : ℕ) (x : 𝓞 K) :
    layer e ℓ 0 x ↔ 1 < N x ∧ N x ≤ 2 ^ (ℓ + 1) := by
  change (1 ^ (ℓ + 1) < N x ∧ N x ≤ 2 ^ (ℓ + 1) ∧ e 1 ∣ x) ↔ _
  simp only [one_pow, map_one, one_dvd, and_true]

private lemma layer_piece (e : G ≃ₐ[ℤ] 𝓞 K) (hd : Module.finrank ℚ K = 2)
    {ℓ j c a b : ℕ} (x : 𝓞 K) (hc : primorialAt j = c * (⟨1, 1⟩ : G))
    (hI : ∀ n : ℕ, (primeNormAt j ^ (ℓ + 1) < n * (c ^ 2 * 2) ∧
      n * (c ^ 2 * 2) ≤ primeNormAt (j + 1) ^ (ℓ + 1)) ↔ a ≤ n ∧ n ≤ b) :
    layer e ℓ j x ↔ piece x c a b := by
  have hgen : e (primorialAt j) = c * e ⟨1, 1⟩ := by rw [hc, map_mul, map_natCast]
  constructor
  · rintro ⟨h₁, h₂, γ, hγ⟩
    rw [hgen, mul_comm] at hγ
    rw [hγ, absNorm_span_mul, absNorm_span_mul, norm_cast hd, norm_ramified] at h₁ h₂
    obtain ⟨hl, hu⟩ := (hI _).mp ⟨h₁, h₂⟩
    exact ⟨γ, _, norm_ramified e, hl, hu, hγ⟩
  · rintro ⟨γ, π, hπ, h₁, h₂, rfl⟩
    have hN : N (γ * ((c : 𝓞 K) * π)) = N γ * (c ^ 2 * 2) := by
      rw [absNorm_span_mul, absNorm_span_mul, norm_cast hd, hπ]
    obtain ⟨hl, hu⟩ := (hI _).mpr ⟨h₁, h₂⟩
    refine ⟨hN ▸ hl, hN ▸ hu, ?_⟩
    rw [hgen, (Associated.mul_left (c : 𝓞 K) (associated_ramified e hπ)).dvd_iff_dvd_left]
    exact dvd_mul_left _ _

private lemma piece_unit (x : 𝓞 K) (c : ℕ) : piece x c 1 1 ↔
    ∃ π : 𝓞 K, N π = 2 ∧ Associated x (c * π) := by
  constructor
  · rintro ⟨γ, π, hπ, hl, hu, rfl⟩
    refine ⟨π, hπ, ?_⟩
    rw [mul_comm]
    apply associated_mul_unit_left
    exact Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp (le_antisymm hu hl))
  · rintro ⟨π, hπ, h⟩
    obtain ⟨u, hu⟩ := h.symm
    have hn : N (u : 𝓞 K) = 1 :=
      Ideal.absNorm_eq_one_iff.mpr (Ideal.span_singleton_eq_top.mpr u.isUnit)
    exact ⟨u, π, hπ, hn.ge, hn.le, by rw [← hu, mul_comm]⟩

private def coefficient (j : ℕ) := [0, 1, 5, 15, 195][j]!

-- Divide the two norm cutoffs by the norm of the corresponding primorial.
private lemma quotient_interval (e : G ≃ₐ[ℤ] 𝓞 K) (hd : Module.finrank ℚ K = 2)
    (ℓ j : ℕ) (hj : 1 ≤ j ∧ j ≤ 4) (x : 𝓞 K) : layer e ℓ j x ↔
    piece x (coefficient j) (primeNormAt j ^ (ℓ + 1) / (coefficient j ^ 2 * 2) + 1)
      (primeNormAt (j + 1) ^ (ℓ + 1) / (coefficient j ^ 2 * 2)) := by
  obtain ⟨hl, hu⟩ := hj
  have hpos : 0 < coefficient j ^ 2 * 2 := by interval_cases j <;> decide
  apply layer_piece e hd x (by interval_cases j <;> decide)
  intro n
  rw [Nat.le_div_iff_mul_le hpos, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hpos]

private lemma one_layers (hK : discr K = -4) (e : G ≃ₐ[ℤ] 𝓞 K) (x : 𝓞 K) :
    x ∈ quadSchatunowskySet K 1 ↔ (1 < N x ∧ N x ≤ 4) ∨ piece x 1 3 12 ∨ piece x 5 1 1 := by
  have hd := (field_data hK e).1
  rw [mem_iff_layer hK e (by decide) (by decide)]
  simp only [Nat.exists_lt_succ_left, Nat.not_lt_zero, false_and, exists_false, or_false,
    Nat.reduceAdd, layer_zero, quotient_interval e hd _ 1 (by decide),
    quotient_interval e hd _ 2 (by decide)]
  rfl

private lemma two_layers (hK : discr K = -4) (e : G ≃ₐ[ℤ] 𝓞 K) (x : 𝓞 K) :
    x ∈ quadSchatunowskySet K 2 ↔ (1 < N x ∧ N x ≤ 8) ∨ piece x 1 5 62 ∨
      piece x 5 3 14 ∨ piece x 15 2 4 := by
  have hd := (field_data hK e).1
  rw [mem_iff_layer hK e (by decide) (by decide)]
  simp only [Nat.exists_lt_succ_left, Nat.not_lt_zero, false_and, exists_false, or_false,
    Nat.reduceAdd, layer_zero, quotient_interval e hd _ 1 (by decide),
    quotient_interval e hd _ 2 (by decide), quotient_interval e hd _ 3 (by decide)]
  rfl

private lemma three_layers (hK : discr K = -4) (e : G ≃ₐ[ℤ] 𝓞 K) (x : 𝓞 K) :
    x ∈ quadSchatunowskySet K 3 ↔ (1 < N x ∧ N x ≤ 16) ∨ piece x 1 9 312 ∨
      piece x 5 13 131 ∨ piece x 15 15 63 ∨ piece x 195 1 1 := by
  have hd := (field_data hK e).1
  rw [mem_iff_layer hK e (by decide) (by decide)]
  simp only [Nat.exists_lt_succ_left, Nat.not_lt_zero, false_and, exists_false, or_false,
    Nat.reduceAdd, layer_zero, quotient_interval e hd _ 1 (by decide),
    quotient_interval e hd _ 2 (by decide), quotient_interval e hd _ 3 (by decide),
    quotient_interval e hd _ 4 (by decide)]
  rfl

private lemma associate_one {z : 𝓞 K} (h : N z = 1) : Associated z 1 :=
  associated_one_iff_isUnit.mpr (Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp h))

private lemma associate_two (e : G ≃ₐ[ℤ] 𝓞 K) (hd : Module.finrank ℚ K = 2) {z : 𝓞 K}
    (hz : N z = 4) : Associated z 2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective z
  have hn := (absNorm_span_gauss_mk e a b).symm.trans hz
  have h : a ^ 2 + b ^ 2 = 4 := by
    have hc := congrArg (Nat.cast : ℕ → ℤ) hn
    rwa [Int.natAbs_of_nonneg (by positivity)] at hc
  have ha : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -2 ≤ b ∧ b ≤ 2 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  have hev : 2 ∣ a ∧ 2 ∣ b := by
    interval_cases a <;> interval_cases b <;> norm_num at h <;> decide
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hev
  have hn₂ : N (2 : 𝓞 K) = 4 := norm_cast hd 2
  apply Associated.symm (associated_of_dvd_of_absNorm_eq _ (hn₂.trans hz.symm))
  refine ⟨e ⟨u, v⟩, ?_⟩
  rw [← map_ofNat e 2, ← map_mul]
  congr 1
  ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

private lemma piece_bound (hd : Module.finrank ℚ K = 2) {x : 𝓞 K} {c a b : ℕ}
    (h : piece x c a b) : N x ≤ b * (c ^ 2 * 2) := by
  obtain ⟨γ, π, hπ, -, hu, rfl⟩ := h
  rw [absNorm_span_mul, absNorm_span_mul, norm_cast hd, hπ]
  exact Nat.mul_le_mul_right _ hu

private def isMaximum (ℓ : ℕ) (m : 𝓞 K) : Prop :=
  m ∈ quadSchatunowskySet K ℓ ∧ ∀ x ∈ quadSchatunowskySet K ℓ,
    N x ≤ N m ∧ (N x = N m → Associated x m)

-- Only the last layer can attain the maximum. Equality there fixes the norm of the cofactor.
private lemma maximum_of_last (e : G ≃ₐ[ℤ] 𝓞 K) (hd : Module.finrank ℚ K = 2)
    {ℓ c a k : ℕ} (hc : 0 < c) (ha : a ≤ k ^ 2)
    (hassoc : ∀ γ : 𝓞 K, N γ = k ^ 2 → Associated γ (k : 𝓞 K))
    (hmem : ∀ x, piece x c a (k ^ 2) → x ∈ quadSchatunowskySet K ℓ)
    (hcases : ∀ x ∈ quadSchatunowskySet K ℓ, N x < k ^ 2 * (c ^ 2 * 2) ∨ piece x c a (k ^ 2)) :
    isMaximum ℓ (((k * c : ℕ) : 𝓞 K) * e ⟨1, 1⟩) := by
  rw [Nat.cast_mul, mul_assoc]
  refine ⟨hmem _ ⟨k, _, norm_ramified e, (norm_cast hd k) ▸ ha, (norm_cast hd k).le, rfl⟩, ?_⟩
  intro x hx
  rw [absNorm_span_mul, absNorm_span_mul, norm_cast hd k, norm_cast hd c, norm_ramified]
  rcases hcases x hx with h | h
  · exact ⟨h.le, fun heq => (h.ne heq).elim⟩
  refine ⟨piece_bound hd h, ?_⟩
  obtain ⟨γ, π, hπ, -, -, rfl⟩ := h
  rw [absNorm_span_mul, absNorm_span_mul, norm_cast hd c, hπ]
  intro heq
  exact (hassoc γ (Nat.eq_of_mul_eq_mul_right (by positivity) heq)).mul_mul
    (Associated.mul_left _ (associated_ramified e hπ).symm)

private lemma maxima (hK : discr K = -4) (e : G ≃ₐ[ℤ] 𝓞 K) :
    isMaximum 1 (5 * e ⟨1, 1⟩) ∧ isMaximum 2 (30 * e ⟨1, 1⟩) ∧ isMaximum 3 (195 * e ⟨1, 1⟩) := by
  have hd := (field_data hK e).1
  refine ⟨?_, ?_, ?_⟩
  · apply maximum_of_last e hd (c := 5) (k := 1) (a := 1) (by decide) (by decide)
      (fun _ h => by simpa only [Nat.cast_one] using associate_one h)
      (fun x h => (one_layers hK e x).mpr (.inr (.inr h)))
    intro x hx
    rcases (one_layers hK e x).mp hx with h | h | h
    · exact .inl (h.2.trans_lt (by decide))
    · exact .inl ((piece_bound hd h).trans_lt (by decide))
    · exact .inr h
  · apply maximum_of_last e hd (c := 15) (k := 2) (a := 2) (by decide) (by decide)
      (fun _ h => associate_two e hd h) (fun x h => (two_layers hK e x).mpr (.inr (.inr (.inr h))))
    intro x hx
    rcases (two_layers hK e x).mp hx with h | h | h | h
    · exact .inl (h.2.trans_lt (by decide))
    · exact .inl ((piece_bound hd h).trans_lt (by decide))
    · exact .inl ((piece_bound hd h).trans_lt (by decide))
    · exact .inr h
  · apply maximum_of_last e hd (c := 195) (k := 1) (a := 1) (by decide) (by decide)
      (fun _ h => by simpa only [Nat.cast_one] using associate_one h)
      (fun x h => (three_layers hK e x).mpr (.inr (.inr (.inr (.inr h)))))
    intro x hx
    rcases (three_layers hK e x).mp hx with h | h | h | h | h
    · exact .inl (h.2.trans_lt (by decide))
    · exact .inl ((piece_bound hd h).trans_lt (by decide))
    · exact .inl ((piece_bound hd h).trans_lt (by decide))
    · exact .inl ((piece_bound hd h).trans_lt (by decide))
    · exact .inr h

end GaussianLayers

open GaussianLayers

/-- **The first three Schatunowsky sets of the Gaussian integers.** Let $K$ be a number field
of discriminant $-4$ (so $K \cong \mathbb{Q}(i)$). For $\alpha \in \mathcal{O}_K$ let $N(\alpha)$
be the absolute norm of the ideal $(\alpha)$, and let $Q_\ell$ be the set of
$\alpha \in \mathcal{O}_K$ with $N(\alpha) > 1$ such that every $\beta \in \mathcal{O}_K$ coprime
to $\alpha$ with $1 < N(\beta) < N(\alpha)$ has at most $\ell$ prime ideal factors, counted with
multiplicity. Below, $\gamma$ ranges over $\mathcal{O}_K$ and $\pi$ over the elements of norm $2$.
Then $Q_1$ consists of the $\alpha$ with $1 < N(\alpha) \le 4$, the products $\gamma\pi$ with
$3 \le N(\gamma) \le 12$, and the associates of $5\pi$. The set $Q_2$ consists of the $\alpha$
with $1 < N(\alpha) \le 8$, the $\gamma\pi$ with $5 \le N(\gamma) \le 62$, the $5\gamma\pi$ with
$3 \le N(\gamma) \le 14$, and the $15\gamma\pi$ with $2 \le N(\gamma) \le 4$. The set $Q_3$
consists of the $\alpha$ with $1 < N(\alpha) \le 16$, the $\gamma\pi$ with
$9 \le N(\gamma) \le 312$, the $5\gamma\pi$ with $13 \le N(\gamma) \le 131$, the $15\gamma\pi$
with $15 \le N(\gamma) \le 63$, and the associates of $195\pi$. Moreover, the elements of largest
norm are unique up to units: for $(c, \ell) = (5, 1), (30, 2), (195, 3)$ there is a $\pi$ of
norm $2$ with $c\pi \in Q_\ell$ such that every $\alpha \in Q_\ell$ has $N(\alpha) \le N(c\pi)$,
with $\alpha$ an associate of $c\pi$ in case of equality.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Corollary 1
(`integers-2026-A110-cor-1`). -/
public theorem gaussian_quadSchatunowskySet_eq {K : Type*} [Field K] [NumberField K]
    (hK : discr K = -4) :
    quadSchatunowskySet K 1 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 4) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ 3 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 12 ∧ α = γ * π) ∨
          (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ Associated α (5 * π))} ∧
      quadSchatunowskySet K 2 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 8) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ 5 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 62 ∧ α = γ * π) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ 3 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 14 ∧ α = γ * (5 * π)) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ 2 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 4 ∧ α = γ * (15 * π))} ∧
      quadSchatunowskySet K 3 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 16) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ 9 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 312 ∧ α = γ * π) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ 13 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 131 ∧ α = γ * (5 * π)) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ 15 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 63 ∧ α = γ * (15 * π)) ∨
          (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ Associated α (195 * π))} ∧
      (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ (5 * π) ∈ quadSchatunowskySet K 1 ∧
          ∀ α ∈ quadSchatunowskySet K 1,
              Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(5 * π)}) ∧
            (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(5 * π)}) →
                Associated α (5 * π))) ∧
      (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ (30 * π) ∈ quadSchatunowskySet K 2 ∧
          ∀ α ∈ quadSchatunowskySet K 2,
              Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(30 * π)}) ∧
            (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(30 * π)}) →
                Associated α (30 * π))) ∧
      (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧ (195 * π) ∈ quadSchatunowskySet K 3 ∧
          ∀ α ∈ quadSchatunowskySet K 3,
              Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(195 * π)}) ∧
            (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(195 * π)}) →
                Associated α (195 * π))) := by
  obtain ⟨e⟩ := nonempty_gaussianAlgEquiv_of_discr hK
  obtain ⟨m₁, m₂, m₃⟩ := maxima hK e
  refine ⟨?_, ?_, ?_, ⟨_, norm_ramified e, m₁⟩, ⟨_, norm_ramified e, m₂⟩,
    ⟨_, norm_ramified e, m₃⟩⟩
  · ext x
    rw [one_layers hK e, piece_unit]
    simp only [piece, Nat.cast_one, one_mul, Nat.cast_ofNat, Set.mem_ofPred_eq]
  · ext x
    simpa only [piece, Nat.cast_one, one_mul, Nat.cast_ofNat, Set.mem_ofPred_eq]
      using two_layers hK e x
  · ext x
    rw [three_layers hK e, piece_unit]
    simp only [piece, Nat.cast_one, one_mul, Nat.cast_ofNat, Set.mem_ofPred_eq]

end MetaMathlibExt
