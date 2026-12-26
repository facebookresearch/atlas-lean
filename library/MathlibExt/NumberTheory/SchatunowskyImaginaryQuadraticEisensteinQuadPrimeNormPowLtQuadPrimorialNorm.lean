/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.Schatunowsky
public import MathlibExt.NumberTheory.SchatunowskyGaussian
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadratic
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticExistsQuadPrimeNormPowLtQuadPrimorialNorm

import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder

/-!
# Explicit primorial thresholds for the Eisenstein integers

`MetaMathlibExt.eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm` gives the seven
thresholds by grouping prime ideals according to the rational prime below them.
-/

open NumberField

namespace MetaMathlibExt

@[expose] public section

section Helpers

open NumberField.InfinitePlace Ideal IsCyclotomicExtension.Rat

variable {K : Type*} [Field K] [NumberField K]

private lemma rank_two (h : discr K = -3) : Module.finrank ℚ K = 2 := by
  have hc : nrComplexPlaces K ≠ 0 := by
    intro hz
    have hs := sign_discr K
    rw [h, hz] at hs
    exact (by decide : (-3 : ℤ).sign ≠ (-1) ^ (0 : ℕ)) hs
  have hr := card_add_two_mul_card_eq_rank K
  by_contra hn
  have h3 : 3 ≤ Module.finrank ℚ K := by omega
  have hb := abs_discr_ge (K := K) (by omega)
  rw [h] at hb
  have hp : (9 / 4 : ℝ) ≤ 3 * Real.pi / 4 := by linarith [Real.pi_gt_three]
  have ht := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 * Real.pi / 4 by linarith) h3
  norm_num at hb
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 4) hp 3]

/-- Normality places the determinant of the embedding matrix in the quadratic field. -/
private lemma sqrt_discr (hr : Module.finrank ℚ K = 2) :
    ∃ x : K, x ^ 2 = (discr K : K) := by
  classical
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hr⟩
  let L := AlgebraicClosure K
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] L) :=
    Fintype.equivOfCardEq (by rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis K)])
  let M := Matrix.of fun i j => (e j).restrictNormal K (integralBasis K i)
  refine ⟨M.det, (algebraMap K L).injective ?_⟩
  have hm : (algebraMap K L).mapMatrix M =
      Algebra.embeddingsMatrixReindex ℚ L (integralBasis K) e := by
    ext i j
    simp [M, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
  rw [map_pow, RingHom.map_det, hm, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
    ← coe_discr]
  simp

private lemma cyclotomic_three (h : discr K = -3) : IsCyclotomicExtension {3} ℚ K := by
  have hr := rank_two h
  obtain ⟨x, hx⟩ := sqrt_discr hr
  rw [h] at hx
  norm_num at hx
  let z := (x - 1) / 2
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    linear_combination hx / 4
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hne : z ≠ 1 := by
    intro he
    rw [he] at hz
    norm_num at hz
  refine (IsCyclotomicExtension.iff_singleton 3 ℚ K).2
    ⟨⟨z, IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hz3 hne)⟩, ?_⟩
  have hp : Nat.Prime (Module.finrank ℚ K) := hr.symm ▸ Nat.prime_two
  rcases (Subalgebra.isSimpleOrder_of_finrank_prime ℚ K hp).eq_bot_or_eq_top
      (Algebra.adjoin ℚ {b : K | b ^ 3 = 1}) with hb | ht
  · have hm : z ∈ Algebra.adjoin ℚ {b : K | b ^ 3 = 1} := Algebra.subset_adjoin hz3
    rw [hb, Algebra.mem_bot] at hm
    obtain ⟨q, hq⟩ := hm
    have hq' : q ^ 2 + q + 1 = 0 := by
      apply (algebraMap ℚ K).injective
      rw [map_add, map_add, map_pow, map_one, map_zero, hq]
      exact hz
    nlinarith [sq_nonneg (2 * q + 1)]
  · simp [ht]

/-- The common norm of the prime ideals above a rational prime. -/
private def normAt (p : ℕ) := if p % 3 = 2 then p ^ 2 else p

variable [IsCyclotomicExtension {3} ℚ K]

private lemma degree (p : ℕ) (hp : p.Prime) (hne : p ≠ 3) :
    orderOf (p : ZMod 3) = if p % 3 = 2 then 2 else 1 := by
  have hd : ¬ 3 ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  rw [← ZMod.natCast_mod p 3]
  rcases show p % 3 = 1 ∨ p % 3 = 2 by omega with h | h
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact orderOf_eq_prime (by decide) (by decide)

private lemma norm_over (p : ℕ) (hp : p.Prime) (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (span {(p : ℤ)})] : absNorm P = normAt p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← pow_inertiaDeg p P]
  by_cases h : p = 3
  · subst p
    rw [inertiaDeg_eq_of_prime 3 K P]
    decide
  have hd := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
  rw [inertiaDeg_eq_of_not_dvd (m := 3) p K P hd, degree p hp h]
  unfold normAt
  split <;> simp

private lemma normAt_ge (p : ℕ) : p ≤ normAt p := by
  unfold normAt
  split
  · nlinarith
  · exact le_rfl

private lemma normAt_mem {x : ℕ} (P : Ideal (𝓞 K)) (hp : P.IsPrime) (hb : P ≠ ⊥)
    (hx : absNorm P = x) : ∃ p : ℕ, p.Prime ∧ normAt p = x := by
  have : NeZero P := ⟨hb⟩
  exact ⟨_, Nat.absNorm_under_prime P,
    (norm_over _ (Nat.absNorm_under_prime P) P).symm.trans hx⟩

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma earlier {n x : ℕ} (hx : x < quadPrimeNorm K (n + 1))
    (hm : ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P = x) :
    x ≤ quadPrimeNorm K n := by
  have hi := infinite_setOfPred_exists_isPrime_ne_bot_absNorm_eq (K := K)
  obtain ⟨i, rfl⟩ := Nat.subset_range_nth (p := fun y =>
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P = y) hm
  rw [quadPrimeNorm_succ_eq_nth] at hx
  have hin := (Nat.nth_lt_nth hi).mp hx
  cases n with
  | zero => omega
  | succ n =>
    rw [quadPrimeNorm_succ_eq_nth]
    exact (Nat.nth_le_nth hi).mpr (by omega)

/-- The product of the norms above a rational prime, including both ideals when it splits. -/
private def weight (p : ℕ) := if p = 3 then p else p ^ 2

private lemma weight_eq (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (p : ℕ) (hp : p.Prime) :
    weight p = normAt p ^ (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : p = 3
  · subst p
    rw [ncard_primesOver_of_prime 3 K]
    decide
  have hd := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
  have hc := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [ramificationIdxIn_eq_of_not_dvd (m := 3) p K hd,
    inertiaDegIn_eq_of_not_dvd (m := 3) p K hd, one_mul, degree p hp h,
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, finrank 3 K,
    show Nat.totient 3 = 2 by decide] at hc
  simp only [weight, h, ↓reduceIte, normAt]
  split at hc <;> rename_i he
  · rw [ite_eq_left he, show (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 1 by omega, pow_one]
  · rw [ite_eq_right he, show (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 2 by omega]

private lemma weight_dvd {n p : ℕ} (hp : p.Prime) (hlt : normAt p < quadPrimeNorm K (n + 1)) :
    weight p ∣ quadPrimorialNorm K n := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := {P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P ≤ quadPrimeNorm K n}
  have hs : S.Finite := (Ring.HasFiniteQuotients.finite_absNorm_le _).subset
    (fun _ h => h.2.2)
  have ht : (primesOver (span {(p : ℤ)}) (𝓞 K)).Finite :=
    IsDedekindDomain.primesOver_finite _ _
  have hn : ∀ P ∈ ht.toFinset, P.IsPrime ∧ absNorm P = normAt p := by
    intro P hP
    obtain ⟨h₁, h₂⟩ := ht.mem_toFinset.mp hP
    exact ⟨h₁, norm_over p hp P⟩
  rw [quadPrimorialNorm, finprod_mem_eq_finite_toFinset_prod _ hs, weight_eq K p hp,
    Set.ncard_eq_toFinset_card _ ht, ← Finset.prod_const]
  have he : (∏ _P ∈ ht.toFinset, normAt p) = ∏ P ∈ ht.toFinset, absNorm P :=
    Finset.prod_congr rfl fun P hP => (hn P hP).2.symm
  rw [he]
  apply Finset.prod_dvd_prod_of_subset
  intro P hP
  obtain ⟨hp', he'⟩ := hn P hP
  have hb : P ≠ ⊥ := absNorm_eq_zero_iff.not.mp (by
    rw [he']
    exact (hp.pos.trans_le (normAt_ge p)).ne')
  exact hs.mem_toFinset.mpr ⟨hp', hb, earlier (he' ▸ hlt) ⟨P, hp', hb, rfl⟩⟩

private lemma primorial_pos' (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    0 < quadPrimorialNorm K n := by
  let S := {P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P ≤ quadPrimeNorm K n}
  have hs : S.Finite := (Ring.HasFiniteQuotients.finite_absNorm_le _).subset
    (fun _ h => h.2.2)
  rw [quadPrimorialNorm, finprod_mem_eq_finite_toFinset_prod _ hs]
  exact Finset.prod_pos fun P h => Nat.pos_of_ne_zero
    (absNorm_eq_zero_iff.not.mpr (hs.mem_toFinset.mp h).2.1)

/-- Bound the logarithm of the sixteenth power using the tangent to log at 256. -/
private lemma large_primorial (m : ℕ) (hm : 300 ≤ m) :
    (m + 1) ^ 16 < primorial m := by
  have hr : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have ht := chebyshev_theta_gt_one_third (m : ℝ) (by linarith)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at ht
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m + 1) / 2 ^ 8 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hl
  have hl' : Real.log (((m : ℝ) + 1) ^ 16) < Real.log (primorial m : ℝ) := by
    rw [Real.log_pow]
    norm_num at hl ⊢
    linarith [Real.log_two_lt_d9]
  have hpos : (0 : ℝ) < primorial m := by exact_mod_cast primorial_pos m
  exact_mod_cast (Real.log_lt_log_iff (by positivity) hpos).mp hl'

private lemma tail_bound {n : ℕ} (hx : 90000 < quadPrimeNorm K (n + 1)) :
    quadPrimeNorm K (n + 1) ^ 8 < quadPrimorialNorm K n := by
  let m := (quadPrimeNorm K (n + 1) - 1).sqrt
  have hm : 300 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have hd : primorial m ∣ quadPrimorialNorm K n := by
    rw [primorial_eq_prod_primesLE]
    refine Finset.prod_primes_dvd _ (fun _ h => (Nat.prime_of_mem_primesLE h).prime) ?_
    intro p hp
    obtain ⟨hle, hp'⟩ := Nat.mem_primesLE.mp hp
    have hs : p ^ 2 ≤ quadPrimeNorm K (n + 1) - 1 := Nat.le_sqrt'.mp hle
    have hn : normAt p ≤ p ^ 2 := by
      unfold normAt
      split <;> nlinarith
    have hw : p ∣ weight p := by
      unfold weight
      split
      · exact dvd_refl _
      · exact dvd_pow_self _ (by decide)
    exact hw.trans (weight_dvd hp' (by omega))
  have hu : quadPrimeNorm K (n + 1) - 1 < (m + 1) ^ 2 := Nat.lt_succ_sqrt' _
  calc
    quadPrimeNorm K (n + 1) ^ 8 ≤ ((m + 1) ^ 2) ^ 8 := Nat.pow_le_pow_left (by omega) _
    _ = (m + 1) ^ 16 := (pow_mul _ 2 8).symm
    _ < primorial m := large_primorial m hm
    _ ≤ quadPrimorialNorm K n := Nat.le_of_dvd (primorial_pos' K n) hd

/-- Rational primes whose prime ideals have norm at most the given bound. -/
private def smallPrimes (b : ℕ) :=
  (Finset.range (b + 1)).filter fun p => p.Prime ∧ normAt p ≤ b

private lemma next_gt {n b : ℕ} (hc : (smallPrimes b).card ≤ n) :
    b < quadPrimeNorm K (n + 1) := by
  rw [quadPrimeNorm_succ_eq_nth]
  by_contra! h
  have hi := infinite_setOfPred_exists_isPrime_ne_bot_absNorm_eq (K := K)
  let f := Nat.nth (fun x => ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P = x)
  have hs : (Finset.range (n + 1)).image f ⊆ (smallPrimes b).image normAt := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    have hin := Finset.mem_range.mp hi'
    have hl : f i ≤ b := ((Nat.nth_le_nth hi).mpr (Nat.le_of_lt_succ hin)).trans h
    obtain ⟨P, hp, hb, he⟩ := Nat.nth_mem_of_infinite hi i
    obtain ⟨p, hp', he'⟩ := normAt_mem P hp hb he
    have hle : normAt p ≤ b := he'.trans_le hl
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((normAt_ge p).trans hle)), hp', hle⟩, he'⟩
  have hh := (Finset.card_le_card hs).trans (Finset.card_image_le.trans hc)
  rw [Finset.card_image_of_injective _ (Nat.nth_injective hi), Finset.card_range] at hh
  omega

/-- Accumulate the contributions of rational primes in order of increasing ideal norm.
If the desired inequality fails, each partial product forces the next norm past
the following cutoff. -/
private lemma small_bound {x a k : ℕ} (ha : 0 < a) (hx : x ≤ 90000)
    (hd : ∀ p : ℕ, p.Prime → normAt p < x → weight p ∣ a)
    (h7 : 7 < x) (h13 : x ≤ 13 → k ≤ 2) (h19 : x ≤ 19 → k ≤ 3)
    (h25 : x ≤ 25 → k ≤ 5) (h31 : x ≤ 31 → k ≤ 6) (h37 : x ≤ 37 → k ≤ 7)
    (hk : k ≤ 8) : x ^ k < a := by
  by_contra! h
  have step (p : ℕ) {d : ℕ} (hd' : d ∣ a) (hp : p.Prime) (hlt : normAt p < x)
      (hc : d.Coprime (weight p)) : d * weight p ∣ a :=
    hc.mul_dvd_of_dvd_of_dvd hd' (hd p hp hlt)
  have force (b e : ℕ) {d : ℕ} (hd' : d ∣ a) (he : x ≤ b → k ≤ e)
      (hb : b ^ e < d) : b < x := by
    by_contra! hxb
    have hle := (Nat.pow_le_pow_left hxb k).trans (Nat.pow_le_pow_right (by omega) (he hxb))
    exact hb.not_ge (((Nat.le_of_dvd ha hd').trans h).trans hle)
  have d3 := hd 3 (by decide) (show 3 < x by omega)
  have d4 := step 2 d3 (by decide) (show 4 < x by omega) (by decide)
  have d7 := step 7 d4 (by decide) h7 (by decide)
  have d13 := step 13 d7 (by decide) (force 13 2 d7 h13 (by decide)) (by decide)
  have d19 := step 19 d13 (by decide) (force 19 3 d13 h19 (by decide)) (by decide)
  have d25 := step 5 d19 (by decide) (force 25 5 d19 h25 (by decide)) (by decide)
  have d31 := step 31 d25 (by decide) (force 31 6 d25 h31 (by decide)) (by decide)
  have d37 := step 37 d31 (by decide) (force 37 7 d31 h37 (by decide)) (by decide)
  have d43 := step 43 d37 (by decide) (force 43 8 d37 (fun _ => hk) (by decide)) (by decide)
  have d61 := step 61 d43 (by decide) (force 61 8 d43 (fun _ => hk) (by decide)) (by decide)
  have d67 := step 67 d61 (by decide) (force 67 8 d61 (fun _ => hk) (by decide)) (by decide)
  have d73 := step 73 d67 (by decide) (force 73 8 d67 (fun _ => hk) (by decide)) (by decide)
  have d79 := step 79 d73 (by decide) (force 79 8 d73 (fun _ => hk) (by decide)) (by decide)
  have d97 := step 97 d79 (by decide) (force 97 8 d79 (fun _ => hk) (by decide)) (by decide)
  have d103 := step 103 d97 (by decide) (force 103 8 d97 (fun _ => hk) (by decide)) (by decide)
  exact hx.not_gt (force 90000 8 d103 (fun _ => hk) (by decide))

end Helpers

/-- **Explicit primorial thresholds for the Eisenstein integers.** Let $K$ be a number field of
discriminant $-3$ (so $K \cong \mathbb{Q}(\sqrt{-3})$). Put $N(\pi_0) = 1$ and, for $n \ge 1$, let
$N(\pi_n)$ be the $n$-th smallest number that is the norm of a nonzero prime ideal of
$\mathcal{O}_K$; let $N(\pi_n\#)$ be the product of the norms of the nonzero prime ideals of
$\mathcal{O}_K$ of norm at most $N(\pi_n)$. For each pair $(\ell, n_\ell)$ among $(1, 3)$,
$(2, 4)$, $(3, 5)$, $(4, 5)$, $(5, 6)$, $(6, 7)$, $(7, 8)$ and every $n \ge n_\ell$,
$N(\pi_{n+1})^{\ell+1} < N(\pi_n\#)$.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Proposition 6
(`integers-2026-A110-prop-6`). -/
public theorem eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm {K : Type*} [Field K]
    [NumberField K]
    (hK : discr K = -3) :
    ∀ p ∈ [(1, 3), (2, 4), (3, 5), (4, 5), (5, 6), (6, 7), (7, 8)], ∀ n ≥ p.2,
      quadPrimeNorm K (n + 1) ^ (p.1 + 1) < quadPrimorialNorm K n
    := by
  have : IsCyclotomicExtension {3} ℚ K := cyclotomic_three hK
  rintro ⟨l, m⟩ hp n hn
  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hp
  change m ≤ n at hn
  change quadPrimeNorm K (n + 1) ^ (l + 1) < quadPrimorialNorm K n
  have hk : l + 1 ≤ 8 := by omega
  by_cases hx : 90000 < quadPrimeNorm K (n + 1)
  · exact (Nat.pow_le_pow_right (by omega) hk).trans_lt (tail_bound hx)
  refine small_bound (primorial_pos' K n) (le_of_not_gt hx) (fun _ => weight_dvd)
    (next_gt (le_trans (show (smallPrimes 7).card ≤ 3 by decide) (by omega)))
    ?_ ?_ ?_ ?_ ?_ hk
  · intro h
    have hnlt := mt (next_gt (K := K) (n := n) (b := 13)) h.not_gt
    have : (smallPrimes 13).card ≤ 4 := by decide
    omega
  · intro h
    have hnlt := mt (next_gt (K := K) (n := n) (b := 19)) h.not_gt
    have : (smallPrimes 19).card ≤ 5 := by decide
    omega
  · intro h
    have hnlt := mt (next_gt (K := K) (n := n) (b := 25)) h.not_gt
    have : (smallPrimes 25).card ≤ 6 := by decide
    omega
  · intro h
    have hnlt := mt (next_gt (K := K) (n := n) (b := 31)) h.not_gt
    have : (smallPrimes 31).card ≤ 7 := by decide
    omega
  · intro h
    have hnlt := mt (next_gt (K := K) (n := n) (b := 37)) h.not_gt
    have : (smallPrimes 37).card ≤ 8 := by decide
    omega

end

end MetaMathlibExt
