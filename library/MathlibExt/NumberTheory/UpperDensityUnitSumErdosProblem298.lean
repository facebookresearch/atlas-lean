/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-!
# Unit sums in sets of positive upper density (Erdős Problem 298)

Every set of positive integers of positive upper density contains a finite subset whose
reciprocals sum to `1`.

Source: T. F. Bloom, *On a density conjecture about unit fractions*, arXiv:2112.03726v2,
Theorem 2.
-/

namespace MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #298, https://www.erdosproblems.com/298 (status PROVED
(LEAN)); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980). UnsolvedMath record UM-30006813 (`EP-298`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Positive density is read as positive upper density (`δ N ≤ |A ∩ [1, N]|` for infinitely many `N`),
the weaker hypothesis that Bloom proves, so the statement is the strongest form; `A` is a set of
positive integers. Compared with the formal-conjectures statement `ErdosProblems/298.lean`
(equivalent; no code imported).
-/

open Filter

/-- Erdős Problem 298: every set `A` of positive integers of positive upper density contains a
finite `S` with `∑_{n ∈ S} 1/n = 1`. -/
def positiveUpperDensityHasUnitSum : Prop :=
  ∀ A : Set ℕ, 0 ∉ A →
    (∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, δ * N ≤ (A ∩ Set.Icc 1 N).ncard) →
      ∃ S : Finset ℕ, (S : Set ℕ) ⊆ A ∧ ∑ n ∈ S, (1 : ℚ) / n = 1

end

open Finset

/-- Pigeonhole: many disjoint parts with reciprocal sums `1/d`, `d ≤ D`, give a unit sum. -/
private lemma unitSum_of_parts (D : ℕ) (F : Finset (Finset ℕ))
    (hdisj : (F : Set (Finset ℕ)).PairwiseDisjoint id)
    (hval : ∀ T ∈ F, ∃ d ∈ Icc 1 D, ∑ n ∈ T, (1 : ℚ) / n = 1 / d)
    (hcard : D * D < F.card) :
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  classical
  let dT : Finset ℕ → ℕ := fun T => if h : T ∈ F then Classical.choose (hval T h) else 1
  have hdT : ∀ T ∈ F, dT T ∈ Icc 1 D ∧ ∑ n ∈ T, (1 : ℚ) / n = 1 / (dT T) := by
    intro T hT
    simp only [dT, hT, ↓reduceDIte]
    exact Classical.choose_spec (hval T hT)
  have hmaps : ∀ T ∈ F, dT T ∈ Icc 1 D := fun T hT => (hdT T hT).1
  obtain ⟨y, hy, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (by rwa [Nat.card_Icc, Nat.add_sub_cancel])
  have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
  have hyD : y ≤ D := (Finset.mem_Icc.mp hy).2
  obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq
    (show y ≤ (F.filter fun T => dT T = y).card by omega)
  refine ⟨G.biUnion id, Finset.biUnion_subset_biUnion_of_subset_left _
    (hGsub.trans (Finset.filter_subset _ _)), ?_⟩
  have hGF : ∀ T ∈ G, T ∈ F ∧ dT T = y := fun T hT => Finset.mem_filter.mp (hGsub hT)
  rw [Finset.sum_biUnion (hdisj.subset fun T hT => (hGF T hT).1)]
  calc ∑ T ∈ G, ∑ n ∈ id T, (1 : ℚ) / n = ∑ T ∈ G, (1 : ℚ) / y := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [id, (hdT T (hGF T hT).1).2, (hGF T hT).2]
    _ = 1 := by
        rw [Finset.sum_const, hGcard, nsmul_eq_mul]
        have : (y : ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
        field_simp

/-! ### Notation for the density argument -/

/-- `log log N`. -/
private noncomputable def LL (N : ℕ) : ℝ := Real.log (Real.log N)

/-- The reciprocal sum of a finite set. -/
private noncomputable def rs (A : Finset ℕ) : ℝ := ∑ n ∈ A, (1 : ℝ) / n

/-- The prime powers exactly dividing `n`. -/
private def ppf (n : ℕ) : Finset ℕ := n.primeFactors.image fun p => p ^ n.factorization p

/-- The prime powers exactly dividing some element of `A`. -/
private def ppA (A : Finset ℕ) : Finset ℕ := A.biUnion ppf

/-- The elements `n` of `A` with `q ∣ n` and `q` coprime to `n / q`. -/
private def loc (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  A.filter fun n => q ∣ n ∧ Nat.Coprime q (n / q)

/-- The weighted reciprocal sum `∑_{n ∈ loc A q} q / n`. -/
private noncomputable def rsq (A : Finset ℕ) (q : ℕ) : ℝ := ∑ n ∈ loc A q, (q : ℝ) / n

/-- `n` divides some integer in `[c - w, c + w]`. -/
private def hits (n : ℕ) (c : ℤ) (w : ℕ) : Prop :=
  ∃ x : ℤ, c - w ≤ x ∧ x ≤ c + w ∧ (n : ℤ) ∣ x

open Classical in
/-- The interval condition of the circle method: for every integer interval `[c - w, c + w]`,
either many elements of `A` divide no element of it, or one element of it is divisible by every
prime power `q` for which few elements of `loc A q` miss it. -/
private def GoodIntervals (A : Finset ℕ) (M w : ℕ) (η T₀ : ℝ) : Prop :=
  ∀ c : ℤ, T₀ ≤ ((A.filter fun n => ¬ hits n c w).card : ℝ) ∨
    ∃ x : ℤ, c - w ≤ x ∧ x ≤ c + w ∧ ∀ q ∈ ppA A,
      (((loc A q).filter fun n => ¬ hits n c w).card : ℝ) < η * M / q → (q : ℤ) ∣ x

/-! ### Prime powers exactly dividing an integer -/

private lemma mem_ppf {n q : ℕ} : q ∈ ppf n ↔ ∃ p ∈ n.primeFactors, p ^ n.factorization p = q := by
  simp [ppf]

private lemma ppf_injOn (n : ℕ) :
    Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
  intro p hp p' hp' h
  simp only [Finset.mem_coe, Nat.mem_primeFactors] at hp hp'
  have h1 : 0 < n.factorization p := hp.1.factorization_pos_of_dvd hp.2.2 hp.2.1
  have h2 : 0 < n.factorization p' := hp'.1.factorization_pos_of_dvd hp'.2.2 hp'.2.1
  simp only at h
  have hdvd : p ∣ p' ^ n.factorization p' := h ▸ dvd_pow_self p h1.ne'
  exact (Nat.prime_dvd_prime_iff_eq hp.1 hp'.1).mp (hp.1.dvd_of_dvd_pow hdvd)

private lemma card_ppf (n : ℕ) : (ppf n).card = n.primeFactors.card :=
  Finset.card_image_of_injOn (ppf_injOn n)

private lemma prod_ppf {n : ℕ} (hn : n ≠ 0) : ∏ q ∈ ppf n, q = n := by
  rw [ppf, Finset.prod_image (ppf_injOn n)]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma isPrimePow_of_mem_ppf {n q : ℕ} (h : q ∈ ppf n) : IsPrimePow q := by
  obtain ⟨p, hp, rfl⟩ := mem_ppf.mp h
  rw [Nat.mem_primeFactors] at hp
  exact (Nat.Prime.isPrimePow hp.1).pow (hp.1.factorization_pos_of_dvd hp.2.2 hp.2.1).ne'

private lemma dvd_of_mem_ppf {n q : ℕ} (h : q ∈ ppf n) : q ∣ n := by
  obtain ⟨p, hp, rfl⟩ := mem_ppf.mp h
  exact Nat.ordProj_dvd n p

private lemma coprime_of_mem_ppf {n q : ℕ} (h : q ∈ ppf n) : Nat.Coprime q (n / q) := by
  obtain ⟨p, hp, rfl⟩ := mem_ppf.mp h
  rw [Nat.mem_primeFactors] at hp
  exact Nat.coprime_ordCompl hp.1 hp.2.2 |>.pow_left _

private lemma mem_ppf_of {n q : ℕ} (hn : n ≠ 0) (hq : IsPrimePow q) (hdvd : q ∣ n)
    (hcop : Nat.Coprime q (n / q)) : q ∈ ppf n := by
  obtain ⟨p, r, hp, hr, rfl⟩ := hq
  rw [← Nat.prime_iff] at hp
  rw [mem_ppf]
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hr.ne').trans hdvd, hn⟩, ?_⟩
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hn hm
  have hpm : ¬ p ∣ m := by
    have hq0 : 0 < p ^ r := pow_pos hp.pos r
    rw [hm, Nat.mul_div_cancel_left m hq0] at hcop
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp
      (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hr.ne') hcop)
  rw [hm, Nat.factorization_mul (pow_pos hp.pos r).ne' hm0, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]

private lemma mem_loc_iff {A : Finset ℕ} {q n : ℕ} (h0 : ∀ m ∈ A, m ≠ 0) (hq : IsPrimePow q) :
    n ∈ loc A q ↔ n ∈ A ∧ q ∈ ppf n := by
  constructor
  · intro h
    rw [loc, Finset.mem_filter] at h
    exact ⟨h.1, mem_ppf_of (h0 n h.1) hq h.2.1 h.2.2⟩
  · rintro ⟨hn, hqn⟩
    exact Finset.mem_filter.mpr ⟨hn, dvd_of_mem_ppf hqn, coprime_of_mem_ppf hqn⟩

/-- Exchanging the product over prime powers and the product over elements. -/
private lemma prod_ppA_loc {A : Finset ℕ} (h0 : ∀ m ∈ A, m ≠ 0) (f : ℕ → ℝ) :
    ∏ q ∈ ppA A, ∏ n ∈ loc A q, f n = ∏ n ∈ A, f n ^ n.primeFactors.card := by
  rw [Finset.prod_comm' (t' := A) (s' := ppf)]
  · refine Finset.prod_congr rfl fun n _ => ?_
    rw [Finset.prod_const, card_ppf]
  · intro q n
    constructor
    · rintro ⟨hq, hn⟩
      have hqp : IsPrimePow q := by
        obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hq
        exact isPrimePow_of_mem_ppf hm
      exact ((mem_loc_iff h0 hqp).mp hn).symm
    · rintro ⟨hqn, hn⟩
      exact ⟨Finset.mem_biUnion.mpr ⟨n, hn, hqn⟩,
        (mem_loc_iff h0 (isPrimePow_of_mem_ppf hqn)).mpr ⟨hn, hqn⟩⟩

/-- If every prime power of `ppA A` divides `x`, every element of `A` divides `x`. -/
private lemma dvd_of_forall_ppA {A : Finset ℕ} (h0 : ∀ m ∈ A, m ≠ 0) {x : ℤ}
    (hx : ∀ q ∈ ppA A, (q : ℤ) ∣ x) : ∀ n ∈ A, (n : ℤ) ∣ x := by
  intro n hn
  have : ((∏ q ∈ ppf n, q : ℕ) : ℤ) ∣ x := by
    push_cast
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := mem_ppf.mp ha
      obtain ⟨p', hp', rfl⟩ := mem_ppf.mp hb
      have hpp' : p ≠ p' := by rintro rfl; exact hab rfl
      rw [Nat.mem_primeFactors] at hp hp'
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by
        rw [Int.gcd_natCast_natCast]
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp.1 hp'.1).mpr hpp')))
    · intro q hq
      exact hx q (Finset.mem_biUnion.mpr ⟨n, hn, hq⟩)
  rwa [prod_ppf (h0 n hn)] at this


/-! ### Fourier analysis -/

/-- `e(x) = exp(2πix)`. -/
private noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

private lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma ee_zero : ee 0 = 1 := by simp [ee]

private lemma ee_int (k : ℤ) : ee k = 1 := by
  unfold ee
  rw [show (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma ee_add_int (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by
  rw [ee_add, ee_int, mul_one]

private lemma ee_neg (x : ℝ) : ee (-x) = starRingEnd ℂ (ee x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private lemma ee_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, ee (f i) = ee (∑ i ∈ s, f i) := by
  unfold ee
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

private lemma sum_ee_eq_ite (Q : ℕ) (hQ : 0 < Q) (k : ℤ) :
    ∑ h ∈ range Q, ee ((h : ℝ) * k / Q) = if (Q : ℤ) ∣ k then (Q : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q) with hζ
  have hprim : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hterm : ∀ h : ℕ, ee ((h : ℝ) * k / Q) = (ζ ^ k) ^ h := by
    intro h
    rw [← zpow_natCast, ← zpow_mul, hζ, ← Complex.exp_int_mul]
    unfold ee; congr 1; push_cast; field_simp
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨c, rfl⟩ := hdvd
    rw [zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow]
    simp
  · have hne : ζ ^ k ≠ 1 := by
      intro h; exact hdvd ((hprim.zpow_eq_one_iff_dvd k).mp h)
    have hpow : (ζ ^ k) ^ Q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one,
        one_zpow]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- Counting subsets with a weighted sum divisible by `Q`, by orthogonality. -/
private lemma count_formula (B : Finset ℕ) (Q : ℕ) (hQ : 0 < Q) (c : ℕ → ℤ) :
    (Q : ℂ) * ((B.powerset.filter (fun S => (Q : ℤ) ∣ ∑ n ∈ S, c n)).card : ℂ) =
      ∑ h ∈ range Q, ∏ n ∈ B, (1 + ee ((h : ℝ) * c n / Q)) := by
  have hprod : ∀ h : ℕ, ∏ n ∈ B, (1 + ee ((h : ℝ) * c n / Q)) =
      ∑ S ∈ B.powerset, ee ((h : ℝ) * ((∑ n ∈ S, c n : ℤ) : ℝ) / Q) := by
    intro h
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ee_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
  simp_rw [hprod]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sum_ee_eq_ite Q hQ]
  split_ifs <;> simp

/-- `1 + e(θ) = e(θ/2) · 2 cos(πθ)`. -/
private lemma one_add_ee (θ : ℝ) :
    1 + ee θ = ee (θ / 2) * (2 * (Real.cos (Real.pi * θ) : ℂ)) := by
  have h1 : ee θ = ee (θ / 2) * ee (θ / 2) := by rw [← ee_add]; congr 1; ring
  have h2 : (2 * (Real.cos (Real.pi * θ) : ℂ)) = ee (θ / 2) + ee (-(θ / 2)) := by
    unfold ee
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  rw [h2, mul_add, ← ee_add, ← ee_add, show θ / 2 + θ / 2 = θ by ring,
    show θ / 2 + -(θ / 2) = 0 by ring, ee_zero, add_comm]

private lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_one_add_ee (θ : ℝ) : ‖1 + ee θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
  rw [one_add_ee, norm_mul, norm_ee, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-! ### Cosine estimates -/

/-- `cos (π x) ≤ exp (-x²)` for `0 ≤ x ≤ 1/2`. -/
private lemma cos_pi_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.cos (Real.pi * x) ≤ Real.exp (-x ^ 2) := by
  have hpi := Real.pi_pos
  have ht0 : 0 ≤ Real.pi * x / 2 := by positivity
  have ht1 : Real.pi * x / 2 ≤ Real.pi / 2 := by nlinarith
  have hsin := Real.mul_le_sin ht0 ht1
  have hcos : Real.cos (Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x / 2) ^ 2 := by
    rw [show Real.pi * x = 2 * (Real.pi * x / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring_nf
  have h1 : 2 / Real.pi * (Real.pi * x / 2) = x := by field_simp
  rw [h1] at hsin
  have h2 : x ^ 2 ≤ Real.sin (Real.pi * x / 2) ^ 2 := by
    exact pow_le_pow_left₀ hx0 hsin 2
  have h3 : Real.cos (Real.pi * x) ≤ 1 - x ^ 2 := by rw [hcos]; nlinarith
  linarith [Real.add_one_le_exp (-x ^ 2)]

/-- `|cos (π c / n)|` is small when `n` divides no integer within distance `w` of `c`. -/
private lemma abs_cos_le_of_not_hits {n N w : ℕ} {c : ℤ} (hn : 0 < n) (hnN : n ≤ N)
    (h : ¬ hits n c w) :
    |Real.cos (Real.pi * ((c : ℝ) / n))| ≤ Real.exp (-(((w : ℝ) + 1) / N) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℤ := c % n with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg c (by exact_mod_cast hn.ne')
  have hrn : r < n := Int.emod_lt_of_pos c (by exact_mod_cast hn)
  set q : ℤ := c / n with hq
  have hcr : c = n * q + r := by rw [hr, hq]; linarith [Int.emod_add_mul_ediv c (n : ℤ)]
  have hwr : (w : ℤ) < r := by
    by_contra hle
    have hle : r ≤ w := not_lt.mp hle
    exact h ⟨c - r, by omega, by omega, ⟨q, by linarith⟩⟩
  have hwr' : (w : ℤ) < n - r := by
    by_contra hle
    have hle : (n : ℤ) - r ≤ w := not_lt.mp hle
    exact h ⟨c + (n - r), by omega, by omega, ⟨q + 1, by rw [mul_add]; linarith⟩⟩
  -- reduce to the residue
  have hcos : |Real.cos (Real.pi * ((c : ℝ) / n))| = |Real.cos (Real.pi * ((r : ℝ) / n))| := by
    have : Real.pi * ((c : ℝ) / n) = Real.pi * ((r : ℝ) / n) + ((q : ℤ) : ℝ) * Real.pi := by
      have hc' : (c : ℝ) = n * ((q : ℤ) : ℝ) + r := by exact_mod_cast hcr
      rw [hc']; field_simp; ring
    rw [this, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hcos]
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) < n := hn'
    linarith [show (n : ℝ) ≤ N by exact_mod_cast hnN]
  have hkey : ∀ d : ℤ, (w : ℤ) < d → 2 * d ≤ n →
      Real.cos (Real.pi * ((d : ℝ) / n)) ≤ Real.exp (-(((w : ℝ) + 1) / N) ^ 2) := by
    intro d hwd hdn
    have hd0 : (0 : ℝ) ≤ (d : ℝ) / n := by
      apply div_nonneg _ hn'.le; exact_mod_cast (show (0 : ℤ) ≤ d by omega)
    have hd1 : (d : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn']; have : (2 * d : ℝ) ≤ n := by exact_mod_cast hdn
      linarith
    refine (cos_pi_le_exp hd0 hd1).trans (Real.exp_le_exp.mpr ?_)
    have hw1 : (w : ℝ) + 1 ≤ d := by exact_mod_cast (show (w : ℤ) + 1 ≤ d by omega)
    have h1 : ((w : ℝ) + 1) / N ≤ (d : ℝ) / n := by
      calc ((w : ℝ) + 1) / N ≤ (d : ℝ) / N := div_le_div_of_nonneg_right hw1 hNpos.le
        _ ≤ (d : ℝ) / n := div_le_div_of_nonneg_left (by linarith) hn'
          (by exact_mod_cast hnN)
    have h0 : (0 : ℝ) ≤ ((w : ℝ) + 1) / N := by positivity
    nlinarith
  rcases le_or_gt (2 * r) n with h2 | h2
  · have hc0 : 0 ≤ Real.cos (Real.pi * ((r : ℝ) / n)) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have : (0 : ℝ) ≤ (r : ℝ) / n := div_nonneg (by exact_mod_cast hr0) hn'.le
        linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le this]
      · have : (r : ℝ) / n ≤ 1 / 2 := by
          rw [div_le_iff₀ hn']; have : (2 * r : ℝ) ≤ n := by exact_mod_cast h2
          linarith
        nlinarith [Real.pi_pos]
    rw [abs_of_nonneg hc0]
    exact hkey r hwr h2
  · have heq : Real.cos (Real.pi * ((r : ℝ) / n)) =
        -Real.cos (Real.pi * (((n - r : ℤ) : ℝ) / n)) := by
      have : Real.pi * ((r : ℝ) / n) = Real.pi - Real.pi * (((n - r : ℤ) : ℝ) / n) := by
        push_cast; field_simp; ring
      rw [this, Real.cos_pi_sub]
    have hc0 : 0 ≤ Real.cos (Real.pi * (((n - r : ℤ) : ℝ) / n)) := by
      apply Real.cos_nonneg_of_mem_Icc
      have hpos : (0 : ℝ) ≤ ((n - r : ℤ) : ℝ) / n :=
        div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ n - r by omega)) hn'.le
      have hle : ((n - r : ℤ) : ℝ) / n ≤ 1 / 2 := by
        rw [div_le_iff₀ hn']
        have : (2 * (n - r) : ℝ) ≤ n := by exact_mod_cast (show 2 * ((n : ℤ) - r) ≤ n by omega)
        push_cast; linarith
      constructor <;> nlinarith [Real.pi_pos]
    rw [heq, abs_neg, abs_of_nonneg hc0]
    exact hkey (n - r) hwr' (by omega)


/-! ### The Fourier coefficients -/

/-- The Fourier coefficient `∏_{n ∈ A} (1 + e(k s / n))`. -/
private noncomputable def Pk (A : Finset ℕ) (k : ℕ) (s : ℝ) : ℂ :=
  ∏ n ∈ A, (1 + ee ((k : ℝ) * s / n))

private lemma Pk_eq (A : Finset ℕ) (k : ℕ) (s : ℝ) :
    Pk A k s = ee ((k : ℝ) * s * rs A / 2) *
      ((2 : ℂ) ^ A.card * ((∏ n ∈ A, Real.cos (Real.pi * ((k : ℝ) * s / n)) : ℝ) : ℂ)) := by
  unfold Pk
  simp_rw [one_add_ee]
  rw [Finset.prod_mul_distrib, ee_sum, Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  · congr 1
    rw [rs, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  · push_cast; rfl

private lemma re_Pk (A : Finset ℕ) (k : ℕ) (s : ℝ) :
    (Pk A k s).re = 2 ^ A.card * Real.cos (Real.pi * ((k : ℝ) * s * rs A)) *
      ∏ n ∈ A, Real.cos (Real.pi * ((k : ℝ) * s / n)) := by
  rw [Pk_eq]
  set c := ∏ n ∈ A, Real.cos (Real.pi * ((k : ℝ) * s / n))
  have h2 : ((2 : ℂ) ^ A.card * (c : ℂ)) = ((2 ^ A.card * c : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  unfold ee
  rw [show (2 * Real.pi * Complex.I * (((k : ℝ) * s * rs A / 2 : ℝ) : ℂ)) =
      ((Real.pi * ((k : ℝ) * s * rs A) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]
  ring

private lemma norm_Pk (A : Finset ℕ) (k : ℕ) (s : ℝ) :
    ‖Pk A k s‖ = 2 ^ A.card * ∏ n ∈ A, |Real.cos (Real.pi * ((k : ℝ) * s / n))| := by
  unfold Pk
  rw [norm_prod]
  simp_rw [norm_one_add_ee]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private lemma Pk_zero (A : Finset ℕ) (k : ℕ) : Pk A k 0 = 2 ^ A.card := by
  unfold Pk
  simp [ee_zero, Finset.prod_const]
  norm_num

/-- Reflection: `P(L' - s) = conj (P(s))` when every element of `A` divides `k L'`. -/
private lemma Pk_reflect (A : Finset ℕ) (k L' : ℕ) (hdiv : ∀ n ∈ A, n ∣ k * L') (s : ℕ)
    (hs : s ≤ L') : Pk A k ((L' - s : ℕ) : ℝ) = starRingEnd ℂ (Pk A k s) := by
  unfold Pk
  rw [map_prod]
  refine Finset.prod_congr rfl fun n hn => ?_
  rw [map_add, map_one, ← ee_neg]
  congr 1
  obtain ⟨m, hm⟩ := hdiv n hn
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have : (k : ℝ) * ((L' - s : ℕ) : ℝ) / n = -((k : ℝ) * s / n) + (m : ℤ) := by
    rw [Nat.cast_sub hs]
    have hkm : (k : ℝ) * L' = n * m := by exact_mod_cast hm
    field_simp
    push_cast
    linarith [hkm]
  rw [this, ee_add_int]

/-- The major arcs contribute at least the term `s = 0`. -/
private lemma re_sum_ge (f : ℕ → ℂ) (L' w' : ℕ) (hw : 2 * w' < L')
    (hconj : ∀ t ∈ Finset.Icc 1 w', f (L' - t) = starRingEnd ℂ (f t))
    (hre : ∀ t ∈ Finset.Icc 1 w', 0 ≤ (f t).re) :
    (f 0).re - ∑ s ∈ (Finset.range L').filter (fun s => w' < s ∧ s + w' < L'), ‖f s‖ ≤
      (∑ s ∈ Finset.range L', f s).re := by
  classical
  set minor := (Finset.range L').filter (fun s => w' < s ∧ s + w' < L')
  set high := (Finset.range L').filter (fun s => w' < s ∧ L' ≤ s + w')
  have hlow : (Finset.range L').filter (fun s => s ≤ w') = insert 0 (Finset.Icc 1 w') := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsplit : ∑ s ∈ Finset.range L', f s =
      (f 0 + ∑ t ∈ Finset.Icc 1 w', f t) + (∑ s ∈ minor, f s + ∑ s ∈ high, f s) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L') (fun s => s ≤ w'), hlow,
      Finset.sum_insert (by simp)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range L').filter fun s => ¬ s ≤ w')
      (fun s => s + w' < L'), Finset.filter_filter, Finset.filter_filter]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s; simp only [minor, Finset.mem_filter, Finset.mem_range]; omega
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s; simp only [high, Finset.mem_filter, Finset.mem_range]; omega
  have hhigh : ∑ s ∈ high, f s = ∑ t ∈ Finset.Icc 1 w', f (L' - t) := by
    refine Finset.sum_nbij' (fun s => L' - s) (fun t => L' - t) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [high, Finset.mem_filter, Finset.mem_range] at hs
      simp only [Finset.mem_Icc]; omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      simp only [high, Finset.mem_filter, Finset.mem_range]; omega
    · intro s hs
      simp only [high, Finset.mem_filter, Finset.mem_range] at hs
      omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      omega
    · intro s hs
      simp only [high, Finset.mem_filter, Finset.mem_range] at hs
      congr 1; omega
  rw [hsplit, hhigh, Complex.add_re, Complex.add_re, Complex.add_re]
  have hpair : 0 ≤ (∑ t ∈ Finset.Icc 1 w', (f t + f (L' - t))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun t ht => ?_
    rw [hconj t ht, Complex.add_re, Complex.conj_re]
    linarith [hre t ht]
  have hpair' : 0 ≤ (∑ t ∈ Finset.Icc 1 w', f t).re + (∑ t ∈ Finset.Icc 1 w', f (L' - t)).re := by
    rw [← Complex.add_re, ← Finset.sum_add_distrib]; exact hpair
  have hminor : -(∑ s ∈ minor, ‖f s‖) ≤ (∑ s ∈ minor, f s).re := by
    have := Complex.abs_re_le_norm (∑ s ∈ minor, f s)
    have h2 := norm_sum_le minor f
    linarith [neg_abs_le (∑ s ∈ minor, f s).re]
  linarith

/-! ### Minor arc estimates -/

/-- A product of factors in `[0, 1]`, of which those in `B` are at most `exp (-a)`. -/
private lemma prod_le_exp_of_bad {ι : Type*} (A B : Finset ι) (hBA : B ⊆ A) (f : ι → ℝ)
    (a : ℝ) (hf0 : ∀ i ∈ A, 0 ≤ f i) (hf1 : ∀ i ∈ A, f i ≤ 1)
    (hB : ∀ i ∈ B, f i ≤ Real.exp (-a)) :
    ∏ i ∈ A, f i ≤ Real.exp (-(a * B.card)) := by
  classical
  rw [← Finset.prod_sdiff hBA]
  have h1 : ∏ i ∈ A \ B, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => hf0 i (Finset.sdiff_subset hi))
      (fun i hi => hf1 i (Finset.sdiff_subset hi))
  have h2 : ∏ i ∈ B, f i ≤ ∏ _i ∈ B, Real.exp (-a) :=
    Finset.prod_le_prod₀ (fun i hi => hf0 i (hBA hi)) hB
  rw [Finset.prod_const, ← Real.exp_nat_mul] at h2
  have h3 : 0 ≤ ∏ i ∈ B, f i := Finset.prod_nonneg fun i hi => hf0 i (hBA hi)
  calc (∏ i ∈ A \ B, f i) * ∏ i ∈ B, f i ≤ 1 * ∏ i ∈ B, f i :=
        mul_le_mul_of_nonneg_right h1 h3
    _ ≤ Real.exp (-(a * B.card)) := by
        rw [one_mul]; refine h2.trans (le_of_eq ?_); congr 1; ring

/-- Multiples of `m > 0` in an interval of integers of length `len`. -/
private lemma card_multiples_Ico (t : ℤ) (len m : ℕ) (hm : 0 < m) :
    (((Finset.Ico t (t + len)).filter fun y => (m : ℤ) ∣ y).card : ℝ) ≤ len / (m : ℝ) + 2 := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hinj : ((Finset.Ico t (t + len)).filter fun y => (m : ℤ) ∣ y).card ≤
      (Finset.Icc (t / m) ((t + len) / m)).card := by
    refine Finset.card_le_card_of_injOn (fun y => y / m) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hy
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_le_ediv hm' hy.1.1, Int.ediv_le_ediv hm' hy.1.2.le⟩
    · intro y hy y' hy' h
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hy hy'
      simp only at h
      rw [← Int.ediv_mul_cancel hy.2, ← Int.ediv_mul_cancel hy'.2, h]
  rw [Int.card_Icc] at hinj
  have h1 : ((t + len) / m : ℤ) * m ≤ t + len := Int.ediv_mul_le _ hm'.ne'
  have h2 : t < (t / m + 1 : ℤ) * m := Int.lt_ediv_add_one_mul_self t hm'
  have hR : ((((t + len) / m + 1 - t / m : ℤ)) : ℝ) ≤ len / (m : ℝ) + 2 := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have h1' : (((t + len) / m : ℤ) : ℝ) * m ≤ t + len := by exact_mod_cast h1
    have h2' : (t : ℝ) < ((t / m : ℤ) + 1 : ℝ) * m := by exact_mod_cast h2
    have : (((t + len) / m : ℤ) : ℝ) - ((t / m : ℤ) : ℝ) < len / (m : ℝ) + 1 := by
      rw [← sub_pos]
      have key : ((((t + len) / m : ℤ) : ℝ) - ((t / m : ℤ) : ℝ)) * m < (len / (m : ℝ) + 1) * m := by
        rw [add_mul, div_mul_cancel₀ _ hmR.ne']; nlinarith
      have := lt_of_mul_lt_mul_right key hmR.le
      linarith
    push_cast; linarith
  have hnat : ((((Finset.Ico t (t + len)).filter fun y => (m : ℤ) ∣ y).card : ℤ)) ≤
      (t + len) / m + 1 - t / m := by
    have hmono : t / m ≤ (t + len) / m := Int.ediv_le_ediv hm' (by omega)
    have := hinj; omega
  calc (((Finset.Ico t (t + len)).filter fun y => (m : ℤ) ∣ y).card : ℝ)
      = ((((Finset.Ico t (t + len)).filter fun y => (m : ℤ) ∣ y).card : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ ((((t + len) / m + 1 - t / m : ℤ)) : ℝ) := by exact_mod_cast hnat
    _ ≤ len / (m : ℝ) + 2 := hR

open Classical in
/-- Multiples of `m > 0` among `k s + t`, `s < L'`, `|t| ≤ w`. -/
private lemma card_near_multiples (k L' w m : ℕ) (hk : 1 ≤ k) (hm : 0 < m) :
    (((Finset.range L').filter fun s : ℕ =>
        ∃ x : ℤ, (k * s : ℕ) - (w : ℤ) ≤ x ∧ x ≤ (k * s : ℕ) + (w : ℤ) ∧ (m : ℤ) ∣ x).card : ℝ) ≤
      (2 * w + 1) * ((k * L' : ℕ) / (m : ℝ) + 2) := by
  classical
  set T := Finset.Icc (-(w : ℤ)) w
  have hsub : ((Finset.range L').filter fun s : ℕ =>
        ∃ x : ℤ, (k * s : ℕ) - (w : ℤ) ≤ x ∧ x ≤ (k * s : ℕ) + (w : ℤ) ∧ (m : ℤ) ∣ x) ⊆
      T.biUnion fun t => (Finset.range L').filter fun s : ℕ => (m : ℤ) ∣ (k * s : ℕ) + t := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨hsr, x, hx1, hx2, hxm⟩ := hs
    rw [Finset.mem_biUnion]
    exact ⟨x - (k * s : ℕ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_filter.mpr ⟨hsr, by simpa using hxm⟩⟩
  have hfib : ∀ t ∈ T, (((Finset.range L').filter fun s : ℕ =>
      (m : ℤ) ∣ (k * s : ℕ) + t).card : ℝ) ≤ (k * L' : ℕ) / (m : ℝ) + 2 := by
    intro t _
    have hinj : ((Finset.range L').filter fun s : ℕ => (m : ℤ) ∣ (k * s : ℕ) + t).card ≤
        ((Finset.Ico t (t + (k * L' : ℕ))).filter fun y => (m : ℤ) ∣ y).card := by
      refine Finset.card_le_card_of_injOn (fun s => (k * s : ℕ) + t) ?_ ?_
      · intro s hs
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs
        simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
        refine ⟨⟨by omega, ?_⟩, hs.2⟩
        have : k * s < k * L' := Nat.mul_lt_mul_of_pos_left hs.1 (by omega)
        omega
      · intro s _ s' _ h
        simp only at h
        have : k * s = k * s' := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hle := card_multiples_Ico t (k * L') m hm
    exact (by exact_mod_cast hinj : (_ : ℝ) ≤ _).trans hle
  calc _ ≤ (((T.biUnion fun t => (Finset.range L').filter fun s : ℕ =>
          (m : ℤ) ∣ (k * s : ℕ) + t)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ t ∈ T, (((Finset.range L').filter fun s : ℕ =>
          (m : ℤ) ∣ (k * s : ℕ) + t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, ((k * L' : ℕ) / (m : ℝ) + 2) := Finset.sum_le_sum hfib
    _ = (2 * w + 1) * ((k * L' : ℕ) / (m : ℝ) + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        have : ((w : ℤ) + 1 - -(w : ℤ)).toNat = 2 * w + 1 := by omega
        simp only [T, Int.card_Icc, this]
        push_cast; ring


/-- `(1 + c)^m - 1 ≤ 2 c m` when `c m ≤ 1/2`. -/
private lemma one_add_pow_sub_one_le (c : ℝ) (m : ℕ) (hc : 0 ≤ c) (hcm : c * m ≤ 1 / 2) :
    (1 + c) ^ m - 1 ≤ 2 * (c * m) := by
  have h1 : (1 + c) ^ m ≤ Real.exp (c * m) := by
    calc (1 + c) ^ m ≤ Real.exp c ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp c]) m
      _ = Real.exp (c * m) := by rw [← Real.exp_nat_mul]; ring_nf
  have hx0 : 0 ≤ c * m := by positivity
  have h2 : Real.exp (c * m) ≤ 1 / (1 - c * m) := by
    have := Real.add_one_le_exp (-(c * m))
    rw [Real.exp_neg] at this
    have hpos : 0 < 1 - c * m := by linarith
    rw [le_div_iff₀ hpos]
    have he : 0 < Real.exp (c * m) := Real.exp_pos _
    have : (1 - c * m) ≤ (Real.exp (c * m))⁻¹ := by linarith
    calc Real.exp (c * m) * (1 - c * m) ≤ Real.exp (c * m) * (Real.exp (c * m))⁻¹ :=
          mul_le_mul_of_nonneg_left this he.le
      _ = 1 := mul_inv_cancel₀ he.ne'
  have h3 : 1 / (1 - c * m) ≤ 1 + 2 * (c * m) := by
    have hpos : 0 < 1 - c * m := by linarith
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

/-- The sum over proper subsets `D ⊊ P` of `c ^ |P \ D|`. -/
private lemma sum_powerset_erase_pow (P : Finset ℕ) (c : ℝ) :
    ∑ D ∈ P.powerset.erase P, c ^ (P \ D).card = (1 + c) ^ P.card - 1 := by
  have hall : ∑ D ∈ P.powerset, c ^ (P \ D).card = (1 + c) ^ P.card := by
    rw [← Finset.sum_pow_mul_eq_add_pow]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [one_pow, one_mul, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hD)]
  rw [← hall, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self P), Finset.sdiff_self,
    Finset.card_empty, pow_zero]
  ring

open Classical in
/-- The minor arc estimate. -/
private lemma minor_arcs (A : Finset ℕ) (M N k w W L' : ℕ) (η T₀ : ℝ)
    (hMpos : 0 < M) (hA : ∀ n ∈ A, M ≤ n ∧ n ≤ N) (hk : 1 ≤ k) (hN : 144 ≤ N)
    (hL' : A.lcm id = k * L') (hwN : w + 1 ≤ N)
    (hm1 : ((A.lcm id : ℕ) : ℝ) * Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) ≤ 1 / 8)
    (hW1 : 1 ≤ W) (hW : ∀ n ∈ A, n.primeFactors.card ≤ W)
    (hq : ∀ q ∈ ppA A, 4 * W * Real.log N * (N : ℝ) ^ 2 * q ≤ η * M * ((w : ℝ) + 1) ^ 2)
    (h4 : GoodIntervals A M w η T₀) :
    ∑ s ∈ (Finset.range L').filter (fun s => w / k < s ∧ s + w / k < L'),
      ∏ n ∈ A, |Real.cos (Real.pi * ((k : ℝ) * s / n))| ≤ 1 / 4 := by
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => lt_of_lt_of_le hMpos (hA n hn).1
  have h0 : ∀ n ∈ A, n ≠ 0 := fun n hn => (hpos n hn).ne'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set L := A.lcm id with hL
  set w' := w / k with hw'
  set minor := (Finset.range L').filter (fun s => w' < s ∧ s + w' < L')
  set C : ℕ → ℝ := fun s => ∏ n ∈ A, |Real.cos (Real.pi * ((k : ℝ) * s / n))| with hC
  have hC0 : ∀ s, 0 ≤ C s := fun s => Finset.prod_nonneg fun n _ => abs_nonneg _
  set a : ℝ := (((w : ℝ) + 1) / N) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  -- the factor bound for elements missing the interval
  have hfac : ∀ s : ℕ, ∀ n ∈ A, ¬ hits n ((k * s : ℕ) : ℤ) w →
      |Real.cos (Real.pi * ((k : ℝ) * s / n))| ≤ Real.exp (-a) := by
    intro s n hn hnh
    have := abs_cos_le_of_not_hits (hpos n hn) (hA n hn).2 hnh
    simpa [ha] using this
  -- split the minor arcs
  set m1 := minor.filter (fun s => T₀ ≤ ((A.filter fun n => ¬ hits n ((k * s : ℕ) : ℤ) w).card : ℝ))
  set m2 := minor.filter
    (fun s => ¬ T₀ ≤ ((A.filter fun n => ¬ hits n ((k * s : ℕ) : ℤ) w).card : ℝ))
  have hsplit : ∑ s ∈ minor, C s = ∑ s ∈ m1, C s + ∑ s ∈ m2, C s :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- m1
  have hm1bound : ∑ s ∈ m1, C s ≤ 1 / 8 := by
    have hpt : ∀ s ∈ m1, C s ≤ Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) := by
      intro s hs
      have hT := (Finset.mem_filter.mp hs).2
      refine (prod_le_exp_of_bad A _ (Finset.filter_subset _ _) _ a (fun n _ => abs_nonneg _)
        (fun n _ => Real.abs_cos_le_one _) (fun n hn => hfac s n (Finset.mem_filter.mp hn).1
          (Finset.mem_filter.mp hn).2)).trans (Real.exp_le_exp.mpr ?_)
      have : a * T₀ ≤ a * ((A.filter fun n => ¬ hits n ((k * s : ℕ) : ℤ) w).card : ℝ) :=
        mul_le_mul_of_nonneg_left hT ha0
      have heq : T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2 = a * T₀ := by rw [ha]; field_simp
      linarith
    have hcard : (m1.card : ℝ) ≤ L := by
      have h1 : m1.card ≤ L' := by
        calc m1.card ≤ minor.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ (Finset.range L').card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = L' := Finset.card_range L'
      have h2 : L' ≤ L := by rw [hL']; exact Nat.le_mul_of_pos_left L' hk
      exact_mod_cast h1.trans h2
    calc ∑ s ∈ m1, C s ≤ ∑ _s ∈ m1, Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = m1.card * Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ ≤ 1 / 8 := hm1
  -- m2
  have hppN : ∀ q ∈ ppA A, 1 ≤ q ∧ q ≤ N := by
    intro q hq
    obtain ⟨n, hn, hqn⟩ := Finset.mem_biUnion.mp hq
    have := Nat.le_of_dvd (hpos n hn) (dvd_of_mem_ppf hqn)
    exact ⟨(isPrimePow_of_mem_ppf hqn).one_lt.le, this.trans (hA n hn).2⟩
  have hcardP : ((ppA A).card : ℝ) ≤ N := by
    have hs : ppA A ⊆ Finset.Icc 1 N := fun q hq => Finset.mem_Icc.mpr (hppN q hq)
    have h := Finset.card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  set badq : ℕ → ℕ → Finset ℕ :=
    fun q s => (loc A q).filter fun n => ¬ hits n ((k * s : ℕ) : ℤ) w with hbadq
  set Dset : ℕ → Finset ℕ :=
    fun s => (ppA A).filter fun q => ((badq q s).card : ℝ) < η * M / q with hDset
  have hx : ∀ s ∈ m2, ∃ x : ℤ, ((k * s : ℕ) : ℤ) - w ≤ x ∧ x ≤ ((k * s : ℕ) : ℤ) + w ∧
      ∀ q ∈ Dset s, (q : ℤ) ∣ x := by
    intro s hs
    have hT := (Finset.mem_filter.mp hs).2
    rcases h4 ((k * s : ℕ) : ℤ) with h | ⟨x, hx1, hx2, hx3⟩
    · exact absurd h hT
    · exact ⟨x, hx1, hx2, fun q hq =>
        hx3 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2⟩
  have hpt : ∀ s ∈ m2, C s ≤ ((N : ℝ)⁻¹) ^ (4 * ((ppA A) \ Dset s).card) := by
    intro s hs
    set f : ℕ → ℝ := fun n => |Real.cos (Real.pi * ((k : ℝ) * s / n))| with hf
    have hf0 : ∀ n, 0 ≤ f n := fun n => abs_nonneg _
    have hf1 : ∀ n, f n ≤ 1 := fun n => Real.abs_cos_le_one _
    have hW' : C s ^ W ≤ ∏ q ∈ ppA A, ∏ n ∈ loc A q, f n := by
      rw [prod_ppA_loc h0 f]
      change (∏ n ∈ A, f n) ^ W ≤ _
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod₀ (fun n _ => pow_nonneg (hf0 n) _)
        (fun n hn => pow_le_pow_of_le_one (hf0 n) (hf1 n) (hW n hn))
    have hqb : ∀ q ∈ ppA A, ∏ n ∈ loc A q, f n ≤
        if q ∈ Dset s then 1 else ((N : ℝ)⁻¹) ^ (4 * W) := by
      intro q hqP
      split_ifs with hqD
      · exact Finset.prod_le_one₀ (fun n _ => hf0 n) (fun n _ => hf1 n)
      · have hcardq : η * M / q ≤ ((badq q s).card : ℝ) := by
          by_contra hlt; exact hqD (Finset.mem_filter.mpr ⟨hqP, not_le.mp hlt⟩)
        refine (prod_le_exp_of_bad (loc A q) (badq q s) (Finset.filter_subset _ _) f a
          (fun n _ => hf0 n) (fun n _ => hf1 n) (fun n hn => ?_)).trans ?_
        · have hn' := Finset.mem_filter.mp hn
          have hnA : n ∈ A := (Finset.mem_filter.mp hn'.1).1
          exact hfac s n hnA hn'.2
        · have hqpos : (0 : ℝ) < q := by exact_mod_cast (hppN q hqP).1
          have hkey : 4 * W * Real.log N ≤ a * ((badq q s).card : ℝ) := by
            have h1 := hq q hqP
            have h2 : 4 * W * Real.log N ≤ a * (η * M / q) := by
              have heq : a * (η * M / q) = (η * M * ((w : ℝ) + 1) ^ 2) / ((N : ℝ) ^ 2 * q) := by
                rw [ha]; field_simp
              rw [heq, le_div_iff₀ (by positivity)]
              linarith
            exact h2.trans (mul_le_mul_of_nonneg_left hcardq ha0)
          calc Real.exp (-(a * ((badq q s).card : ℝ))) ≤ Real.exp (-(4 * W * Real.log N)) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = ((N : ℝ)⁻¹) ^ (4 * W) := by
                rw [show -(4 * (W : ℝ) * Real.log N) = ((4 * W : ℕ) : ℝ) * (-Real.log N) by
                  push_cast; ring, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hNpos]
    have hprodb : ∏ q ∈ ppA A, ∏ n ∈ loc A q, f n ≤
        (((N : ℝ)⁻¹) ^ (4 * ((ppA A) \ Dset s).card)) ^ W := by
      calc ∏ q ∈ ppA A, ∏ n ∈ loc A q, f n ≤
            ∏ q ∈ ppA A, (if q ∈ Dset s then 1 else ((N : ℝ)⁻¹) ^ (4 * W)) :=
            Finset.prod_le_prod₀ (fun q _ => Finset.prod_nonneg fun n _ => hf0 n) hqb
        _ = ∏ q ∈ (ppA A) \ Dset s, ((N : ℝ)⁻¹) ^ (4 * W) := by
            rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
            congr 1
            ext q
            simp only [Finset.mem_filter, Finset.mem_sdiff]
        _ = (((N : ℝ)⁻¹) ^ (4 * ((ppA A) \ Dset s).card)) ^ W := by
            rw [Finset.prod_const, ← pow_mul, ← pow_mul]; ring_nf
    have hboth := hW'.trans hprodb
    exact (pow_le_pow_iff_left₀ (hC0 s) (by positivity) (by omega : W ≠ 0)).mp hboth
  have hLpos : 0 < L := by
    rw [hL]; apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨n, hn, hn0⟩; exact h0 n hn hn0
  have hL'pos : 0 < L' := by
    rcases Nat.eq_zero_or_pos L' with h | h
    · rw [hL', h, mul_zero] at hLpos; omega
    · exact h
  -- an integer divisible by every element of `A` is divisible by `L`
  have hLdvd : ∀ x : ℤ, (∀ n ∈ A, (n : ℤ) ∣ x) → (L : ℤ) ∣ x := by
    intro x hx
    rw [Int.natCast_dvd]
    rw [hL]
    exact Finset.lcm_dvd fun n hn => Int.natCast_dvd.mp (hx n hn)
  have hDne : ∀ s ∈ m2, Dset s ≠ ppA A := by
    intro s hs hD
    obtain ⟨x, hx1, hx2, hx3⟩ := hx s hs
    have hsmin := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1)
    have hall : ∀ n ∈ A, (n : ℤ) ∣ x :=
      dvd_of_forall_ppA h0 (fun q hq' => hx3 q (hD ▸ hq'))
    obtain ⟨j, hj⟩ := hLdvd x hall
    rw [hL'] at hj
    push_cast at hj hx1 hx2
    -- `x - k s = k (L' j - s)` is within `w` of `0`
    have ht1 : (k : ℤ) * (L' * j - s) ≤ w := by nlinarith
    have ht2 : -(w : ℤ) ≤ (k : ℤ) * (L' * j - s) := by nlinarith
    have hw'k : ((w / k : ℕ) : ℤ) = (w : ℤ) / k := by push_cast; rfl
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    have hu1 : (L' : ℤ) * j - s ≤ (w / k : ℕ) := by
      rw [hw'k, Int.le_ediv_iff_mul_le hk']; linarith
    have hu2 : -((w / k : ℕ) : ℤ) ≤ (L' : ℤ) * j - s := by
      have : -((L' : ℤ) * j - s) ≤ (w / k : ℕ) := by
        rw [hw'k, Int.le_ediv_iff_mul_le hk']; linarith
      linarith
    have hs1 : ((w / k : ℕ) : ℤ) < s := by exact_mod_cast hsmin.2.1
    have hs2 : (s : ℤ) + ((w / k : ℕ) : ℤ) < L' := by exact_mod_cast hsmin.2.2
    have hpos1 : (0 : ℤ) < L' * j := by linarith
    have hpos2 : (L' : ℤ) * j < L' := by linarith
    have hL'z : (0 : ℤ) < L' := by exact_mod_cast hL'pos
    rcases le_or_gt j 0 with hj0 | hj0
    · nlinarith
    · nlinarith
  have hcountD : ∀ D ∈ (ppA A).powerset.erase (ppA A),
      ((m2.filter fun s => Dset s = D).card : ℝ) ≤
        (2 * w + 1) * ((N : ℝ) ^ ((ppA A) \ D).card + 2) := by
    intro D hD
    have hDsub : D ⊆ ppA A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD)
    set m := D.lcm id with hm
    have hmpos : 0 < m := by
      rw [hm]; apply Nat.pos_of_ne_zero
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨q, hq', hq0⟩
      have := (hppN q (hDsub hq')).1
      simp at hq0; omega
    have hsub : m2.filter (fun s => Dset s = D) ⊆ (Finset.range L').filter (fun s : ℕ =>
        ∃ x : ℤ, (k * s : ℕ) - (w : ℤ) ≤ x ∧ x ≤ (k * s : ℕ) + (w : ℤ) ∧ (m : ℤ) ∣ x) := by
      intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨x, hx1, hx2, hx3⟩ := hx s hs.1
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hs.1).1).1,
        x, hx1, hx2, ?_⟩
      rw [Int.natCast_dvd, hm]
      exact Finset.lcm_dvd fun q hq' => Int.natCast_dvd.mp (hx3 q (hs.2 ▸ hq'))
    have hc := card_near_multiples k L' w m hk hmpos
    have hLm : ((k * L' : ℕ) : ℝ) / m ≤ (N : ℝ) ^ ((ppA A) \ D).card := by
      have hdvd : L ∣ m * ∏ q ∈ (ppA A) \ D, q := by
        have := hLdvd ((m * ∏ q ∈ (ppA A) \ D, q : ℕ) : ℤ) (dvd_of_forall_ppA h0 (by
          intro q hq'
          by_cases hqD : q ∈ D
          · exact Int.natCast_dvd_natCast.mpr
              (dvd_mul_of_dvd_left (Finset.dvd_lcm (f := id) hqD) _)
          · exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right
              (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hq', hqD⟩)) _)))
        exact Int.natCast_dvd_natCast.mp this
      have hprodpos : 0 < ∏ q ∈ (ppA A) \ D, q :=
        Finset.prod_pos fun q hq' => (hppN q (Finset.mem_sdiff.mp hq').1).1
      have hle : L ≤ m * ∏ q ∈ (ppA A) \ D, q := Nat.le_of_dvd (by positivity) hdvd
      have hprodle : ∏ q ∈ (ppA A) \ D, q ≤ N ^ ((ppA A) \ D).card :=
        Finset.prod_le_pow_card _ _ _ fun q hq' => (hppN q (Finset.mem_sdiff.mp hq').1).2
      have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
      rw [div_le_iff₀ hmR, ← hL']
      calc (L : ℝ) ≤ (m * ∏ q ∈ (ppA A) \ D, q : ℕ) := by exact_mod_cast hle
        _ ≤ ((N ^ ((ppA A) \ D).card * m : ℕ) : ℝ) := by
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_right m hprodle)
        _ = (N : ℝ) ^ ((ppA A) \ D).card * m := by push_cast; ring
    calc ((m2.filter fun s => Dset s = D).card : ℝ) ≤ (((Finset.range L').filter (fun s : ℕ =>
          ∃ x : ℤ, (k * s : ℕ) - (w : ℤ) ≤ x ∧ x ≤ (k * s : ℕ) + (w : ℤ) ∧
            (m : ℤ) ∣ x)).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (2 * w + 1) * ((k * L' : ℕ) / (m : ℝ) + 2) := hc
      _ ≤ (2 * w + 1) * ((N : ℝ) ^ ((ppA A) \ D).card + 2) := by gcongr
  have hN3 : ((N : ℝ)⁻¹) ^ 3 * N = ((N : ℝ)⁻¹) ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one]
  -- assemble the `m2` estimate
  have hm2bound : ∑ s ∈ m2, C s ≤ 1 / 8 := by
    have hmaps : ∀ s ∈ m2, Dset s ∈ (ppA A).powerset.erase (ppA A) :=
      fun s hs => Finset.mem_erase.mpr ⟨hDne s hs,
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hNinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    have hNinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N by omega))
    have hterm : ∀ D ∈ (ppA A).powerset.erase (ppA A),
        ∑ s ∈ m2.filter (fun s => Dset s = D), C s ≤
          6 * N * (((N : ℝ)⁻¹) ^ 3) ^ ((ppA A) \ D).card := by
      intro D hD
      set j := ((ppA A) \ D).card
      have hj : 1 ≤ j := by
        have hDsub : D ⊆ ppA A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD)
        have hne : D ≠ ppA A := Finset.ne_of_mem_erase hD
        rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        intro h; exact hne (Finset.Subset.antisymm hDsub h)
      calc ∑ s ∈ m2.filter (fun s => Dset s = D), C s
          ≤ ∑ _s ∈ m2.filter (fun s => Dset s = D), ((N : ℝ)⁻¹) ^ (4 * j) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hs' := Finset.mem_filter.mp hs
            have := hpt s hs'.1
            rw [hs'.2] at this; exact this
        _ = ((m2.filter fun s => Dset s = D).card : ℝ) * ((N : ℝ)⁻¹) ^ (4 * j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * w + 1) * ((N : ℝ) ^ j + 2) * ((N : ℝ)⁻¹) ^ (4 * j) :=
            mul_le_mul_of_nonneg_right (hcountD D hD) (by positivity)
        _ ≤ 6 * N * (((N : ℝ)⁻¹) ^ 3) ^ j := by
            have hw2 : (2 * (w : ℝ) + 1) ≤ 2 * N := by
              have : ((w : ℝ) + 1) ≤ N := by exact_mod_cast hwN
              linarith
            have hNj : (N : ℝ) ^ j * ((N : ℝ)⁻¹) ^ (4 * j) = (((N : ℝ)⁻¹) ^ 3) ^ j := by
              rw [← pow_mul, show 4 * j = j + 3 * j by ring, pow_add, ← mul_assoc, ← mul_pow,
                mul_inv_cancel₀ hNpos.ne', one_pow, one_mul, mul_comm 3 j]
            have h2 : 2 * ((N : ℝ)⁻¹) ^ (4 * j) ≤ 2 * (((N : ℝ)⁻¹) ^ 3) ^ j := by
              rw [← pow_mul]
              have := pow_le_pow_of_le_one hNinv hNinv1 (show 3 * j ≤ 4 * j by omega)
              linarith
            calc (2 * w + 1) * ((N : ℝ) ^ j + 2) * ((N : ℝ)⁻¹) ^ (4 * j)
                = (2 * w + 1) * (((N : ℝ) ^ j + 2) * ((N : ℝ)⁻¹) ^ (4 * j)) := by ring
              _ ≤ 2 * N * (((N : ℝ) ^ j + 2) * ((N : ℝ)⁻¹) ^ (4 * j)) :=
                  mul_le_mul_of_nonneg_right hw2 (by positivity)
              _ = 2 * N * ((N : ℝ) ^ j * ((N : ℝ)⁻¹) ^ (4 * j) + 2 * ((N : ℝ)⁻¹) ^ (4 * j)) := by
                  ring
              _ ≤ 2 * N * ((((N : ℝ)⁻¹) ^ 3) ^ j + 2 * (((N : ℝ)⁻¹) ^ 3) ^ j) := by
                  rw [hNj]; gcongr
              _ = 6 * N * (((N : ℝ)⁻¹) ^ 3) ^ j := by ring
    calc ∑ D ∈ (ppA A).powerset.erase (ppA A), ∑ s ∈ m2.filter (fun s => Dset s = D), C s
        ≤ ∑ D ∈ (ppA A).powerset.erase (ppA A), 6 * N * (((N : ℝ)⁻¹) ^ 3) ^ ((ppA A) \ D).card :=
          Finset.sum_le_sum hterm
      _ = 6 * N * ((1 + ((N : ℝ)⁻¹) ^ 3) ^ (ppA A).card - 1) := by
          rw [← Finset.mul_sum, sum_powerset_erase_pow]
      _ ≤ 6 * N * (2 * (((N : ℝ)⁻¹) ^ 3 * (ppA A).card)) := by
          gcongr
          apply one_add_pow_sub_one_le _ _ (by positivity)
          calc ((N : ℝ)⁻¹) ^ 3 * (ppA A).card ≤ ((N : ℝ)⁻¹) ^ 3 * N :=
                mul_le_mul_of_nonneg_left hcardP (by positivity)
            _ = ((N : ℝ)⁻¹) ^ 2 := hN3
            _ ≤ 1 / 2 := by
                rw [inv_pow, ← one_div]
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                have : (144 : ℝ) ≤ N := by exact_mod_cast hN
                nlinarith
      _ ≤ 1 / 8 := by
          have h1 : ((N : ℝ)⁻¹) ^ 3 * (ppA A).card ≤ ((N : ℝ)⁻¹) ^ 3 * N :=
            mul_le_mul_of_nonneg_left hcardP (by positivity)
          have h2 : 6 * N * (2 * (((N : ℝ)⁻¹) ^ 3 * N)) = 12 * ((N : ℝ)⁻¹) := by
            rw [hN3, pow_two]; field_simp; ring
          have h3 : 12 * ((N : ℝ)⁻¹) ≤ 1 / 8 := by
            have : (144 : ℝ) ≤ N := by exact_mod_cast hN
            rw [← div_eq_mul_inv, div_le_div_iff₀ hNpos (by norm_num)]; linarith
          calc 6 * N * (2 * (((N : ℝ)⁻¹) ^ 3 * (ppA A).card))
              ≤ 6 * N * (2 * (((N : ℝ)⁻¹) ^ 3 * N)) := by gcongr
            _ ≤ 1 / 8 := h2 ▸ h3
  calc ∑ s ∈ minor, C s = ∑ s ∈ m1, C s + ∑ s ∈ m2, C s := hsplit
    _ ≤ 1 / 8 + 1 / 8 := add_le_add hm1bound hm2bound
    _ = 1 / 4 := by norm_num


/-- The circle method: under the stated size and interval conditions, `A` has a subset with
reciprocal sum `1/k`. -/
private lemma circle_method (A : Finset ℕ) (M N k w W : ℕ) (η T₀ : ℝ)
    (hMpos : 0 < M) (hA : ∀ n ∈ A, M ≤ n ∧ n ≤ N) (hk : 1 ≤ k) (hN : 144 ≤ N)
    (hR1 : 2 / (k : ℝ) - 1 / M ≤ rs A) (hR2 : rs A < 2 / k)
    (hdiv : k ∣ A.lcm id) (hw : 2 * w ≤ M) (hwN : w + 1 ≤ N)
    (hcard : 4 ≤ A.card) (hL : ((A.lcm id : ℕ) : ℝ) ≤ 2 ^ ((A.card : ℝ) / 2))
    (hm1 : ((A.lcm id : ℕ) : ℝ) * Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) ≤ 1 / 8)
    (hW1 : 1 ≤ W) (hW : ∀ n ∈ A, n.primeFactors.card ≤ W)
    (hq : ∀ q ∈ ppA A, 4 * W * Real.log N * (N : ℝ) ^ 2 * q ≤ η * M * ((w : ℝ) + 1) ^ 2)
    (h4 : GoodIntervals A M w η T₀) :
    ∃ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n = 1 / k := by
  classical
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => lt_of_lt_of_le hMpos (hA n hn).1
  have h0 : ∀ n ∈ A, n ≠ 0 := fun n hn => (hpos n hn).ne'
  obtain ⟨L', hL'⟩ := hdiv
  have hLpos : 0 < A.lcm id := by
    apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨n, hn, hn0⟩; exact h0 n hn hn0
  have hL'pos : 0 < L' := by
    rcases Nat.eq_zero_or_pos L' with h | h
    · rw [hL', h, mul_zero] at hLpos; omega
    · exact h
  have hndvd : ∀ n ∈ A, n ∣ k * L' := fun n hn => hL' ▸ Finset.dvd_lcm (f := id) hn
  -- `L > M`
  have hML : M < k * L' := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have : ∃ n ∈ A, M < n := by
      by_cases haM : a = M
      · exact ⟨b, hb, lt_of_le_of_ne (hA b hb).1 (fun h => hab (haM.trans h))⟩
      · exact ⟨a, ha, lt_of_le_of_ne (hA a ha).1 (Ne.symm haM)⟩
    obtain ⟨n, hn, hMn⟩ := this
    exact lt_of_lt_of_le hMn (Nat.le_of_dvd (by positivity) (hndvd n hn))
  have hkw : k * (w / k) ≤ w := Nat.mul_div_le w k
  have hw2 : 2 * (w / k) < L' := by
    have : k * (2 * (w / k)) < k * L' := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  -- the count
  set F := (A.powerset.filter (fun S => (L' : ℤ) ∣ ∑ n ∈ S, ((k * L' / n : ℕ) : ℤ))).card
    with hF
  have hcount := count_formula A L' hL'pos (fun n => ((k * L' / n : ℕ) : ℤ))
  have hterm : ∀ s : ℕ, ∏ n ∈ A, (1 + ee ((s : ℝ) * (((k * L' / n : ℕ) : ℤ) : ℝ) / L')) =
      Pk A k s := by
    intro s
    unfold Pk
    refine Finset.prod_congr rfl fun n hn => ?_
    congr 2
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast h0 n hn
    have hL'R : (L' : ℝ) ≠ 0 := by exact_mod_cast hL'pos.ne'
    have : (((k * L' / n : ℕ) : ℤ) : ℝ) = (k : ℝ) * L' / n := by
      rw [Int.cast_natCast, Nat.cast_div (hndvd n hn) hn', Nat.cast_mul]
    rw [this]
    field_simp
  simp_rw [hterm] at hcount
  -- major arcs
  have hconj : ∀ t ∈ Finset.Icc 1 (w / k), (fun s : ℕ => Pk A k s) (L' - t) =
      starRingEnd ℂ ((fun s : ℕ => Pk A k s) t) := by
    intro t ht
    have := (Finset.mem_Icc.mp ht).2
    exact Pk_reflect A k L' hndvd t (by omega)
  have hRpos : 0 ≤ rs A := Finset.sum_nonneg fun n _ => by positivity
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hre : ∀ t ∈ Finset.Icc 1 (w / k), 0 ≤ ((fun s : ℕ => Pk A k s) t).re := by
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    simp only
    rw [re_Pk]
    have hkt : ((k : ℝ) * t) ≤ w := by
      have : k * t ≤ k * (w / k) := Nat.mul_le_mul_left k ht'.2
      exact_mod_cast this.trans hkw
    have hwM : (2 * (w : ℝ)) ≤ M := by exact_mod_cast hw
    refine mul_nonneg (mul_nonneg (by positivity) ?_) (Finset.prod_nonneg fun n hn => ?_)
    · -- `k R(A) = 2 - ε`
      set ε := 2 - k * rs A with hε
      have hε0 : 0 < ε := by
        have := hR2; rw [lt_div_iff₀ hkR] at this; linarith [mul_comm (rs A) k]
      have hε1 : ε ≤ k / M := by
        have h1 : 2 / (k : ℝ) - 1 / M ≤ rs A := hR1
        have : k * (2 / (k : ℝ) - 1 / M) ≤ k * rs A := mul_le_mul_of_nonneg_left h1 hkR.le
        rw [mul_sub, mul_div_cancel₀ _ hkR.ne'] at this
        rw [hε]; field_simp at this ⊢; linarith
      have harg : Real.pi * ((k : ℝ) * t * rs A) = (t : ℕ) * (2 * Real.pi) - Real.pi * (t * ε) := by
        rw [hε]; ring
      rw [harg, Real.cos_nat_mul_two_pi_sub]
      apply Real.cos_nonneg_of_mem_Icc
      have htε : (t : ℝ) * ε ≤ 1 / 2 := by
        calc (t : ℝ) * ε ≤ t * (k / M) := mul_le_mul_of_nonneg_left hε1 (by positivity)
          _ = (k * t) / M := by ring
          _ ≤ w / M := div_le_div_of_nonneg_right hkt hMR.le
          _ ≤ 1 / 2 := by rw [div_le_iff₀ hMR]; linarith
      constructor <;> nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) hε0.le]
    · apply Real.cos_nonneg_of_mem_Icc
      have hn' : (M : ℝ) ≤ n := by exact_mod_cast (hA n hn).1
      have hnpos : (0 : ℝ) < n := by linarith
      have h1 : (k : ℝ) * t / n ≤ 1 / 2 := by
        rw [div_le_iff₀ hnpos]; linarith
      have h2 : 0 ≤ (k : ℝ) * t / n := by positivity
      constructor <;> nlinarith [Real.pi_pos]
  have hmajor := re_sum_ge (fun s : ℕ => Pk A k s) L' (w / k) hw2 hconj hre
  have hminor := minor_arcs A M N k w W L' η T₀ hMpos hA hk hN hL' hwN hm1 hW1 hW hq h4
  have hnorm : ∑ s ∈ (Finset.range L').filter (fun s => w / k < s ∧ s + w / k < L'),
      ‖(fun s : ℕ => Pk A k s) s‖ ≤ 2 ^ A.card / 4 := by
    simp only [norm_Pk]
    rw [← Finset.mul_sum]
    calc (2 : ℝ) ^ A.card * _ ≤ 2 ^ A.card * (1 / 4) :=
          mul_le_mul_of_nonneg_left hminor (by positivity)
      _ = 2 ^ A.card / 4 := by ring
  have hP0 : ((fun s : ℕ => Pk A k s) 0).re = 2 ^ A.card := by
    change (Pk A k ((0 : ℕ) : ℝ)).re = _
    rw [Nat.cast_zero, Pk_zero, show ((2 : ℂ)) ^ A.card = (((2 : ℝ) ^ A.card : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]
  have hLF : (3 / 4 : ℝ) * 2 ^ A.card ≤ L' * F := by
    have hre_eq : (∑ s ∈ Finset.range L', Pk A k s).re = L' * F := by
      rw [← hcount, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.natCast_re,
        Complex.natCast_im, mul_zero, sub_zero]
    have := hmajor
    rw [hP0] at this
    rw [hre_eq] at this
    linarith
  -- `F ≥ 2`
  set X : ℝ := (2 : ℝ) ^ ((A.card : ℝ) / 2) with hX
  have hX2 : X ^ 2 = 2 ^ A.card := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hX4 : 4 ≤ X := by
    rw [hX, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (4 : ℝ) ≤ A.card := by exact_mod_cast hcard
    linarith
  have hL'X : (L' : ℝ) ≤ X := by
    have : (L' : ℝ) ≤ (k * L' : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left L' hk
    exact this.trans (hL' ▸ hL)
  have hF2 : 2 ≤ F := by
    have hXpos : 0 < X := by linarith
    have h1 : (3 / 4 : ℝ) * X ^ 2 ≤ X * F := by
      rw [hX2]
      exact hLF.trans (mul_le_mul_of_nonneg_right hL'X (Nat.cast_nonneg F))
    have h2 : (3 / 4 : ℝ) * X ≤ F := by
      have : X * ((3 / 4 : ℝ) * X) ≤ X * F := by nlinarith
      exact le_of_mul_le_mul_left this hXpos
    have : (2 : ℝ) ≤ F := by linarith
    exact_mod_cast this
  -- extract a nonempty `S`
  obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < F)
  have hex : ∃ S ∈ A.powerset.filter (fun S => (L' : ℤ) ∣ ∑ n ∈ S, ((k * L' / n : ℕ) : ℤ)),
      S.Nonempty := by
    by_cases h1 : S₁.Nonempty
    · exact ⟨S₁, hS₁, h1⟩
    · refine ⟨S₂, hS₂, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      rw [Finset.nonempty_iff_ne_empty]
      intro h2; exact hne (h1.trans h2.symm)
  obtain ⟨S, hS, hSne⟩ := hex
  have hS' := Finset.mem_filter.mp hS
  have hSA : S ⊆ A := Finset.mem_powerset.mp hS'.1
  obtain ⟨j, hj⟩ := hS'.2
  refine ⟨S, hSA, ?_⟩
  have hkS : (k : ℚ) * ∑ n ∈ S, (1 : ℚ) / n = j := by
    have hcast : ((∑ n ∈ S, ((k * L' / n : ℕ) : ℤ) : ℤ) : ℚ) = (L' : ℚ) * j := by
      rw [hj]; push_cast; ring
    have hsum : ((∑ n ∈ S, ((k * L' / n : ℕ) : ℤ) : ℤ) : ℚ) =
        (L' : ℚ) * ((k : ℚ) * ∑ n ∈ S, (1 : ℚ) / n) := by
      rw [Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast h0 n (hSA hn)
      rw [Int.cast_natCast, Nat.cast_div (hndvd n (hSA hn)) hn0, Nat.cast_mul]
      field_simp
    have hL'Q : (L' : ℚ) ≠ 0 := by exact_mod_cast hL'pos.ne'
    have := hsum.symm.trans hcast
    exact mul_left_cancel₀ hL'Q this
  have hposS : (0 : ℚ) < ∑ n ∈ S, (1 : ℚ) / n := by
    apply Finset.sum_pos (fun n hn => by have := hpos n (hSA hn); positivity) hSne
  have hj1 : (0 : ℤ) < j := by
    have : (0 : ℚ) < j := by rw [← hkS]; positivity
    exact_mod_cast this
  have hj2 : j < 2 := by
    have hle : ((∑ n ∈ S, (1 : ℚ) / n : ℚ) : ℝ) ≤ rs A := by
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg hSA (fun n _ _ => by positivity)
    have hlt : (k : ℝ) * rs A < 2 := by rw [lt_div_iff₀ hkR] at hR2; linarith
    have : ((j : ℚ) : ℝ) < 2 := by
      rw [← hkS]; push_cast
      calc (k : ℝ) * ∑ n ∈ S, (1 : ℝ) / n ≤ k * rs A := by
            apply mul_le_mul_of_nonneg_left _ hkR.le
            have := hle; push_cast at this; exact this
        _ < 2 := hlt
    exact_mod_cast this
  have hj : j = 1 := by omega
  rw [hj] at hkS
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp
  push_cast at hkS
  linarith [hkS]

/-! ### Sums of prime reciprocals -/

/-- `∑_{p ≤ x} 1/p` over primes. -/
private noncomputable def primeRecip (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p

private lemma primeRecip_mono : Monotone primeRecip := by
  intro x y hxy
  unfold primeRecip
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p; simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2.trans (Nat.floor_mono hxy)⟩, h3⟩
  · intro p _ _; positivity

/-- The increments of `primeRecip` and `θ` over `(a, b]` are sums over the same primes. -/
private lemma primeRecip_sub_eq {a b : ℝ} (hab : a ≤ b) :
    primeRecip b - primeRecip a = ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, (1 : ℝ) / p ∧
    Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, Real.log p := by
  have hU : Finset.Ioc 0 ⌊b⌋₊ = Finset.Ioc 0 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)).symm
  have hD : Disjoint (Finset.Ioc 0 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) :=
    Finset.Ioc_disjoint_Ioc_of_le le_rfl
  constructor
  · unfold primeRecip
    rw [hU, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hD)]
    ring
  · unfold Chebyshev.theta
    rw [hU, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hD)]
    ring

/-- One block: `primeRecip b - primeRecip a ≤ (θ b - θ a) / (a log a)`. -/
private lemma block_upper {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    primeRecip b - primeRecip a ≤
      (Chebyshev.theta b - Chebyshev.theta a) / (a * Real.log a) := by
  obtain ⟨h1, h2⟩ := primeRecip_sub_eq hab
  rw [h1, h2, Finset.sum_div]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hpa : a < p := by
    have := Nat.lt_floor_add_one a
    have : (⌊a⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1.1
    linarith
  have hla : 0 < Real.log a := Real.log_pos ha
  have hp0 : (0 : ℝ) < p := by linarith
  rw [div_le_div_iff₀ hp0 (mul_pos (by linarith) hla), one_mul]
  have hlp : Real.log a ≤ Real.log p := Real.log_le_log (by linarith) hpa.le
  nlinarith

/-- One block: `primeRecip b - primeRecip a ≥ (θ b - θ a) / (b log b)`. -/
private lemma block_lower {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (Chebyshev.theta b - Chebyshev.theta a) / (b * Real.log b) ≤
      primeRecip b - primeRecip a := by
  obtain ⟨h1, h2⟩ := primeRecip_sub_eq hab
  rw [h1, h2, Finset.sum_div]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hpb : (p : ℝ) ≤ b := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (by linarith))
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hp0 : (0 : ℝ) < p := by linarith
  rw [div_le_div_iff₀ (mul_pos (by linarith) hlb) hp0, one_mul]
  have hlp : Real.log p ≤ Real.log b := Real.log_le_log hp0 hpb
  have hlp0 : 0 ≤ Real.log p := (Real.log_pos hp1).le
  nlinarith

/-- `log (log x)` -/
private noncomputable def lln (x : ℝ) : ℝ := Real.log (Real.log x)

private lemma lln_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : lln x ≤ lln y :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hxy)

/-- Mertens-type upper bound for one block of ratio `1 + γ`. -/
private lemma block_upper_lln (γ ε : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε)
    {a : ℝ} (ha : Real.exp 2 ≤ a)
    (hθa : (1 - ε) * a ≤ Chebyshev.theta a)
    (hθb : Chebyshev.theta ((1 + γ) * a) ≤ (1 + ε) * ((1 + γ) * a)) :
    primeRecip ((1 + γ) * a) - primeRecip a ≤
      (1 + 3 * ε / γ) * (1 + γ) ^ 2 * (lln ((1 + γ) * a) - lln a) := by
  have ha1 : 1 < a := lt_of_lt_of_le (by
    have := Real.add_one_le_exp 2; linarith) ha
  have ha0 : 0 < a := by linarith
  have hla : 2 ≤ Real.log a := by rw [Real.le_log_iff_exp_le ha0]; exact ha
  have hlg : 0 < Real.log (1 + γ) := Real.log_pos (by linarith)
  have hlg_le : Real.log (1 + γ) ≤ γ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + γ)
    linarith
  have hlg_ge : γ / (1 + γ) ≤ Real.log (1 + γ) := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + γ)
    have h2 : 1 - (1 + γ)⁻¹ = γ / (1 + γ) := by field_simp; ring
    linarith
  have hb := block_upper ha1 (by nlinarith : a ≤ (1 + γ) * a)
  -- numerator bound
  have hnum : Chebyshev.theta ((1 + γ) * a) - Chebyshev.theta a ≤ (γ + 3 * ε) * a := by
    have h1 : (1 + ε) * ((1 + γ) * a) - (1 - ε) * a ≤ (γ + 3 * ε) * a := by
      nlinarith [mul_nonneg (mul_nonneg hε ha0.le) (by linarith : (0 : ℝ) ≤ 1 - γ)]
    linarith
  -- `lln b - lln a = log (1 + x)` with `x = log(1+γ)/log a`
  set x := Real.log (1 + γ) / Real.log a with hx
  have hx0 : 0 < x := by positivity
  have hxγ : x ≤ γ := by
    rw [hx, div_le_iff₀ (by linarith)]; nlinarith
  have hdiff : lln ((1 + γ) * a) - lln a = Real.log (1 + x) := by
    unfold lln
    rw [Real.log_mul (by linarith) (by linarith), ← Real.log_div (by positivity) (by linarith)]
    congr 1; rw [hx]; field_simp; ring
  have hlog1x : x / (1 + x) ≤ Real.log (1 + x) := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + x)
    have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    linarith
  have hinvla : 1 / Real.log a ≤ (1 + γ) * Real.log (1 + x) / Real.log (1 + γ) := by
    rw [le_div_iff₀ hlg]
    have : 1 / Real.log a * Real.log (1 + γ) = x := by rw [hx]; ring
    rw [this]
    have h3 : x ≤ (1 + x) * Real.log (1 + x) := by
      have := hlog1x; rw [div_le_iff₀ (by linarith)] at this; linarith
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + x)]
  calc primeRecip ((1 + γ) * a) - primeRecip a
      ≤ (Chebyshev.theta ((1 + γ) * a) - Chebyshev.theta a) / (a * Real.log a) := hb
    _ ≤ (γ + 3 * ε) * a / (a * Real.log a) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (γ + 3 * ε) * (1 / Real.log a) := by field_simp
    _ ≤ (γ + 3 * ε) * ((1 + γ) * Real.log (1 + x) / Real.log (1 + γ)) :=
        mul_le_mul_of_nonneg_left hinvla (by positivity)
    _ ≤ (1 + 3 * ε / γ) * (1 + γ) ^ 2 * (lln ((1 + γ) * a) - lln a) := by
        rw [hdiff]
        have hL : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
        have key : (γ + 3 * ε) / Real.log (1 + γ) ≤ (1 + 3 * ε / γ) * (1 + γ) := by
          rw [div_le_iff₀ hlg]
          calc γ + 3 * ε = (1 + 3 * ε / γ) * (1 + γ) * (γ / (1 + γ)) := by field_simp
            _ ≤ (1 + 3 * ε / γ) * (1 + γ) * Real.log (1 + γ) :=
                mul_le_mul_of_nonneg_left hlg_ge (by positivity)
        calc (γ + 3 * ε) * ((1 + γ) * Real.log (1 + x) / Real.log (1 + γ))
            = (γ + 3 * ε) / Real.log (1 + γ) * ((1 + γ) * Real.log (1 + x)) := by ring
          _ ≤ (1 + 3 * ε / γ) * (1 + γ) * ((1 + γ) * Real.log (1 + x)) :=
              mul_le_mul_of_nonneg_right key (by positivity)
          _ = (1 + 3 * ε / γ) * (1 + γ) ^ 2 * Real.log (1 + x) := by ring

/-- Mertens-type lower bound for one block of ratio `1 + γ`. -/
private lemma block_lower_lln (γ ε : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε)
    (hεγ : 3 * ε ≤ γ) {a : ℝ} (ha : Real.exp 2 ≤ a)
    (hθa : Chebyshev.theta a ≤ (1 + ε) * a)
    (hθb : (1 - ε) * ((1 + γ) * a) ≤ Chebyshev.theta ((1 + γ) * a)) :
    (1 - 3 * ε / γ) / (1 + γ) ^ 2 * (lln ((1 + γ) * a) - lln a) ≤
      primeRecip ((1 + γ) * a) - primeRecip a := by
  have ha1 : 1 < a := lt_of_lt_of_le (by
    have := Real.add_one_le_exp 2; linarith) ha
  have ha0 : 0 < a := by linarith
  have hla : 2 ≤ Real.log a := by rw [Real.le_log_iff_exp_le ha0]; exact ha
  have hlg : 0 < Real.log (1 + γ) := Real.log_pos (by linarith)
  have hlg_le : Real.log (1 + γ) ≤ γ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + γ)
    linarith
  have hb := block_lower ha1 (by nlinarith : a ≤ (1 + γ) * a)
  have hnum : (γ - 3 * ε) * a ≤ Chebyshev.theta ((1 + γ) * a) - Chebyshev.theta a := by
    have h1 : (γ - 3 * ε) * a ≤ (1 - ε) * ((1 + γ) * a) - (1 + ε) * a := by
      nlinarith [mul_nonneg (mul_nonneg hε ha0.le) (by linarith : (0 : ℝ) ≤ 1 - γ)]
    linarith
  set x := Real.log (1 + γ) / Real.log a with hx
  have hx0 : 0 < x := by positivity
  have hxγ : x ≤ γ := by
    rw [hx, div_le_iff₀ (by linarith)]; nlinarith
  have hdiff : lln ((1 + γ) * a) - lln a = Real.log (1 + x) := by
    unfold lln
    rw [Real.log_mul (by linarith) (by linarith), ← Real.log_div (by positivity) (by linarith)]
    congr 1; rw [hx]; field_simp; ring
  have hlog1x : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x); linarith
  have hlb : Real.log ((1 + γ) * a) = Real.log a * (1 + x) := by
    rw [Real.log_mul (by linarith) (by linarith), hx]; field_simp; ring
  have hL0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hcoef : 0 ≤ γ - 3 * ε := by linarith
  calc (1 - 3 * ε / γ) / (1 + γ) ^ 2 * (lln ((1 + γ) * a) - lln a)
      = (γ - 3 * ε) / ((1 + γ) * (1 + γ)) * (Real.log (1 + x) / γ) := by
        rw [hdiff]; field_simp
    _ ≤ (γ - 3 * ε) / ((1 + γ) * (1 + x)) * (x / Real.log (1 + γ)) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · apply div_le_div_of_nonneg_left hcoef (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        · calc Real.log (1 + x) / γ ≤ x / γ := div_le_div_of_nonneg_right hlog1x hγ.le
            _ ≤ x / Real.log (1 + γ) := div_le_div_of_nonneg_left hx0.le hlg hlg_le
    _ = (γ - 3 * ε) * a / ((1 + γ) * a * Real.log ((1 + γ) * a)) := by
        rw [hlb, hx]; field_simp
    _ ≤ (Chebyshev.theta ((1 + γ) * a) - Chebyshev.theta a) /
          ((1 + γ) * a * Real.log ((1 + γ) * a)) := by
        apply div_le_div_of_nonneg_right hnum
        have : 0 < Real.log ((1 + γ) * a) := Real.log_pos (by nlinarith)
        positivity
    _ ≤ primeRecip ((1 + γ) * a) - primeRecip a := hb

/-- `θ x / x → 1`, in the form of two-sided bounds. -/
private lemma theta_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x, x₀ ≤ x →
      (1 - ε) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1 + ε) * x := by
  have h := Chebyshev.tendsto_theta_div_atTop
  rw [Metric.tendsto_atTop] at h
  obtain ⟨x₀, hx₀⟩ := h ε hε
  refine ⟨max x₀ 1, by positivity, fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hx)
  have := hx₀ x ((le_max_left _ _).trans hx)
  rw [Real.dist_eq, abs_lt] at this
  constructor
  · have h1 : 1 - ε < Chebyshev.theta x / x := by linarith
    rw [lt_div_iff₀ hxpos] at h1; linarith
  · have h1 : Chebyshev.theta x / x < 1 + ε := by linarith
    rw [div_lt_iff₀ hxpos] at h1; linarith

/-- Mertens-type upper bound: `∑_{u < p ≤ v} 1/p ≤ (1 + δ) log (log v / log u) + δ`. -/
private lemma mertens_upper (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ u₀ : ℝ, Real.exp 2 ≤ u₀ ∧ ∀ u v : ℝ, u₀ ≤ u → u ≤ v →
      primeRecip v - primeRecip u ≤ (1 + δ) * (lln v - lln u) + δ := by
  set γ := δ / 8 with hγ
  set ε := γ * δ / 24 with hε
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by rw [hγ]; linarith
  have hε0 : 0 < ε := by positivity
  obtain ⟨x₀, hx₀, hθ⟩ := theta_bounds ε hε0
  refine ⟨max x₀ (Real.exp 2), le_max_right _ _, fun u v hu huv => ?_⟩
  have hue : Real.exp 2 ≤ u := (le_max_right _ _).trans hu
  have hux : x₀ ≤ u := (le_max_left _ _).trans hu
  have hu1 : 1 < u := lt_of_lt_of_le (by linarith [Real.add_one_le_exp 2]) hue
  set K := (1 + 3 * ε / γ) * (1 + γ) ^ 2 with hK
  have hK1 : K ≤ 1 + δ / 2 := by
    have h1 : 3 * ε / γ = δ / 8 := by rw [hε]; field_simp; ring
    rw [hK, h1, hγ]; nlinarith
  have hK0 : 0 ≤ K := by positivity
  -- telescoping over the blocks `u (1+γ)^j`
  have htel : ∀ J : ℕ, primeRecip (u * (1 + γ) ^ J) - primeRecip u ≤
      K * (lln (u * (1 + γ) ^ J) - lln u) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have ha : u ≤ u * (1 + γ) ^ J := le_mul_of_one_le_right (by linarith)
        (one_le_pow₀ (by linarith))
      have hb := block_upper_lln γ ε hγ0 hγ1 hε0.le (a := u * (1 + γ) ^ J) (hue.trans ha)
        (hθ _ (hux.trans ha)).1 (hθ _ (hux.trans (ha.trans (by
          nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + γ) J])))).2
      rw [show (1 + γ) * (u * (1 + γ) ^ J) = u * (1 + γ) ^ (J + 1) by ring] at hb
      linarith
  -- the first block end beyond `v`
  have hex : ∃ J : ℕ, v ≤ u * (1 + γ) ^ J := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (v / u) (by linarith : (1 : ℝ) < 1 + γ)
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ (by linarith)] at hJ; linarith
  classical
  set J := Nat.find hex with hJ
  have hJv : v ≤ u * (1 + γ) ^ J := Nat.find_spec hex
  have hJlt : u * (1 + γ) ^ J ≤ (1 + γ) * v := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · rw [h0, pow_zero, mul_one]; nlinarith
    · have hmin := Nat.find_min hex (show J - 1 < J by omega)
      push Not at hmin
      have : u * (1 + γ) ^ J = (1 + γ) * (u * (1 + γ) ^ (J - 1)) := by
        calc u * (1 + γ) ^ J = u * (1 + γ) ^ ((J - 1) + 1) := by rw [Nat.sub_add_cancel hpos]
          _ = (1 + γ) * (u * (1 + γ) ^ (J - 1)) := by rw [pow_succ]; ring
      rw [this]; nlinarith
  have hv1 : 1 < v := by linarith
  have hlv : 2 ≤ Real.log v := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hlln : lln (u * (1 + γ) ^ J) ≤ lln v + γ / 2 := by
    have h1 : lln (u * (1 + γ) ^ J) ≤ lln ((1 + γ) * v) :=
      lln_mono (by linarith) hJlt
    have h2 : lln ((1 + γ) * v) ≤ lln v + γ / 2 := by
      unfold lln
      rw [Real.log_mul (by linarith) (by linarith)]
      have hlg : Real.log (1 + γ) ≤ γ := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + γ); linarith
      have hlg0 : 0 ≤ Real.log (1 + γ) := Real.log_nonneg (by linarith)
      have : Real.log (Real.log (1 + γ) + Real.log v) - Real.log (Real.log v) ≤
          Real.log (1 + γ) / Real.log v := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have := Real.log_le_sub_one_of_pos (show 0 < (Real.log (1 + γ) + Real.log v) /
          Real.log v by positivity)
        have h3 : (Real.log (1 + γ) + Real.log v) / Real.log v - 1 =
            Real.log (1 + γ) / Real.log v := by field_simp; ring
        linarith
      have h4 : Real.log (1 + γ) / Real.log v ≤ γ / 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    linarith
  have hmono : primeRecip v ≤ primeRecip (u * (1 + γ) ^ J) := primeRecip_mono hJv
  have huv' : lln u ≤ lln v := lln_mono hu1 huv
  calc primeRecip v - primeRecip u ≤ K * (lln (u * (1 + γ) ^ J) - lln u) := by
        linarith [htel J]
    _ ≤ K * (lln v - lln u + γ / 2) := mul_le_mul_of_nonneg_left (by linarith) hK0
    _ ≤ (1 + δ) * (lln v - lln u) + δ := by
        have : K * (γ / 2) ≤ δ := by rw [hγ]; nlinarith
        nlinarith

/-- Mertens-type lower bound: `∑_{u < p ≤ v} 1/p ≥ (1 - δ) log (log v / log u) - δ`. -/
private lemma mertens_lower (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ u₀ : ℝ, Real.exp 2 ≤ u₀ ∧ ∀ u v : ℝ, u₀ ≤ u → u ≤ v →
      (1 - δ) * (lln v - lln u) - δ ≤ primeRecip v - primeRecip u := by
  set γ := δ / 8 with hγ
  set ε := γ * δ / 24 with hε
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by rw [hγ]; linarith
  have hε0 : 0 < ε := by positivity
  have hεγ : 3 * ε ≤ γ := by rw [hε]; nlinarith
  obtain ⟨x₀, hx₀, hθ⟩ := theta_bounds ε hε0
  refine ⟨max x₀ (Real.exp 2), le_max_right _ _, fun u v hu huv => ?_⟩
  have hue : Real.exp 2 ≤ u := (le_max_right _ _).trans hu
  have hux : x₀ ≤ u := (le_max_left _ _).trans hu
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hu1 : 1 < u := by linarith
  set K := (1 - 3 * ε / γ) / (1 + γ) ^ 2 with hK
  have h1 : 3 * ε / γ = δ / 8 := by rw [hε]; field_simp; ring
  have hK1 : 1 - δ ≤ K := by
    rw [hK, h1, hγ, le_div_iff₀ (by positivity)]; nlinarith
  have hKle : K ≤ 1 := by
    rw [hK, h1, div_le_one (by positivity)]; nlinarith
  have hK0 : 0 ≤ K := by rw [hK, h1]; apply div_nonneg (by linarith) (by positivity)
  have htel : ∀ J : ℕ, K * (lln (u * (1 + γ) ^ J) - lln u) ≤
      primeRecip (u * (1 + γ) ^ J) - primeRecip u := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have ha : u ≤ u * (1 + γ) ^ J := le_mul_of_one_le_right (by linarith)
        (one_le_pow₀ (by linarith))
      have hb := block_lower_lln γ ε hγ0 hγ1 hε0.le hεγ (a := u * (1 + γ) ^ J) (hue.trans ha)
        (hθ _ (hux.trans ha)).2 (hθ _ (hux.trans (ha.trans (by
          nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + γ) J])))).1
      rw [show (1 + γ) * (u * (1 + γ) ^ J) = u * (1 + γ) ^ (J + 1) by ring] at hb
      linarith
  have hex : ∃ J : ℕ, v < u * (1 + γ) ^ (J + 1) := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (v / u) (by linarith : (1 : ℝ) < 1 + γ)
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ (by linarith)] at hJ
    have : (1 + γ) ^ J ≤ (1 + γ) ^ (J + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  classical
  set J := Nat.find hex with hJ
  have hJv : v < u * (1 + γ) ^ (J + 1) := Nat.find_spec hex
  have hJle : u * (1 + γ) ^ J ≤ v := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact huv
    · have hmin := Nat.find_min hex (show J - 1 < J by omega)
      push Not at hmin
      rwa [show J - 1 + 1 = J by omega] at hmin
  have hpos1 : 0 < 1 + γ := by linarith
  have hlower : v / (1 + γ) ≤ u * (1 + γ) ^ J := by
    rw [div_le_iff₀ hpos1, pow_succ] at *; nlinarith
  have hv1 : 1 < v := by linarith
  have hlv : 2 ≤ Real.log v := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hlg : Real.log (1 + γ) ≤ γ := by
    have := Real.log_le_sub_one_of_pos hpos1; linarith
  have hlg0 : 0 ≤ Real.log (1 + γ) := Real.log_nonneg (by linarith)
  have hvγ : 1 < v / (1 + γ) := by
    rw [lt_div_iff₀ hpos1]
    have : Real.exp 2 ≤ v := hue.trans huv
    nlinarith
  have hlln : lln v - γ ≤ lln (u * (1 + γ) ^ J) := by
    have h2 : lln v - γ ≤ lln (v / (1 + γ)) := by
      unfold lln
      rw [Real.log_div (by linarith) (by linarith)]
      have hpos2 : 0 < Real.log v - Real.log (1 + γ) := by linarith
      have : Real.log (Real.log v) - Real.log (Real.log v - Real.log (1 + γ)) ≤
          Real.log (1 + γ) / (Real.log v - Real.log (1 + γ)) := by
        rw [← Real.log_div (by linarith) hpos2.ne']
        have := Real.log_le_sub_one_of_pos (show 0 < Real.log v /
          (Real.log v - Real.log (1 + γ)) by positivity)
        have h3 : Real.log v / (Real.log v - Real.log (1 + γ)) - 1 =
            Real.log (1 + γ) / (Real.log v - Real.log (1 + γ)) := by field_simp; ring
        linarith
      have h4 : Real.log (1 + γ) / (Real.log v - Real.log (1 + γ)) ≤ γ := by
        rw [div_le_iff₀ hpos2]; nlinarith
      linarith
    exact h2.trans (lln_mono hvγ hlower)
  have hmono : primeRecip (u * (1 + γ) ^ J) ≤ primeRecip v := primeRecip_mono hJle
  have huv' : lln u ≤ lln v := lln_mono hu1 huv
  by_cases hcase : γ ≤ lln v - lln u
  · calc (1 - δ) * (lln v - lln u) - δ ≤ K * (lln v - lln u) - K * γ := by
          have : K * γ ≤ δ := by rw [hγ]; nlinarith
          nlinarith
      _ = K * (lln v - γ - lln u) := by ring
      _ ≤ K * (lln (u * (1 + γ) ^ J) - lln u) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ primeRecip v - primeRecip u := by linarith [htel J]
  · push Not at hcase
    have h0 : 0 ≤ primeRecip v - primeRecip u := by linarith [primeRecip_mono huv]
    have : (1 - δ) * (lln v - lln u) - δ ≤ 0 := by
      have : γ ≤ δ := by rw [hγ]; linarith
      nlinarith
    linarith

/-- Prime powers up to `N` that are not primes have reciprocal sum at most `2`. -/
private lemma sum_inv_nonprime_le (Q : Finset ℕ) (N : ℕ)
    (hQ : ∀ q ∈ Q, IsPrimePow q ∧ ¬ q.Prime ∧ q ≤ N) :
    ∑ q ∈ Q, (1 : ℝ) / q ≤ 2 := by
  classical
  set P := (Finset.Ioc 0 N).filter Nat.Prime with hP
  set g : ℕ → ℕ × ℕ := fun q => (q.minFac, q.factorization q.minFac) with hg
  have hspec : ∀ q ∈ Q, (g q).1 ^ (g q).2 = q := by
    intro q hq
    exact (hQ q hq).1.minFac_pow_factorization_eq
  have hinj : Set.InjOn g (Q : Set ℕ) := by
    intro a ha b hb hab
    rw [← hspec a ha, ← hspec b hb, hab]
  have himg : Q.image g ⊆ P ×ˢ Finset.Icc 2 N := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hpp := (hQ q hq).1
    have hqN := (hQ q hq).2.2
    have hmin : q.minFac.Prime := Nat.minFac_prime hpp.one_lt.ne'
    have hk := hspec q hq
    simp only [g] at hk ⊢
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    refine ⟨⟨⟨hmin.pos, (Nat.minFac_le hpp.pos).trans hqN⟩, hmin⟩, ?_, ?_⟩
    · by_contra hlt
      have hk1 : q.factorization q.minFac ≤ 1 := by omega
      have hk0 : q.factorization q.minFac ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hk; exact hpp.one_lt.ne' hk.symm
      have : q.factorization q.minFac = 1 := by omega
      rw [this, pow_one] at hk
      exact (hQ q hq).2.1 (hk ▸ hmin)
    · have h1 : q.factorization q.minFac < q.minFac ^ q.factorization q.minFac :=
        Nat.lt_pow_self hmin.one_lt
      rw [hk] at h1
      exact (h1.le).trans hqN
  have hsum1 : ∑ q ∈ Q, (1 : ℝ) / q =
      ∑ x ∈ Q.image g, (1 : ℝ) / ((x.1 : ℝ) ^ x.2) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Nat.cast_pow, hspec q hq]
  rw [hsum1]
  calc ∑ x ∈ Q.image g, (1 : ℝ) / ((x.1 : ℝ) ^ x.2)
      ≤ ∑ x ∈ P ×ˢ Finset.Icc 2 N, (1 : ℝ) / ((x.1 : ℝ) ^ x.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    _ = ∑ p ∈ P, ∑ k ∈ Finset.Icc 2 N, ((1 : ℝ) / p) ^ k := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
        rw [one_div_pow]
    _ ≤ ∑ p ∈ P, 2 * ((p : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
        have hr1 : (1 : ℝ) / p ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hgeo := geom_sum_Ico_le_of_lt_one hr0 (by linarith : (1 : ℝ) / p < 1)
          (m := 2) (n := N + 1)
        rw [show Finset.Icc 2 N = Finset.Ico 2 (N + 1) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
        refine hgeo.trans ?_
        rw [div_le_iff₀ (by linarith)]
        have : ((1 : ℝ) / p) ^ 2 = ((p : ℝ) ^ 2)⁻¹ := by rw [one_div, inv_pow]
        rw [this]
        have hpos : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
        nlinarith
    _ = 2 * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ i ∈ Finset.Ioo 1 (N + 1), ((i : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          rw [Finset.mem_Ioo]
          exact ⟨hp'.2.one_lt, Nat.lt_succ_of_le (Finset.mem_Ioc.mp hp'.1).2⟩
        · intro _ _ _; positivity
    _ ≤ 2 * (2 / (1 + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have := sum_Ioo_inv_sq_le (α := ℝ) 1 (N + 1)
        push_cast at this ⊢
        linarith
    _ = 2 := by norm_num

/-- Prime powers up to `N` have reciprocal sum at most `primeRecip N + 2`. -/
private lemma sum_inv_primePow_le (Q : Finset ℕ) (N : ℕ) (hQ : ∀ q ∈ Q, IsPrimePow q ∧ q ≤ N) :
    ∑ q ∈ Q, (1 : ℝ) / q ≤ primeRecip N + 2 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Q Nat.Prime]
  have h1 : ∑ q ∈ Q.filter Nat.Prime, (1 : ℝ) / q ≤ primeRecip N := by
    unfold primeRecip
    rw [Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_Ioc.mpr ⟨hq.2.pos, (hQ q hq.1).2⟩, hq.2⟩
    · intro q _ _; positivity
  have h2 : ∑ q ∈ Q.filter (fun q => ¬ Nat.Prime q), (1 : ℝ) / q ≤ 2 :=
    sum_inv_nonprime_le _ N fun q hq =>
      ⟨(hQ q (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2,
        (hQ q (Finset.mem_filter.mp hq).1).2⟩
  linarith

/-! ### Pruning -/

private lemma rs_sdiff (A B : Finset ℕ) (h : B ⊆ A) : rs A - rs (A \ B) = rs B := by
  unfold rs
  rw [← Finset.sum_sdiff h]; ring

private lemma rs_loc (A : Finset ℕ) (q : ℕ) (hq : 0 < q) : rs (loc A q) = rsq A q / q := by
  unfold rs rsq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

private lemma ppA_mono {A B : Finset ℕ} (h : B ⊆ A) : ppA B ⊆ ppA A :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

private lemma loc_mono {A B : Finset ℕ} (h : B ⊆ A) (q : ℕ) : loc B q ⊆ loc A q :=
  Finset.filter_subset_filter _ h

/-- Removing the local parts with small weight one prime power at a time (the loss is
controlled by the prime powers removed). -/
private lemma prune_local_aux (c : ℝ) (hc : 0 ≤ c) :
    ∀ A : Finset ℕ, (∀ n ∈ A, 0 < n) → ∃ B ⊆ A, (∀ q ∈ ppA B, c ≤ rsq B q) ∧
      rs A - rs B ≤ c * ∑ q ∈ ppA A \ ppA B, (1 : ℝ) / q := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hpos
    have h0 : ∀ m ∈ A, m ≠ 0 := fun m hm => (hpos m hm).ne'
    by_cases hgood : ∀ q ∈ ppA A, c ≤ rsq A q
    · exact ⟨A, subset_rfl, hgood, by simp⟩
    push Not at hgood
    obtain ⟨q, hqA, hqc⟩ := hgood
    have hqpp : IsPrimePow q := by
      obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hqA
      exact isPrimePow_of_mem_ppf hm
    set A' := A \ loc A q with hA'
    have hlocA : loc A q ⊆ A := Finset.filter_subset _ _
    have hne : (loc A q).Nonempty := by
      obtain ⟨m, hm, hqm⟩ := Finset.mem_biUnion.mp hqA
      exact ⟨m, (mem_loc_iff h0 hqpp).mpr ⟨hm, hqm⟩⟩
    have hsub : A' ⊂ A := Finset.sdiff_ssubset hlocA hne
    obtain ⟨B, hBA', hBgood, hBloss⟩ :=
      ih A' hsub (fun m hm => hpos m (Finset.sdiff_subset hm))
    refine ⟨B, hBA'.trans Finset.sdiff_subset, hBgood, ?_⟩
    have hqA' : q ∉ ppA A' := by
      intro h
      obtain ⟨m, hm, hqm⟩ := Finset.mem_biUnion.mp h
      have hmA := Finset.mem_sdiff.mp hm
      exact hmA.2 ((mem_loc_iff h0 hqpp).mpr ⟨hmA.1, hqm⟩)
    have hqB : q ∉ ppA B := fun h => hqA' (ppA_mono hBA' h)
    have hloss1 : rs A - rs A' = rsq A q / q := by
      rw [hA', rs_sdiff A _ hlocA, rs_loc A q hqpp.pos]
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqpp.pos
    have hsplit : ∑ r ∈ ppA A \ ppA B, (1 : ℝ) / r ≥
        1 / q + ∑ r ∈ ppA A' \ ppA B, (1 : ℝ) / r := by
      have hsubs : insert q (ppA A' \ ppA B) ⊆ ppA A \ ppA B := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact Finset.mem_sdiff.mpr ⟨hqA, hqB⟩
        · have := Finset.mem_sdiff.mp hr
          exact Finset.mem_sdiff.mpr ⟨ppA_mono Finset.sdiff_subset this.1, this.2⟩
      have hnot : q ∉ ppA A' \ ppA B := fun h => hqA' (Finset.mem_sdiff.mp h).1
      have := Finset.sum_le_sum_of_subset_of_nonneg hsubs
        (fun r _ _ => by positivity : ∀ r ∈ ppA A \ ppA B, r ∉ insert q (ppA A' \ ppA B) →
          (0 : ℝ) ≤ 1 / r)
      rw [Finset.sum_insert hnot] at this
      linarith
    have h1 : rsq A q / q ≤ c * (1 / q) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hqc.le hqpos.le
    calc rs A - rs B = (rs A - rs A') + (rs A' - rs B) := by ring
      _ ≤ c * (1 / q) + c * ∑ r ∈ ppA A' \ ppA B, (1 : ℝ) / r := by
          rw [hloss1]; linarith
      _ ≤ c * ∑ r ∈ ppA A \ ppA B, (1 : ℝ) / r := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsplit hc

/-- `∑_{p ≤ N} 1/p ≤ 2 log log N + C`. -/
private lemma primeRecip_le_two_LL : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 16 ≤ N →
    primeRecip N ≤ 2 * LL N + C := by
  obtain ⟨u₀, hu₀, hmert⟩ := mertens_upper 1 one_pos le_rfl
  have hp0' : 0 ≤ primeRecip u₀ := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨primeRecip u₀ + 1 + 2 * |lln u₀|, by positivity, fun N hN => ?_⟩
  have hLL : 0 ≤ LL N := by
    unfold LL
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp0 : 0 ≤ primeRecip u₀ := Finset.sum_nonneg fun _ _ => by positivity
  rcases le_or_gt u₀ N with h | h
  · have := hmert u₀ N le_rfl h
    have hl : lln (N : ℝ) = LL N := rfl
    have : -lln u₀ ≤ |lln u₀| := neg_le_abs _
    nlinarith
  · have := primeRecip_mono h.le
    nlinarith [abs_nonneg (lln u₀)]

/-- `log log N` is eventually small against any power of `log N`. -/
private lemma eventually_LL_le (c : ℝ) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, K * (LL N + 1) ≤ Real.log N ^ c := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho := (isLittleO_log_rpow_atTop hc).comp_tendsto hlog
  have hK : 0 < |K| + 1 := by positivity
  have h1 := ho.bound (show (0 : ℝ) < 1 / (2 * (|K| + 1)) by positivity)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, 2 * (|K| + 1) ≤ Real.log N ^ c :=
    (tendsto_rpow_atTop hc |>.comp hlog).eventually_ge_atTop _
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ Real.log N := hlog.eventually_ge_atTop 1
  filter_upwards [h1, h2, h3] with N hN1 hN2 hN3
  simp only [Function.comp, Real.norm_eq_abs] at hN1
  have hpow : 0 < Real.log N ^ c := Real.rpow_pos_of_pos (by linarith) c
  rw [abs_of_pos hpow] at hN1
  have hLL : LL N ≤ |LL N| := le_abs_self _
  unfold LL at hLL ⊢
  have hKabs : K ≤ |K| := le_abs_self K
  have hLL0 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hN3
  have : (|K| + 1) * Real.log (Real.log N) ≤ Real.log N ^ c / 2 := by
    rw [abs_of_nonneg hLL0] at hN1
    have := mul_le_mul_of_nonneg_left hN1 hK.le
    rw [show (|K| + 1) * (1 / (2 * (|K| + 1)) * Real.log N ^ c) = Real.log N ^ c / 2 by
      field_simp] at this
    exact this
  nlinarith [abs_nonneg K]

/-- Lemma 6 of the source: prune to make every local part large, losing little. -/
private lemma prune_local : ∀ᶠ N : ℕ in Filter.atTop, ∀ D : Finset ℕ,
    (∀ n ∈ D, 0 < n ∧ n ≤ N) → ∃ B ⊆ D,
      rs D - 1 / Real.log N ^ (1 / 200 : ℝ) ≤ rs B ∧
      ∀ q ∈ ppA B, 2 * Real.log N ^ (-(1 / 100 : ℝ)) ≤ rsq B q := by
  obtain ⟨C, hC0, hC⟩ := primeRecip_le_two_LL
  filter_upwards [eventually_LL_le (1 / 200) (by norm_num) (4 * (C + 2)),
    Filter.eventually_ge_atTop 16] with N hN hN16 D hD
  have hlogN : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN16
    linarith
  set c := 2 * Real.log N ^ (-(1 / 100 : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨B, hBD, hBgood, hBloss⟩ := prune_local_aux c hc0 D (fun n hn => (hD n hn).1)
  refine ⟨B, hBD, ?_, hBgood⟩
  have hpp : ∀ q ∈ ppA D \ ppA B, IsPrimePow q ∧ q ≤ N := by
    intro q hq
    obtain ⟨m, hm, hqm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hq).1
    exact ⟨isPrimePow_of_mem_ppf hqm, (Nat.le_of_dvd (hD m hm).1 (dvd_of_mem_ppf hqm)).trans
      (hD m hm).2⟩
  have hsum := sum_inv_primePow_le _ N hpp
  have hpr := hC N hN16
  have hLL0 : 0 ≤ LL N := by unfold LL; exact Real.log_nonneg hlogN.le
  -- `c (2 LL + C + 2) ≤ (log N)^(-1/200)`
  have hkey : c * (2 * LL N + C + 2) ≤ 1 / Real.log N ^ (1 / 200 : ℝ) := by
    have hpos : 0 < Real.log N ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h100 : Real.log N ^ (-(1 / 100 : ℝ)) =
        1 / (Real.log N ^ (1 / 200 : ℝ) * Real.log N ^ (1 / 200 : ℝ)) := by
      rw [← Real.rpow_add (by linarith), Real.rpow_neg (by linarith), one_div]
      norm_num
    rw [hc, h100]
    rw [show 2 * (1 / (Real.log N ^ (1 / 200 : ℝ) * Real.log N ^ (1 / 200 : ℝ))) *
        (2 * LL N + C + 2) = (2 * (2 * LL N + C + 2) / Real.log N ^ (1 / 200 : ℝ)) *
        (1 / Real.log N ^ (1 / 200 : ℝ)) by field_simp]
    have : 2 * (2 * LL N + C + 2) / Real.log N ^ (1 / 200 : ℝ) ≤ 1 := by
      rw [div_le_one hpos]; nlinarith
    calc 2 * (2 * LL N + C + 2) / Real.log N ^ (1 / 200 : ℝ) * (1 / Real.log N ^ (1 / 200 : ℝ))
        ≤ 1 * (1 / Real.log N ^ (1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  have : rs D - rs B ≤ 1 / Real.log N ^ (1 / 200 : ℝ) := by
    calc rs D - rs B ≤ c * ∑ q ∈ ppA D \ ppA B, (1 : ℝ) / q := hBloss
      _ ≤ c * (primeRecip N + 2) := mul_le_mul_of_nonneg_left hsum hc0
      _ ≤ c * (2 * LL N + C + 2) := mul_le_mul_of_nonneg_left (by linarith) hc0
      _ ≤ _ := hkey
  linarith

/-- Lemma 7 of the source: prune to a prescribed reciprocal sum keeping every local part
large. -/
private lemma pruning : ∀ᶠ N : ℕ in Filter.atTop, ∀ (M : ℕ) (A : Finset ℕ) (α : ℝ),
    Real.sqrt N ≤ M → (∀ n ∈ A, M ≤ n ∧ n ≤ N) →
    2 / Real.log N ^ (1 / 200 : ℝ) < α → α + 1 / Real.log N ^ (1 / 200 : ℝ) ≤ rs A →
    (∀ q ∈ ppA A, (q : ℝ) ≤ M / Real.log N ^ (1 / 100 : ℝ)) →
    ∃ B ⊆ A, α - 1 / M ≤ rs B ∧ rs B < α ∧
      ∀ q ∈ ppA B, Real.log N ^ (-(1 / 100 : ℝ)) ≤ rsq B q := by
  filter_upwards [prune_local, Filter.eventually_ge_atTop 16] with N hprune hN16
  intro M A α hM hA hα hRA hqM
  have hlogN : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN16
    linarith
  have hMpos : (0 : ℝ) < M := by
    have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))
    linarith
  have hMpos' : 0 < M := by exact_mod_cast hMpos
  set c := Real.log N ^ (-(1 / 100 : ℝ)) with hc
  set e := 1 / Real.log N ^ (1 / 200 : ℝ) with he
  have hc0 : 0 ≤ c := by positivity
  have he0 : 0 < e := by positivity
  have hcM : ∀ q ∈ ppA A, (q : ℝ) / M ≤ c := by
    intro q hq
    have := hqM q hq
    rw [div_le_iff₀ hMpos]
    rw [hc, Real.rpow_neg (by linarith)]
    calc (q : ℝ) ≤ M / Real.log N ^ (1 / 100 : ℝ) := this
      _ = (Real.log N ^ (1 / 100 : ℝ))⁻¹ * M := by ring
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => lt_of_lt_of_le hMpos' (hA n hn).1
  have h2e : 2 * e < α := by rw [he, mul_one_div]; exact hα
  -- one removal step
  have hstep : ∀ D ⊆ A, α ≤ rs D → (∀ q ∈ ppA D, c ≤ rsq D q) →
      ∃ x ∈ D, ∀ q ∈ ppA (D.erase x), c ≤ rsq (D.erase x) q := by
    intro D hDA hαD hDloc
    obtain ⟨B, hBD, hBrs, hBloc⟩ := hprune D (fun n hn => ⟨hpos n (hDA hn), (hA n (hDA hn)).2⟩)
    have hBne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have h0 : rs (∅ : Finset ℕ) = 0 := by simp [rs]
      rw [h0] at hBrs
      linarith
    obtain ⟨x, hxB⟩ := hBne
    have hxD : x ∈ D := hBD hxB
    refine ⟨x, hxD, fun q hq => ?_⟩
    have hqD : q ∈ ppA D := ppA_mono (Finset.erase_subset x D) hq
    have hqA : q ∈ ppA A := ppA_mono hDA hqD
    have hlocE : loc (D.erase x) q = (loc D q).erase x := by
      unfold loc; rw [Finset.filter_erase]
    by_cases hxq : x ∈ loc D q
    · have hxBq : x ∈ loc B q := Finset.mem_filter.mpr ⟨hxB, (Finset.mem_filter.mp hxq).2⟩
      have hqpp : IsPrimePow q := by
        obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hqD
        exact isPrimePow_of_mem_ppf hm
      have hqB : q ∈ ppA B := by
        have h0B : ∀ m ∈ B, m ≠ 0 := fun m hm => (hpos m (hDA (hBD hm))).ne'
        exact Finset.mem_biUnion.mpr ⟨x, hxB, ((mem_loc_iff h0B hqpp).mp hxBq).2⟩
      have h1 : rsq B q - (q : ℝ) / x ≤ rsq (D.erase x) q := by
        unfold rsq
        rw [hlocE, ← Finset.sum_erase_eq_sub hxBq]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase x (loc_mono hBD q)) (fun _ _ _ => by positivity)
      have hxM : (q : ℝ) / x ≤ q / M := by
        apply div_le_div_of_nonneg_left (by positivity) hMpos
        exact_mod_cast (hA x (hDA hxD)).1
      have := hBloc q hqB
      linarith [hcM q hqA]
    · have : loc (D.erase x) q = loc D q := by rw [hlocE, Finset.erase_eq_of_notMem hxq]
      unfold rsq; rw [this]; exact hDloc q hqD
  -- induction on the size
  have hind : ∀ D : Finset ℕ, D ⊆ A → α ≤ rs D → (∀ q ∈ ppA D, c ≤ rsq D q) →
      ∃ B ⊆ D, α - 1 / M ≤ rs B ∧ rs B < α ∧ ∀ q ∈ ppA B, c ≤ rsq B q := by
    intro D
    induction D using Finset.strongInduction with
    | H D ih =>
      intro hDA hαD hDloc
      obtain ⟨x, hxD, hloc'⟩ := hstep D hDA hαD hDloc
      have hrs' : rs (D.erase x) = rs D - 1 / x := by
        unfold rs; rw [Finset.sum_erase_eq_sub hxD]
      have hx : (1 : ℝ) / x ≤ 1 / M := by
        apply div_le_div_of_nonneg_left (by norm_num) hMpos
        exact_mod_cast (hA x (hDA hxD)).1
      by_cases hlt : rs (D.erase x) < α
      · exact ⟨D.erase x, Finset.erase_subset x D, by linarith, hlt, hloc'⟩
      · obtain ⟨B, hB, h1, h2, h3⟩ := ih (D.erase x) (Finset.erase_ssubset hxD)
          ((Finset.erase_subset x D).trans hDA) (not_lt.mp hlt) hloc'
        exact ⟨B, hB.trans (Finset.erase_subset x D), h1, h2, h3⟩
  obtain ⟨B₀, hB₀A, hB₀rs, hB₀loc⟩ := hprune A (fun n hn => ⟨hpos n hn, (hA n hn).2⟩)
  have hαB₀ : α ≤ rs B₀ := by linarith
  have hloc0 : ∀ q ∈ ppA B₀, c ≤ rsq B₀ q := fun q hq =>
    le_trans (by linarith) (hB₀loc q hq)
  obtain ⟨B, hBB₀, h1, h2, h3⟩ := hind B₀ hB₀A hαB₀ hloc0
  exact ⟨B, hBB₀.trans hB₀A, h1, h2, h3⟩

private lemma log_large (B : ℝ) : ∀ᶠ N : ℕ in Filter.atTop, B ≤ Real.log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

private lemma LL_large (B : ℝ) : ∀ᶠ N : ℕ in Filter.atTop, B ≤ LL N :=
  ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop B

/-! ### Arithmetic lemmas -/

/-- `2^ω(m) ≤ m`. -/
private lemma two_pow_card_primeFactors_le (m : ℕ) (hm : m ≠ 0) :
    2 ^ m.primeFactors.card ≤ m := by
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-- Prime powers dividing a positive integer `m ≤ N` have reciprocal sum `o(log log N)`. -/
private lemma ppDiv_small : ∀ᶠ N : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m → m ≤ N →
    ∑ q ∈ (Finset.range (m + 1)).filter (fun q => IsPrimePow q ∧ q ∣ m), (1 : ℝ) / q ≤
      LL N / 100 := by
  classical
  obtain ⟨C, hC0, hC⟩ := primeRecip_le_two_LL
  have hLL : Filter.Tendsto (fun N : ℕ => LL N) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hlogo := (Real.isLittleO_log_id_atTop.comp_tendsto hLL).bound
    (show (0 : ℝ) < 1 / 400 by norm_num)
  filter_upwards [hlogo, LL_large (200 * (2 * Real.log 2 + C + 3)), LL_large 1, log_large 4]
    with N hN hL1 hL2 hl
  intro m hm1 hmN
  simp only [Function.comp, Real.norm_eq_abs, id] at hN
  set L := LL N with hLdef
  have hL0 : 0 < L := by linarith
  rw [abs_of_pos hL0] at hN
  set ℓ := Real.log N with hℓ
  set U : ℕ := ⌊ℓ ^ 2⌋₊ with hU
  have hU16 : 16 ≤ U :=
    Nat.le_floor (by push_cast; nlinarith [mul_le_mul hl hl (by norm_num) (by linarith)])
  have hUR : ℓ ^ 2 - 1 ≤ (U : ℝ) := by
    have := Nat.lt_floor_add_one (ℓ ^ 2); rw [← hU] at this; linarith
  have hUR' : (U : ℝ) ≤ ℓ ^ 2 := Nat.floor_le (by positivity)
  set Q := (Finset.range (m + 1)).filter (fun q => IsPrimePow q ∧ q ∣ m) with hQ
  have hQmem : ∀ q ∈ Q, IsPrimePow q ∧ q ∣ m ∧ q ≤ m := by
    intro q hq
    rw [hQ, Finset.mem_filter, Finset.mem_range] at hq
    exact ⟨hq.2.1, hq.2.2, by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not Q Nat.Prime,
    ← Finset.sum_filter_add_sum_filter_not (Q.filter Nat.Prime) (fun q => q ≤ U)]
  -- small primes
  have hsmall : ∑ q ∈ (Q.filter Nat.Prime).filter (fun q => q ≤ U), (1 : ℝ) / q ≤
      2 * LL U + C := by
    refine le_trans ?_ (hC U hU16)
    unfold primeRecip
    rw [Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [Finset.mem_filter] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq.1.2.pos, hq.2⟩, hq.1.2⟩
    · intro _ _ _; positivity
  -- large primes: at most `log₂ N` of them, each `< 1/U`
  have hlarge : ∑ q ∈ (Q.filter Nat.Prime).filter (fun q => ¬ q ≤ U), (1 : ℝ) / q ≤ 1 := by
    have hcard : (((Q.filter Nat.Prime).filter (fun q => ¬ q ≤ U)).card : ℝ) ≤ ℓ / Real.log 2 := by
      have hsub : (Q.filter Nat.Prime).filter (fun q => ¬ q ≤ U) ⊆ m.primeFactors := by
        intro q hq
        simp only [Finset.mem_filter] at hq
        exact Nat.mem_primeFactors.mpr ⟨hq.1.2, (hQmem q hq.1.1).2.1, by omega⟩
      have h1 := Finset.card_le_card hsub
      have h2 := two_pow_card_primeFactors_le m (by omega)
      have h3 : ((2 : ℝ) ^ m.primeFactors.card) ≤ N := by exact_mod_cast h2.trans hmN
      have h4 : (m.primeFactors.card : ℝ) * Real.log 2 ≤ ℓ := by
        rw [← Real.log_pow, hℓ]; exact Real.log_le_log (by positivity) h3
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      have : ((((Q.filter Nat.Prime).filter (fun q => ¬ q ≤ U)).card : ℕ) : ℝ) ≤
          m.primeFactors.card := by exact_mod_cast h1
      nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hterm : ∀ q ∈ (Q.filter Nat.Prime).filter (fun q => ¬ q ≤ U), (1 : ℝ) / q ≤ 1 / U := by
      intro q hq
      simp only [Finset.mem_filter] at hq
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : U ≤ q))
    calc ∑ q ∈ (Q.filter Nat.Prime).filter (fun q => ¬ q ≤ U), (1 : ℝ) / q
        ≤ ∑ _q ∈ (Q.filter Nat.Prime).filter (fun q => ¬ q ≤ U), (1 : ℝ) / U :=
          Finset.sum_le_sum hterm
      _ = (((Q.filter Nat.Prime).filter (fun q => ¬ q ≤ U)).card : ℝ) / U := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (ℓ / Real.log 2) / U := div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ 1 := by
          rw [div_le_one (by positivity), div_le_iff₀ (Real.log_pos (by norm_num))]
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith
  -- non-prime prime powers
  have hnp : ∑ q ∈ Q.filter (fun q => ¬ Nat.Prime q), (1 : ℝ) / q ≤ 2 := by
    apply sum_inv_nonprime_le _ N
    intro q hq
    rw [Finset.mem_filter] at hq
    exact ⟨(hQmem q hq.1).1, hq.2, (hQmem q hq.1).2.2.trans hmN⟩
  -- `LL U ≤ log 2 + log L`
  have hLLU : LL U ≤ Real.log 2 + Real.log L := by
    unfold LL
    have hU1 : (1 : ℝ) < U := by exact_mod_cast (show 1 < U by omega)
    have h1 : Real.log U ≤ 2 * L := by
      calc Real.log U ≤ Real.log (ℓ ^ 2) := Real.log_le_log (by linarith) hUR'
        _ = 2 * L := by rw [Real.log_pow, hLdef, LL, ← hℓ]; push_cast; ring
    calc Real.log (Real.log U) ≤ Real.log (2 * L) :=
          Real.log_le_log (Real.log_pos hU1) h1
      _ = Real.log 2 + Real.log L := Real.log_mul (by norm_num) hL0.ne'
  have hlogL : Real.log L ≤ L / 400 := by
    have := hN; rw [abs_le] at this; linarith [this.2]
  nlinarith

/-- Rankin's bound: `R(A) ≤ λ^(-t₀) exp(λ S)` when every element has at least `t₀` prime
factors, where `S` is the reciprocal sum of the prime powers involved. -/
private lemma rs_le_rankin (A : Finset ℕ) (h0 : ∀ n ∈ A, 0 < n) (t₀ l : ℝ) (hl : 1 ≤ l)
    (ht : ∀ n ∈ A, t₀ ≤ n.primeFactors.card) :
    rs A ≤ l ^ (-t₀) * Real.exp (l * ∑ q ∈ ppA A, (1 : ℝ) / q) := by
  classical
  have hl0 : 0 < l := by linarith
  have hstep : ∀ n ∈ A, (1 : ℝ) / n ≤ l ^ (-t₀) * ∏ q ∈ ppf n, (l / q) := by
    intro n hn
    have hn0 : n ≠ 0 := (h0 n hn).ne'
    have hnR : (∏ q ∈ ppf n, (q : ℝ)) = n := by rw [← Nat.cast_prod, prod_ppf hn0]
    have hprod : ∏ q ∈ ppf n, (l / q) = l ^ (n.primeFactors.card) * ((1 : ℝ) / n) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, card_ppf, hnR, div_eq_mul_one_div]
    rw [hprod, ← mul_assoc]
    have hpow : 1 ≤ l ^ (-t₀) * l ^ (n.primeFactors.card) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hl0]
      exact Real.one_le_rpow hl (by linarith [ht n hn])
    have hpos : (0 : ℝ) ≤ 1 / n := by positivity
    nlinarith
  calc rs A = ∑ n ∈ A, (1 : ℝ) / n := rfl
    _ ≤ ∑ n ∈ A, l ^ (-t₀) * ∏ q ∈ ppf n, (l / q) := Finset.sum_le_sum hstep
    _ = l ^ (-t₀) * ∑ n ∈ A, ∏ q ∈ ppf n, (l / q) := by rw [Finset.mul_sum]
    _ ≤ l ^ (-t₀) * ∑ T ∈ (ppA A).powerset, ∏ q ∈ T, (l / q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hinj : Set.InjOn ppf (A : Set ℕ) := by
          intro a ha b hb hab
          rw [← prod_ppf (h0 a ha).ne', ← prod_ppf (h0 b hb).ne']
          rw [hab]
        have himg : ∑ n ∈ A, ∏ q ∈ ppf n, l / (q : ℝ) =
            ∑ T ∈ A.image ppf, ∏ q ∈ T, l / (q : ℝ) :=
          (Finset.sum_image (f := fun T : Finset ℕ => ∏ q ∈ T, l / (q : ℝ)) hinj).symm
        rw [himg]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro T hT
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hT
          exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem ppf hn)
        · intro T _ _; exact Finset.prod_nonneg fun q _ => by positivity
    _ = l ^ (-t₀) * ∏ q ∈ ppA A, (1 + l / q) := by rw [Finset.prod_one_add]
    _ ≤ l ^ (-t₀) * Real.exp (l * ∑ q ∈ ppA A, (1 : ℝ) / q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun q _ => by positivity) fun q _ => ?_
        rw [mul_one_div, add_comm]
        exact Real.add_one_le_exp _

/-- Many prime factors force a large reciprocal sum of the prime powers involved. -/
private lemma ppA_large (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ, (∀ n ∈ A, 0 < n) →
      Real.log N ^ (-(ε / 2)) ≤ rs A →
      (∀ n ∈ A, (1 - ε) * LL N ≤ n.primeFactors.card ∧ (n.primeFactors.card : ℝ) ≤ 2 * LL N) →
      (1 - 2 * ε) * Real.exp (-1) * LL N ≤ ∑ q ∈ ppA A, (1 : ℝ) / q := by
  filter_upwards [Filter.eventually_ge_atTop 16] with N hN A h0 hR hω
  have hlogN : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    linarith
  have hLL : 0 < LL N := Real.log_pos hlogN
  set S := ∑ q ∈ ppA A, (1 : ℝ) / q with hS
  set t₀ := (1 - ε) * LL N with ht₀
  have ht₀pos : 0 < t₀ := by rw [ht₀]; nlinarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ => by positivity
  have he1 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  by_cases hSt : t₀ ≤ S
  · calc (1 - 2 * ε) * Real.exp (-1) * LL N ≤ (1 - ε) * 1 * LL N := by
          apply mul_le_mul_of_nonneg_right _ hLL.le
          apply mul_le_mul (by linarith) he1 (Real.exp_pos _).le (by linarith)
      _ = t₀ := by ring
      _ ≤ S := hSt
  push Not at hSt
  -- `S > 0`
  have hRpos : 0 < rs A := lt_of_lt_of_le (by positivity) hR
  have hSpos : 0 < S := by
    rcases hS0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hb := rs_le_rankin A h0 t₀ 1 le_rfl (fun n hn => (hω n hn).1)
      have hA : A.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [rs] at hRpos
      obtain ⟨n, hn⟩ := hA
      have hωn := (hω n hn).1
      -- `S = 0` forces `ppA A = ∅`, so `n = 1`, contradicting `ω(n) ≥ t₀ > 0`
      have hempty : ppA A = ∅ := by
        by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have : (0 : ℝ) < 1 / q := by
          have : 0 < q := by
            obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hq
            exact (isPrimePow_of_mem_ppf hm).pos
          positivity
        have := Finset.single_le_sum (fun q _ => by positivity : ∀ q ∈ ppA A, (0 : ℝ) ≤ 1 / q) hq
        linarith
      have : ppf n = ∅ := Finset.subset_empty.mp (hempty ▸ Finset.subset_biUnion_of_mem ppf hn)
      rw [← card_ppf, this, Finset.card_empty] at hωn
      push_cast at hωn
      linarith
  set l := t₀ / S with hl
  have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ hSpos]; linarith
  have hb := rs_le_rankin A h0 t₀ l hl1 (fun n hn => (hω n hn).1)
  have hlS : l * S = t₀ := by rw [hl]; field_simp
  rw [hlS] at hb
  -- `log N ^ (-ε/2) ≤ (S / t₀)^t₀ e^t₀`
  have hkey : Real.log N ^ (-(ε / 2)) ≤ (Real.exp 1 * S / t₀) ^ t₀ := by
    refine hR.trans (hb.trans (le_of_eq ?_))
    rw [hl, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      ← Real.exp_one_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  -- take logarithms
  have hu : 0 < Real.exp 1 * S / t₀ := by positivity
  have hlog := Real.log_le_log (by positivity) hkey
  rw [Real.log_rpow (by linarith), Real.log_rpow hu] at hlog
  -- `log u ≥ -(ε/2) LL / t₀ = -ε/(2(1-ε))`
  have hlogu : -(ε / (2 * (1 - ε))) ≤ Real.log (Real.exp 1 * S / t₀) := by
    have : -(ε / 2) * LL N ≤ t₀ * Real.log (Real.exp 1 * S / t₀) := by
      simpa [LL] using hlog
    rw [ht₀] at this
    have h1e : 0 < 1 - ε := by linarith
    rw [show -(ε / (2 * (1 - ε))) = (-(ε / 2) * LL N) / ((1 - ε) * LL N) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hu' : Real.exp (-(ε / (2 * (1 - ε)))) ≤ Real.exp 1 * S / t₀ := by
    rw [← Real.exp_log hu]; exact Real.exp_le_exp.mpr hlogu
  have hexp : 1 - ε / (2 * (1 - ε)) ≤ Real.exp (-(ε / (2 * (1 - ε)))) := by
    linarith [Real.add_one_le_exp (-(ε / (2 * (1 - ε))))]
  have h3 : (1 - ε / (2 * (1 - ε))) * t₀ ≤ Real.exp 1 * S := by
    have := hexp.trans hu'
    rw [le_div_iff₀ ht₀pos] at this; linarith
  have h4 : (1 - ε / (2 * (1 - ε))) * t₀ = (1 - 3 / 2 * ε) * LL N := by
    have h1e : (1 - ε) ≠ 0 := by linarith
    rw [ht₀]; field_simp; ring
  have h5 : (1 - 2 * ε) * LL N ≤ Real.exp 1 * S := by
    rw [h4] at h3; nlinarith
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  calc (1 - 2 * ε) * Real.exp (-1) * LL N = Real.exp (-1) * ((1 - 2 * ε) * LL N) := by ring
    _ ≤ Real.exp (-1) * (Real.exp 1 * S) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = S := by rw [← mul_assoc, he, one_mul]

/-! ### A large divisor carrying a fair share of a local part (Lemma 5 of the source) -/

/-- Distinct exact prime power divisors are coprime. -/
private lemma ppf_coprime {n r r' : ℕ} (hr : r ∈ ppf n) (hr' : r' ∈ ppf n) (hne : r ≠ r') :
    Nat.Coprime r r' := by
  obtain ⟨p, hp, rfl⟩ := mem_ppf.mp hr
  obtain ⟨p', hp', rfl⟩ := mem_ppf.mp hr'
  have hpp' : p ≠ p' := by rintro rfl; exact hne rfl
  rw [Nat.mem_primeFactors] at hp hp'
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp.1 hp'.1).mpr hpp')

/-- `R(A; m) ≤ 1 + log N` for `A ⊆ [1, N]`. -/
private lemma rsq_le_log (A : Finset ℕ) (N m : ℕ) (hm : 0 < m)
    (hA : ∀ n ∈ A, 0 < n ∧ n ≤ N) : rsq A m ≤ 1 + Real.log N := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hinj : Set.InjOn (fun n => n / m) (loc A m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, loc, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    rw [← Nat.div_mul_cancel ha.2.1, ← Nat.div_mul_cancel hb.2.1, hab]
  have hmaps : ∀ n ∈ loc A m, n / m ∈ Finset.Icc 1 (N / m) := by
    intro n hn
    simp only [loc, Finset.mem_filter] at hn
    obtain ⟨j, hj⟩ := hn.2.1
    have hnpos := (hA n hn.1).1
    rw [Finset.mem_Icc, hj, Nat.mul_div_cancel_left j hm]
    constructor
    · rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hj; omega
      · exact h
    · rw [Nat.le_div_iff_mul_le hm]; have := (hA n hn.1).2; rw [hj] at this; linarith [mul_comm m j]
  have hterm : ∀ n ∈ loc A m, (m : ℝ) / n = 1 / ((n / m : ℕ) : ℝ) := by
    intro n hn
    simp only [loc, Finset.mem_filter] at hn
    obtain ⟨j, hj⟩ := hn.2.1
    have hnpos := (hA n hn.1).1
    have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
    rw [hj, Nat.mul_div_cancel_left j hm]
    push_cast
    field_simp
  calc rsq A m = ∑ n ∈ loc A m, (m : ℝ) / n := rfl
    _ = ∑ n ∈ loc A m, 1 / ((n / m : ℕ) : ℝ) := Finset.sum_congr rfl hterm
    _ = ∑ j ∈ (loc A m).image (fun n => n / m), 1 / (j : ℝ) :=
        (Finset.sum_image (f := fun j : ℕ => 1 / (j : ℝ)) hinj).symm
    _ ≤ ∑ j ∈ Finset.Icc 1 (N / m), 1 / (j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro j hj
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
          exact hmaps n hn) (fun _ _ _ => by positivity)
    _ = (harmonic (N / m) : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast
        exact Finset.sum_congr rfl fun j _ => by rw [one_div]
    _ ≤ 1 + Real.log (N / m : ℕ) := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log N := by
        rcases Nat.eq_zero_or_pos (N / m) with h | h
        · rw [h]; simp only [Nat.cast_zero, Real.log_zero]
          have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
          linarith
        · have : ((N / m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N m
          linarith [Real.log_le_log (by exact_mod_cast h) this]

/-- A sum over subsets of `P` of products is at most `∏_{r ∈ P} (1 + g r)`. -/
private lemma sum_subsets_le (𝒯 : Finset (Finset ℕ)) (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ r, 0 ≤ g r) (h𝒯 : ∀ T ∈ 𝒯, T ⊆ P) :
    ∑ T ∈ 𝒯, ∏ r ∈ T, g r ≤ ∏ r ∈ P, (1 + g r) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => Finset.mem_powerset.mpr (h𝒯 T hT))
    (fun _ _ _ => Finset.prod_nonneg fun r _ => hg r)

/-- The number of prime factors of a product of prime powers is at most the number of
factors. -/
private lemma card_primeFactors_prod_le (T : Finset ℕ) (hT : ∀ r ∈ T, IsPrimePow r) :
    (∏ r ∈ T, r).primeFactors.card ≤ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have haT := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ r ∈ T, IsPrimePow r := fun r hr => hT r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hprod0 : ∏ r ∈ T, r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (hT' r hr).ne_zero
    rw [Nat.primeFactors_mul haT.ne_zero hprod0]
    have h1 : a.primeFactors.card = 1 := by
      obtain ⟨p, k, hp, hk, rfl⟩ := haT
      rw [Nat.primeFactors_prime_pow hk.ne' hp.nat_prime]; simp
    calc (a.primeFactors ∪ (∏ r ∈ T, r).primeFactors).card
        ≤ a.primeFactors.card + (∏ r ∈ T, r).primeFactors.card := Finset.card_union_le _ _
      _ ≤ 1 + T.card := by rw [h1]; exact Nat.add_le_add_left (ih hT') 1
      _ = T.card + 1 := by ring

/-- Splitting `n = q · ∏(large parts) · ∏(small parts)` along its exact prime powers. -/
private lemma split_local (n q : ℕ) (y : ℝ) (hn : n ≠ 0) (hq : q ∈ ppf n) :
    n = q * (∏ r ∈ (ppf n).filter (fun r => r ≠ q ∧ y < r), r) *
        ∏ r ∈ (ppf n).filter (fun r => r ≠ q ∧ ¬ y < r), r ∧
      Nat.Coprime (q * ∏ r ∈ (ppf n).filter (fun r => r ≠ q ∧ y < r), r)
        (∏ r ∈ (ppf n).filter (fun r => r ≠ q ∧ ¬ y < r), r) := by
  classical
  constructor
  · have h1 := prod_ppf hn
    rw [← Finset.prod_filter_mul_prod_filter_not (ppf n) (fun r => r = q)] at h1
    have hq1 : (ppf n).filter (fun r => r = q) = {q} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro rfl; exact ⟨hq, rfl⟩
    rw [hq1, Finset.prod_singleton,
      ← Finset.prod_filter_mul_prod_filter_not ((ppf n).filter (fun r => ¬ r = q))
        (fun r => y < (r : ℝ)), Finset.filter_filter, Finset.filter_filter] at h1
    rw [mul_assoc]
    exact h1.symm
  · refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      exact ppf_coprime hq hr'.1 (Ne.symm hr'.2.1)
    · apply Nat.coprime_prod_left_iff.mpr
      intro r hr
      apply Nat.coprime_prod_right_iff.mpr
      intro r' hr'
      have h1 := Finset.mem_filter.mp hr
      have h2 := Finset.mem_filter.mp hr'
      exact ppf_coprime h1.1 h2.1 (fun h => h2.2.2 (h ▸ h1.2.2))

/-- An Euler product bound: `∏_{r ∈ P} (1 + c/r) ≤ exp (c ∑_{r ∈ P} 1/r)`. -/
private lemma prod_one_add_le_exp (P : Finset ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∏ r ∈ P, (1 + c / (r : ℝ)) ≤ Real.exp (c * ∑ r ∈ P, (1 : ℝ) / r) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => ?_)
  · have : 0 ≤ c / (r : ℝ) := div_nonneg hc (Nat.cast_nonneg r)
    linarith
  · rw [mul_one_div, add_comm]; exact Real.add_one_le_exp _

/-- Prime powers in `(y, N]` have reciprocal sum at most `4 log (2 log log N) + 3` when
`y = exp (log N / (2 log log N)^2)` is large. -/
private lemma sum_inv_PP_le : ∃ u₀ : ℝ, ∀ N : ℕ, ∀ y : ℝ, u₀ ≤ y → y ≤ N →
    ∑ r ∈ (Finset.Icc 1 N).filter (fun r : ℕ => IsPrimePow r ∧ y < (r : ℝ)), (1 : ℝ) / r ≤
      2 * (lln N - lln y) + 3 := by
  obtain ⟨u₀, hu₀, hmert⟩ := mertens_upper 1 one_pos le_rfl
  refine ⟨u₀, fun N y hy hyN => ?_⟩
  classical
  set P := (Finset.Icc 1 N).filter (fun r : ℕ => IsPrimePow r ∧ y < (r : ℝ))
  rw [← Finset.sum_filter_add_sum_filter_not P Nat.Prime]
  have hy0 : 0 ≤ y := le_trans (by linarith [Real.add_one_le_exp 2]) hy
  have h1 : ∑ r ∈ P.filter Nat.Prime, (1 : ℝ) / r ≤ primeRecip N - primeRecip y := by
    obtain ⟨hsum, -⟩ := primeRecip_sub_eq hyN
    rw [hsum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hr
      rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
      exact ⟨⟨(Nat.floor_lt hy0).mpr hr.1.2.2, hr.1.1.2⟩, hr.2⟩
    · intro _ _ _; positivity
  have h2 : ∑ r ∈ P.filter (fun r => ¬ Nat.Prime r), (1 : ℝ) / r ≤ 2 := by
    apply sum_inv_nonprime_le _ N
    intro r hr
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hr
    exact ⟨hr.1.2.1, hr.2, hr.1.1.2⟩
  have h3 := hmert y N hy hyN
  linarith

private lemma rsq_nonneg' (A : Finset ℕ) (m : ℕ) : 0 ≤ rsq A m :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The core of the source's Lemma 5, with its numerical conditions as hypotheses. -/
private lemma ld_core (N M q : ℕ) (A : Finset ℕ) (y L k S : ℝ) (hy1 : 1 < y) (hk : 1 ≤ k)
    (hMpos : 0 < M) (hA : ∀ n ∈ A, M ≤ n ∧ n ≤ N)
    (hω : ∀ n ∈ A, (n.primeFactors.card : ℝ) ≤ 2 * L) (hq : q ∈ ppA A)
    (hyL : y ^ (2 * L) = (N : ℝ) ^ (1 / (2 * L)))
    (hS : ∑ r ∈ (Finset.Icc 1 N).filter (fun r : ℕ => IsPrimePow r ∧ y < (r : ℝ)),
      (1 : ℝ) / r ≤ S)
    (hbig : (1 + Real.log N) * k ^ (-(L / 500)) * Real.exp (k * S) ≤ rsq A q / 2)
    (hsmall : 2 * Real.exp S ≤ L ^ 10) (hR0 : 0 < rsq A q) :
    ∃ d : ℕ, (M : ℝ) * (N : ℝ) ^ (-(1 / (2 * L))) < (q * d : ℕ) ∧
      (d.primeFactors.card : ℝ) ≤ L / 500 ∧ rsq A q ≤ L ^ 10 * rsq A (q * d) := by
  classical
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => lt_of_lt_of_le hMpos (hA n hn).1
  have h0 : ∀ n ∈ A, n ≠ 0 := fun n hn => (hpos n hn).ne'
  have hqpp : IsPrimePow q := by
    obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hq
    exact isPrimePow_of_mem_ppf hm
  have hq0 : 0 < q := hqpp.pos
  have hy0 : 0 < y := by linarith
  set P := (Finset.Icc 1 N).filter (fun r : ℕ => IsPrimePow r ∧ y < (r : ℝ)) with hP
  set big : ℕ → Finset ℕ := fun n => (ppf n).filter (fun r => r ≠ q ∧ y < r) with hbigdef
  set small : ℕ → Finset ℕ := fun n => (ppf n).filter (fun r => r ≠ q ∧ ¬ y < r) with hsmalldef
  set 𝒯 := (loc A q).image big with h𝒯
  have hlocmem : ∀ n ∈ loc A q, n ∈ A ∧ q ∈ ppf n := fun n hn =>
    (mem_loc_iff h0 hqpp).mp hn
  have hTP : ∀ T ∈ 𝒯, T ⊆ P := by
    intro T hT r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hT
    have hr' := Finset.mem_filter.mp hr
    obtain ⟨hnA, -⟩ := hlocmem n hn
    rw [hP, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨(isPrimePow_of_mem_ppf hr'.1).one_lt.le,
      (Nat.le_of_dvd (hpos n hnA) (dvd_of_mem_ppf hr'.1)).trans (hA n hnA).2⟩,
      isPrimePow_of_mem_ppf hr'.1, hr'.2.2⟩
  have hTpp : ∀ T ∈ 𝒯, ∀ r ∈ T, IsPrimePow r := fun T hT r hr =>
    (Finset.mem_filter.mp ((hP ▸ hTP T hT) hr)).2.1
  have hTpos : ∀ T ∈ 𝒯, ∀ r ∈ T, (0 : ℝ) < r := fun T hT r hr => by
    exact_mod_cast (hTpp T hT r hr).pos
  -- each fibre contributes at most `∏ 1/r · R(A; q d)`
  have hfibre : ∀ T ∈ 𝒯, ∑ n ∈ (loc A q).filter (fun n => big n = T), (q : ℝ) / n ≤
      (∏ r ∈ T, (1 : ℝ) / r) * rsq A (q * ∏ r ∈ T, r) := by
    intro T hT
    have hdpos : (0 : ℝ) < ∏ r ∈ T, (r : ℝ) := Finset.prod_pos (hTpos T hT)
    rw [rsq, Finset.mul_sum]
    calc ∑ n ∈ (loc A q).filter (fun n => big n = T), (q : ℝ) / n
        = ∑ n ∈ (loc A q).filter (fun n => big n = T),
            (∏ r ∈ T, (1 : ℝ) / r) * (((q * ∏ r ∈ T, r : ℕ) : ℝ) / n) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          push_cast
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
          field_simp
      _ ≤ ∑ n ∈ loc A (q * ∏ r ∈ T, r),
            (∏ r ∈ T, (1 : ℝ) / r) * (((q * ∏ r ∈ T, r : ℕ) : ℝ) / n) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            have hn' := Finset.mem_filter.mp hn
            obtain ⟨hnA, hqn⟩ := hlocmem n hn'.1
            obtain ⟨hsplit, hcop⟩ := split_local n q y (h0 n hnA) hqn
            have hbT : big n = T := hn'.2
            simp only [hbigdef] at hbT
            rw [hbT] at hsplit hcop
            refine Finset.mem_filter.mpr ⟨hnA, ⟨_, hsplit⟩, ?_⟩
            have hne : q * ∏ r ∈ T, r ≠ 0 := Nat.mul_ne_zero hq0.ne'
              (Finset.prod_ne_zero_iff.mpr fun r hr => (hTpp T hT r hr).ne_zero)
            rw [show n / (q * ∏ r ∈ T, r) =
                ∏ r ∈ (ppf n).filter (fun r => r ≠ q ∧ ¬ y < r), r by
              conv_lhs => rw [hsplit]
              exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hne)]
            exact hcop
          · intro n _ _; positivity
  have hR : rsq A q = ∑ T ∈ 𝒯, ∑ n ∈ (loc A q).filter (fun n => big n = T), (q : ℝ) / n := by
    rw [rsq]
    exact (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem big hn) _).symm
  have hle1 : rsq A q ≤ ∑ T ∈ 𝒯, (∏ r ∈ T, (1 : ℝ) / r) * rsq A (q * ∏ r ∈ T, r) := by
    rw [hR]; exact Finset.sum_le_sum hfibre
  rw [← Finset.sum_filter_add_sum_filter_not 𝒯 (fun T => (T.card : ℝ) ≤ L / 500)] at hle1
  have hprodnn : ∀ T ∈ 𝒯, 0 ≤ ∏ r ∈ T, (1 : ℝ) / r := fun T hT =>
    Finset.prod_nonneg fun r hr => le_of_lt (one_div_pos.mpr (hTpos T hT r hr))
  have hrsqle : ∀ T ∈ 𝒯, rsq A (q * ∏ r ∈ T, r) ≤ 1 + Real.log N := fun T hT =>
    rsq_le_log A N _ (Nat.mul_pos hq0 (Finset.prod_pos fun r hr => (hTpp T hT r hr).pos))
      (fun n hn => ⟨hpos n hn, (hA n hn).2⟩)
  have hlogN : 0 ≤ 1 + Real.log N := by
    have := Real.log_natCast_nonneg N; linarith
  have hk0 : 0 < k := by linarith
  -- the part with many prime powers
  have hbigpart : ∑ T ∈ 𝒯.filter (fun T => ¬ (T.card : ℝ) ≤ L / 500),
      (∏ r ∈ T, (1 : ℝ) / r) * rsq A (q * ∏ r ∈ T, r) ≤ rsq A q / 2 := by
    have hterm : ∀ T ∈ 𝒯.filter (fun T => ¬ (T.card : ℝ) ≤ L / 500),
        (∏ r ∈ T, (1 : ℝ) / r) ≤ k ^ (-(L / 500)) * ∏ r ∈ T, (k / (r : ℝ)) := by
      intro T hT
      have hT' := Finset.mem_filter.mp hT
      have hcard : L / 500 ≤ (T.card : ℝ) := le_of_lt (not_le.mp hT'.2)
      have hkpow : k ^ (-(T.card : ℝ)) ≤ k ^ (-(L / 500)) :=
        Real.rpow_le_rpow_of_exponent_le hk (by linarith)
      have heq : ∏ r ∈ T, (1 : ℝ) / r = k ^ (-(T.card : ℝ)) * ∏ r ∈ T, (k / (r : ℝ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, one_pow, Finset.prod_div_distrib,
          Finset.prod_const, Real.rpow_neg hk0.le, Real.rpow_natCast]
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right hkpow (Finset.prod_nonneg fun r hr =>
        div_nonneg hk0.le (Nat.cast_nonneg r))
    calc ∑ T ∈ 𝒯.filter (fun T => ¬ (T.card : ℝ) ≤ L / 500),
          (∏ r ∈ T, (1 : ℝ) / r) * rsq A (q * ∏ r ∈ T, r)
        ≤ ∑ T ∈ 𝒯.filter (fun T => ¬ (T.card : ℝ) ≤ L / 500),
          (k ^ (-(L / 500)) * ∏ r ∈ T, (k / (r : ℝ))) * (1 + Real.log N) := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hT𝒯 := (Finset.mem_filter.mp hT).1
          exact mul_le_mul (hterm T hT) (hrsqle T hT𝒯) (rsq_nonneg' A _)
            (by positivity)
      _ = (1 + Real.log N) * k ^ (-(L / 500)) *
          ∑ T ∈ 𝒯.filter (fun T => ¬ (T.card : ℝ) ≤ L / 500), ∏ r ∈ T, (k / (r : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => ?_; ring
      _ ≤ (1 + Real.log N) * k ^ (-(L / 500)) * ∏ r ∈ P, (1 + k / (r : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_subsets_le _ P (fun r => k / (r : ℝ)) (fun r => div_nonneg hk0.le
            (Nat.cast_nonneg r)) (fun T hT => hTP T (Finset.mem_filter.mp hT).1)
      _ ≤ (1 + Real.log N) * k ^ (-(L / 500)) * Real.exp (k * S) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (prod_one_add_le_exp P k hk0.le).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hk0.le))
      _ ≤ rsq A q / 2 := hbig
  by_cases hne : (𝒯.filter (fun T => (T.card : ℝ) ≤ L / 500)).Nonempty
  · obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image _
      (fun T => rsq A (q * ∏ r ∈ T, r)) hne
    have hT₀' := Finset.mem_filter.mp hT₀
    have hsmallpart : ∑ T ∈ 𝒯.filter (fun T => (T.card : ℝ) ≤ L / 500),
        (∏ r ∈ T, (1 : ℝ) / r) * rsq A (q * ∏ r ∈ T, r) ≤
          rsq A (q * ∏ r ∈ T₀, r) * Real.exp S := by
      calc ∑ T ∈ 𝒯.filter (fun T => (T.card : ℝ) ≤ L / 500),
            (∏ r ∈ T, (1 : ℝ) / r) * rsq A (q * ∏ r ∈ T, r)
          ≤ ∑ T ∈ 𝒯.filter (fun T => (T.card : ℝ) ≤ L / 500),
            (∏ r ∈ T, (1 : ℝ) / r) * rsq A (q * ∏ r ∈ T₀, r) :=
            Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hmax T hT)
              (hprodnn T (Finset.mem_filter.mp hT).1)
        _ = rsq A (q * ∏ r ∈ T₀, r) *
            ∑ T ∈ 𝒯.filter (fun T => (T.card : ℝ) ≤ L / 500), ∏ r ∈ T, (1 : ℝ) / r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => ?_; ring
        _ ≤ rsq A (q * ∏ r ∈ T₀, r) * ∏ r ∈ P, (1 + 1 / (r : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (rsq_nonneg' A _)
            exact sum_subsets_le _ P (fun r => 1 / (r : ℝ)) (fun r => by positivity)
              (fun T hT => hTP T (Finset.mem_filter.mp hT).1)
        _ ≤ rsq A (q * ∏ r ∈ T₀, r) * Real.exp S := by
            apply mul_le_mul_of_nonneg_left _ (rsq_nonneg' A _)
            refine (prod_one_add_le_exp P 1 zero_le_one).trans (Real.exp_le_exp.mpr ?_)
            rw [one_mul]; exact hS
    refine ⟨∏ r ∈ T₀, r, ?_, ?_, ?_⟩
    · -- the size of `q d`
      obtain ⟨n, hn, hnT⟩ := Finset.mem_image.mp hT₀'.1
      obtain ⟨hnA, hqn⟩ := hlocmem n hn
      obtain ⟨hsplit, -⟩ := split_local n q y (h0 n hnA) hqn
      simp only [hbigdef] at hnT
      rw [hnT] at hsplit
      set sm := ∏ r ∈ (ppf n).filter (fun r => r ≠ q ∧ ¬ y < r), r with hsm
      have hsmall_le : (sm : ℝ) ≤ y ^ ((ppf n).filter (fun r => r ≠ q ∧ ¬ y < r)).card := by
        rw [hsm]; push_cast
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun r _ => Nat.cast_nonneg r)
          (fun r hr => le_of_not_gt (Finset.mem_filter.mp hr).2.2)
      have hcard : ((ppf n).filter (fun r => r ≠ q ∧ ¬ y < r)).card + 1 ≤ (ppf n).card := by
        have hsub : (ppf n).filter (fun r => r ≠ q ∧ ¬ y < r) ⊆ (ppf n).erase q := by
          intro r hr
          have := Finset.mem_filter.mp hr
          exact Finset.mem_erase.mpr ⟨this.2.1, this.1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hqn] at this
        have : 1 ≤ (ppf n).card := Finset.card_pos.mpr ⟨q, hqn⟩
        omega
      have hy1' : 1 ≤ y := hy1.le
      have hpowle : y ^ (((ppf n).filter (fun r => r ≠ q ∧ ¬ y < r)).card + 1) ≤
          (N : ℝ) ^ (1 / (2 * L)) := by
        calc y ^ (((ppf n).filter (fun r => r ≠ q ∧ ¬ y < r)).card + 1)
            ≤ y ^ (ppf n).card := pow_le_pow_right₀ hy1' hcard
          _ = y ^ ((ppf n).card : ℝ) := (Real.rpow_natCast y _).symm
          _ ≤ y ^ (2 * L) := by
              apply Real.rpow_le_rpow_of_exponent_le hy1'
              rw [card_ppf]; exact hω n hnA
          _ = _ := hyL
      have hsm_lt : (sm : ℝ) < (N : ℝ) ^ (1 / (2 * L)) := by
        have hsm0 : (0 : ℝ) < sm := by
          rw [hsm]; push_cast
          exact Finset.prod_pos fun r hr => by
            exact_mod_cast (isPrimePow_of_mem_ppf (Finset.mem_filter.mp hr).1).pos
        calc (sm : ℝ) < sm * y := by nlinarith
          _ ≤ y ^ ((ppf n).filter (fun r => r ≠ q ∧ ¬ y < r)).card * y :=
              mul_le_mul_of_nonneg_right hsmall_le hy0.le
          _ = y ^ (((ppf n).filter (fun r => r ≠ q ∧ ¬ y < r)).card + 1) := (pow_succ _ _).symm
          _ ≤ _ := hpowle
      have hnM : (M : ℝ) ≤ n := by exact_mod_cast (hA n hnA).1
      have hnR : (n : ℝ) = ((q * ∏ r ∈ T₀, r : ℕ) : ℝ) * sm := by
        rw [← Nat.cast_mul, ← hsplit]
      have hNpos : (0 : ℝ) < (N : ℝ) ^ (1 / (2 * L)) := by
        have : (0 : ℝ) < N := by
          have := (hA n hnA).2; have := hpos n hnA
          exact_mod_cast (show 0 < N by omega)
        exact Real.rpow_pos_of_pos this _
      have hqd0 : (0 : ℝ) ≤ ((q * ∏ r ∈ T₀, r : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_lt_iff₀ hNpos]
      calc (M : ℝ) ≤ n := hnM
        _ = ((q * ∏ r ∈ T₀, r : ℕ) : ℝ) * sm := hnR
        _ < ((q * ∏ r ∈ T₀, r : ℕ) : ℝ) * (N : ℝ) ^ (1 / (2 * L)) := by
            apply mul_lt_mul_of_pos_left hsm_lt
            have : 0 < q * ∏ r ∈ T₀, r := Nat.mul_pos hq0
              (Finset.prod_pos fun r hr => (hTpp T₀ hT₀'.1 r hr).pos)
            exact_mod_cast this
    · have := card_primeFactors_prod_le T₀ (hTpp T₀ hT₀'.1)
      calc ((∏ r ∈ T₀, r).primeFactors.card : ℝ) ≤ T₀.card := by exact_mod_cast this
        _ ≤ L / 500 := hT₀'.2
    · have h1 : rsq A q / 2 ≤ rsq A (q * ∏ r ∈ T₀, r) * Real.exp S := by linarith
      have hrsq0 := rsq_nonneg' A (q * ∏ r ∈ T₀, r)
      nlinarith [Real.exp_pos S]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hle1
    linarith

/-- Lemma 5 of the source: a large local part has a large divisor `q d` carrying a fair share
of it. -/
private lemma large_divisor : ∀ᶠ N : ℕ in Filter.atTop, ∀ (M : ℕ) (A : Finset ℕ),
    Real.sqrt N ≤ M → (∀ n ∈ A, M ≤ n ∧ n ≤ N) →
    (∀ n ∈ A, (n.primeFactors.card : ℝ) ≤ 2 * LL N) →
    ∀ q ∈ ppA A, Real.log N ^ (-(1 / 2 : ℝ)) ≤ rsq A q →
      ∃ d : ℕ, (M : ℝ) * (N : ℝ) ^ (-(1 / (2 * LL N))) < (q * d : ℕ) ∧
        (d.primeFactors.card : ℝ) ≤ LL N / 500 ∧
        rsq A q ≤ LL N ^ 10 * rsq A (q * d) := by
  obtain ⟨u₀, hPP⟩ := sum_inv_PP_le
  set K : ℝ := Real.exp 1000 with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set c₀ : ℝ := K * (2 * Real.log 4 + 3) + Real.log 4 with hc₀
  have hLLt : Filter.Tendsto (fun N : ℕ => LL N) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hlogo := (Real.isLittleO_log_id_atTop.comp_tendsto hLLt).bound
    (show (0 : ℝ) < 1 / (16 * K) by positivity)
  filter_upwards [hlogo, LL_large (4 * c₀ + 24 * |Real.log u₀| + 3),
    Filter.eventually_ge_atTop 2] with N hN hL hN2
  intro M A hM hA hω q hq hR
  simp only [Function.comp, Real.norm_eq_abs, id] at hN
  set L := LL N with hLdef
  have hc₀pos : 0 < c₀ := by positivity
  have hL3 : 3 ≤ L := by have := abs_nonneg (Real.log u₀); linarith
  have hL0 : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlogL0, abs_of_pos hL0] at hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le (Real.sqrt_pos.mpr hN0) hM
    exact_mod_cast this
  set ℓ := Real.log N with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hℓL : ℓ = Real.exp L := by rw [hLdef, LL, ← hℓ, Real.exp_log hℓ0]
  set y : ℝ := (N : ℝ) ^ (1 / (4 * L ^ 2)) with hy
  have hexp_pos : 0 < 1 / (4 * L ^ 2) := by positivity
  have hy1 : 1 < y := Real.one_lt_rpow (by linarith) hexp_pos
  have hy0 : 0 < y := by linarith
  have hyN : y ≤ N := by
    calc y ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          rw [div_le_one (by positivity)]; nlinarith)
      _ = N := Real.rpow_one _
  have hyL : y ^ (2 * L) = (N : ℝ) ^ (1 / (2 * L)) := by
    rw [hy, ← Real.rpow_mul hN0.le]; congr 1; field_simp; ring
  have hlogy : Real.log y = ℓ / (4 * L ^ 2) := by
    rw [hy, Real.log_rpow hN0]; ring
  have hlogy_ge : L / 24 ≤ Real.log y := by
    rw [hlogy, hℓL, le_div_iff₀ (by positivity)]
    have := Real.pow_div_factorial_le_exp (x := L) hL0.le 3
    norm_num [Nat.factorial] at this
    nlinarith
  have hu : u₀ ≤ y := by
    rcases le_or_gt u₀ 1 with h | h
    · linarith
    · rw [← Real.exp_log (by linarith : (0 : ℝ) < u₀), ← Real.exp_log hy0]
      apply Real.exp_le_exp.mpr
      have := le_abs_self (Real.log u₀)
      linarith
  have hS := hPP N y hu hyN
  have hlln : lln N - lln y = Real.log 4 + 2 * Real.log L := by
    unfold lln
    rw [← hℓ, hlogy, Real.log_div hℓ0.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  set S : ℝ := 2 * (lln N - lln y) + 3 with hSdef
  have hSval : S = 2 * Real.log 4 + 4 * Real.log L + 3 := by rw [hSdef, hlln]; ring
  have he3 : Real.exp 3 ≤ 21 := by
    have h1 := Real.exp_one_lt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    rw [h3]; norm_num at h4; linarith
  have hexpS : Real.exp S = 16 * Real.exp 3 * L ^ 4 := by
    rw [hSval, Real.exp_add, Real.exp_add,
      show 2 * Real.log 4 = Real.log 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
      Real.exp_log (by norm_num),
      show 4 * Real.log L = Real.log (L ^ 4) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
    ring
  have hsmall : 2 * Real.exp S ≤ L ^ 10 := by
    rw [hexpS]
    have hL6 : 729 ≤ L ^ 6 := by
      have : (3 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL3 6
      norm_num at this; linarith
    have hL4 : 0 < L ^ 4 := by positivity
    have e : L ^ 10 = L ^ 6 * L ^ 4 := by ring
    rw [e]; nlinarith
  have hR0 : 0 < rsq A q := lt_of_lt_of_le (Real.rpow_pos_of_pos hℓ0 _) hR
  have hRexp : Real.exp (-(L / 2)) ≤ rsq A q := by
    refine le_trans (le_of_eq ?_) hR
    rw [hℓL, ← Real.exp_mul]; congr 1; ring
  have hKpow : K ^ (-(L / 500)) = Real.exp (-(2 * L)) := by
    rw [hK, ← Real.exp_mul]; congr 1; ring
  have hKS : K * S ≤ K * (2 * Real.log 4 + 3) + L / 4 := by
    rw [hSval]
    have h4 : K * (4 * Real.log L) ≤ L / 4 := by
      have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ 4 * K by positivity)
      calc K * (4 * Real.log L) = 4 * K * Real.log L := by ring
        _ ≤ 4 * K * (1 / (16 * K) * L) := h
        _ = L / 4 := by field_simp; ring
    nlinarith
  have h1ℓ : 1 + ℓ ≤ 2 * Real.exp L := by
    have : 1 ≤ ℓ := by rw [hℓL]; exact Real.one_le_exp hL0.le
    rw [← hℓL]; linarith
  have hc₀L : c₀ ≤ L / 4 := by have := abs_nonneg (Real.log u₀); linarith
  have hbig : (1 + ℓ) * K ^ (-(L / 500)) * Real.exp (K * S) ≤ rsq A q / 2 := by
    rw [hKpow]
    calc (1 + ℓ) * Real.exp (-(2 * L)) * Real.exp (K * S)
        ≤ (2 * Real.exp L) * Real.exp (-(2 * L)) *
            Real.exp (K * (2 * Real.log 4 + 3) + L / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1ℓ (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr hKS) (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (-(L / 2) - Real.log 4 + (c₀ - L / 4)) := by
          rw [show (2 * Real.exp L) * Real.exp (-(2 * L)) *
              Real.exp (K * (2 * Real.log 4 + 3) + L / 4) = 2 * (Real.exp L *
              Real.exp (-(2 * L)) * Real.exp (K * (2 * Real.log 4 + 3) + L / 4)) by ring,
            ← Real.exp_add, ← Real.exp_add]
          congr 2; rw [hc₀]; ring
      _ ≤ 2 * Real.exp (-(L / 2) - Real.log 4) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = Real.exp (-(L / 2)) / 2 := by
          rw [Real.exp_sub, Real.exp_log (by norm_num)]; ring
      _ ≤ rsq A q / 2 := by linarith
  exact ld_core N M q A y L K S hy1 hK1 hMpos hA hω hq hyL hS hbig hsmall hR0

/-! ### The dichotomy (Proposition 3 of the source) -/

/-- Exact prime powers of a coprime cofactor are exact prime powers of the number. -/
private lemma ppf_of_cofactor {n e r : ℕ} (hn : n ≠ 0) (he : e ∣ n)
    (hcop : Nat.Coprime e (n / e)) (hr : r ∈ ppf (n / e)) : r ∈ ppf n := by
  have hrpp := isPrimePow_of_mem_ppf hr
  have hrm := dvd_of_mem_ppf hr
  have hrc := coprime_of_mem_ppf hr
  refine mem_ppf_of hn hrpp (hrm.trans (Nat.div_dvd_of_dvd he)) ?_
  have h1 : n / r = e * ((n / e) / r) := by
    conv_lhs => rw [← Nat.mul_div_cancel' he]
    exact Nat.mul_div_assoc e hrm
  rw [h1]
  exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hrm hcop).symm hrc

/-- The reciprocal sum of the cofactors `n / e`. -/
private lemma rs_image_div (B : Finset ℕ) (e : ℕ) (he : 0 < e)
    (hB : ∀ n ∈ B, e ∣ n ∧ 0 < n) : rs (B.image (· / e)) = ∑ n ∈ B, (e : ℝ) / n := by
  have hinj : Set.InjOn (· / e) (B : Set ℕ) := by
    intro a ha b hb hab
    simp only at hab
    rw [← Nat.div_mul_cancel (hB a ha).1, ← Nat.div_mul_cancel (hB b hb).1, hab]
  rw [rs, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨⟨j, hj⟩, hn0⟩ := hB n hn
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
  rw [hj, Nat.mul_div_cancel_left j he]
  push_cast
  field_simp

open Classical in
/-- The point of an interval attached to a prime power with a large local part. -/
private lemma interval_point (N M w : ℕ) (c : ℤ) (A : Finset ℕ) (q : ℕ) (η : ℝ)
    (hMpos : 0 < M) (hA : ∀ n ∈ A, M ≤ n ∧ n ≤ N)
    (hω : ∀ n ∈ A, 99 / 100 * LL N ≤ n.primeFactors.card ∧
      (n.primeFactors.card : ℝ) ≤ 2 * LL N)
    (hsqrt : Real.sqrt N ≤ M)
    (hwM : (2 * w + 1 : ℝ) ≤ M * (N : ℝ) ^ (-(1 / (2 * LL N))))
    (hLD : ∀ (M : ℕ) (A : Finset ℕ), Real.sqrt N ≤ M → (∀ n ∈ A, M ≤ n ∧ n ≤ N) →
      (∀ n ∈ A, (n.primeFactors.card : ℝ) ≤ 2 * LL N) →
      ∀ q ∈ ppA A, Real.log N ^ (-(1 / 2 : ℝ)) ≤ rsq A q →
        ∃ d : ℕ, (M : ℝ) * (N : ℝ) ^ (-(1 / (2 * LL N))) < (q * d : ℕ) ∧
          (d.primeFactors.card : ℝ) ≤ LL N / 500 ∧ rsq A q ≤ LL N ^ 10 * rsq A (q * d))
    (hPL : ∀ A : Finset ℕ, (∀ n ∈ A, 0 < n) → Real.log N ^ (-((2 / 99 : ℝ) / 2)) ≤ rs A →
      (∀ n ∈ A, (1 - 2 / 99) * LL N ≤ n.primeFactors.card ∧
        (n.primeFactors.card : ℝ) ≤ 2 * LL N) →
      (1 - 2 * (2 / 99)) * Real.exp (-1) * LL N ≤ ∑ q ∈ ppA A, (1 : ℝ) / q)
    (hq : q ∈ ppA A) (hE : η < rsq (A.filter fun n => hits n c w) q) (hη0 : 0 ≤ η)
    (hηhalf : Real.log N ^ (-(1 / 2 : ℝ)) ≤ η)
    (hη99 : Real.log N ^ (-((2 / 99 : ℝ) / 2)) ≤ η / LL N ^ 10)
    (hω7 : (1 - 2 / 99) * LL N ≤ 99 / 100 * LL N - 1 - LL N / 500) (hL : 0 < LL N) :
    ∃ x : ℤ, c - w ≤ x ∧ x ≤ c + w ∧ (q : ℤ) ∣ x ∧
      (1 - 2 * (2 / 99)) * Real.exp (-1) * LL N ≤
        ∑ r ∈ (ppA A).filter (fun r : ℕ => (r : ℤ) ∣ x), (1 : ℝ) / r := by
  set AI := A.filter fun n => hits n c w with hAI
  have hAIA : AI ⊆ A := Finset.filter_subset _ _
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => lt_of_lt_of_le hMpos (hA n hn).1
  have h0 : ∀ n ∈ A, n ≠ 0 := fun n hn => (hpos n hn).ne'
  have h0I : ∀ n ∈ AI, n ≠ 0 := fun n hn => h0 n (hAIA hn)
  have hqpp : IsPrimePow q := by
    obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hq
    exact isPrimePow_of_mem_ppf hm
  have hqI : q ∈ ppA AI := by
    have hne : (loc AI q).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h
      rw [rsq, h, Finset.sum_empty] at hE; linarith
    obtain ⟨n, hn⟩ := hne
    obtain ⟨hnI, hqn⟩ := (mem_loc_iff h0I hqpp).mp hn
    exact Finset.mem_biUnion.mpr ⟨n, hnI, hqn⟩
  obtain ⟨d, hd1, hd2, hd3⟩ := hLD M AI hsqrt (fun n hn => hA n (hAIA hn))
    (fun n hn => (hω n (hAIA hn)).2) q hqI (hηhalf.trans hE.le)
  set e := q * d with he
  have hL10 : 0 < LL N ^ 10 := by positivity
  have hRe : η / LL N ^ 10 < rsq AI e := by
    rw [div_lt_iff₀ hL10]; nlinarith
  have he2w : 2 * w < e := by
    have h1 : (2 * w + 1 : ℝ) < e := lt_of_le_of_lt hwM hd1
    have h2 : 2 * w + 1 < e := by exact_mod_cast h1
    omega
  have he0 : 0 < e := by omega
  have hne : (loc AI e).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [rsq, h, Finset.sum_empty] at hRe
    have : 0 ≤ η / LL N ^ 10 := div_nonneg hη0 hL10.le
    linarith
  obtain ⟨n₀, hn₀⟩ := hne
  have hn₀' := Finset.mem_filter.mp hn₀
  obtain ⟨x, hx1, hx2, hx3⟩ := (Finset.mem_filter.mp hn₀'.1).2
  have hex : (e : ℤ) ∣ x := (Int.natCast_dvd_natCast.mpr hn₀'.2.1).trans hx3
  have huniq : ∀ x' : ℤ, c - w ≤ x' → x' ≤ c + w → (e : ℤ) ∣ x' → x' = x := by
    intro x' h1 h2 h3
    have h4 : (e : ℤ) ∣ x' - x := dvd_sub h3 hex
    have h5 : |x' - x| < e := by rw [abs_lt]; constructor <;> omega
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h4 h5)
  have hdivx : ∀ n ∈ loc AI e, (n : ℤ) ∣ x := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨x', h1, h2, h3⟩ := (Finset.mem_filter.mp hn'.1).2
    have := huniq x' h1 h2 ((Int.natCast_dvd_natCast.mpr hn'.2.1).trans h3)
    rw [← this]; exact h3
  refine ⟨x, hx1, hx2, (Int.natCast_dvd_natCast.mpr (dvd_mul_right q d)).trans hex, ?_⟩
  set B := (loc AI e).image (· / e) with hB
  have hlocAI : ∀ n ∈ loc AI e, e ∣ n ∧ 0 < n := fun n hn =>
    ⟨(Finset.mem_filter.mp hn).2.1, Nat.pos_of_ne_zero (h0I n (Finset.mem_filter.mp hn).1)⟩
  have hrsB : rs B = rsq AI e := rs_image_div _ e he0 hlocAI
  have hBpos : ∀ m ∈ B, 0 < m := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨⟨j, hj⟩, hn0⟩ := hlocAI n hn
    rw [hj, Nat.mul_div_cancel_left j he0]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hj; omega
    · exact h
  have hBω : ∀ m ∈ B, (1 - 2 / 99) * LL N ≤ m.primeFactors.card ∧
      (m.primeFactors.card : ℝ) ≤ 2 * LL N := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn' := Finset.mem_filter.mp hn
    have hnA := hAIA hn'.1
    obtain ⟨hω1, hω2⟩ := hω n hnA
    have hen := hn'.2.1
    have hn0 := h0 n hnA
    have hm0 : n / e ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hen) he0).ne'
    have hsplit : n = e * (n / e) := (Nat.mul_div_cancel' hen).symm
    have hsub : (n / e).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono (Nat.div_dvd_of_dvd hen) hn0
    have hupper : ((n / e).primeFactors.card : ℝ) ≤ n.primeFactors.card := by
      exact_mod_cast Finset.card_le_card hsub
    have hlower : n.primeFactors.card ≤ e.primeFactors.card + (n / e).primeFactors.card := by
      conv_lhs => rw [hsplit]
      rw [Nat.primeFactors_mul he0.ne' hm0]
      exact Finset.card_union_le _ _
    have hd0 : d ≠ 0 := by rintro rfl; rw [he, mul_zero] at he0; omega
    have he_card : e.primeFactors.card ≤ 1 + d.primeFactors.card := by
      rw [he, Nat.primeFactors_mul hqpp.ne_zero hd0]
      have hq1 : q.primeFactors.card = 1 := by
        obtain ⟨p, k, hp, hk, hpk⟩ := hqpp
        rw [← hpk, Nat.primeFactors_prime_pow hk.ne' hp.nat_prime]; simp
      calc (q.primeFactors ∪ d.primeFactors).card
          ≤ q.primeFactors.card + d.primeFactors.card := Finset.card_union_le _ _
        _ = 1 + d.primeFactors.card := by rw [hq1]
    have h1 : (n.primeFactors.card : ℝ) ≤ e.primeFactors.card + (n / e).primeFactors.card := by
      exact_mod_cast hlower
    have h2 : (e.primeFactors.card : ℝ) ≤ 1 + d.primeFactors.card := by exact_mod_cast he_card
    constructor <;> linarith
  have hBrs : Real.log N ^ (-((2 / 99 : ℝ) / 2)) ≤ rs B := by rw [hrsB]; linarith
  refine (hPL B hBpos hBrs hBω).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨m, hm, hrm⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn' := Finset.mem_filter.mp hn
    have hnA := hAIA hn'.1
    have hrn : r ∈ ppf n := ppf_of_cofactor (h0 n hnA) hn'.2.1 hn'.2.2 hrm
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_biUnion.mpr ⟨n, hnA, hrn⟩,
      (Int.natCast_dvd_natCast.mpr (dvd_of_mem_ppf hrn)).trans (hdivx n hn)⟩
  · intro _ _ _; positivity

/-! ### A divisor bound -/

/-- `t ≤ 2^t` for `t ≥ 1`. -/
private lemma le_two_rpow {t : ℝ} (ht : 1 ≤ t) : t ≤ (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hl : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : 0 ≤ Real.log 2 * t := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : t / 2 ≤ Real.log 2 * t := by nlinarith
  have h3 : (t / 2) ^ 2 ≤ (Real.log 2 * t) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  nlinarith [sq_nonneg (t - 2)]

/-- Pointwise: `a + 1 ≤ (L + 1) p^(a/L)` for primes `p` and `L ≥ 1`. -/
private lemma succ_le_rpow_mul (a p : ℕ) (hp : 2 ≤ p) (L : ℝ) (hL : 1 ≤ L) :
    (a + 1 : ℝ) ≤ (L + 1) * (p : ℝ) ^ ((a : ℝ) / L) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hL0 : 0 < L := by linarith
  have hpow1 : 1 ≤ (p : ℝ) ^ ((a : ℝ) / L) :=
    Real.one_le_rpow (by linarith) (by positivity)
  rcases le_or_gt (a : ℝ) L with h | h
  · nlinarith
  · set t := (a : ℝ) / L with ht
    have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hL0]; linarith
    have ha : (a : ℝ) = t * L := by rw [ht]; field_simp
    have h2 : (2 : ℝ) ^ t ≤ (p : ℝ) ^ t := Real.rpow_le_rpow (by norm_num) hp' (by linarith)
    have h3 := le_two_rpow ht1
    rw [ha]
    nlinarith

/-- Pointwise: `a + 1 ≤ p^(a/L)` for primes `p ≥ 2^L`. -/
private lemma succ_le_rpow_large (a p : ℕ) (L : ℝ) (hL : 1 ≤ L) (hp : (2 : ℝ) ^ L ≤ p) :
    (a + 1 : ℝ) ≤ (p : ℝ) ^ ((a : ℝ) / L) := by
  have hL0 : 0 < L := by linarith
  have h1 : (a + 1 : ℝ) ≤ (2 : ℝ) ^ a := by
    have := Nat.lt_two_pow_self (n := a)
    have : a + 1 ≤ 2 ^ a := this
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ a = ((2 : ℝ) ^ L) ^ ((a : ℝ) / L) := by
    rw [← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hL0.ne', Real.rpow_natCast]
  rw [h2] at h1
  exact h1.trans (Real.rpow_le_rpow (by positivity) hp (by positivity))

/-- `τ(m) ≤ (L + 1)^(2^L + 1) m^(1/L)` for `L ≥ 1`. -/
private lemma card_divisors_le (m : ℕ) (hm : m ≠ 0) (L : ℝ) (hL : 1 ≤ L) :
    (m.divisors.card : ℝ) ≤ Real.exp (((2 : ℝ) ^ L + 1) * Real.log (L + 1)) *
      (m : ℝ) ^ (1 / L) := by
  classical
  have hL0 : 0 < L := by linarith
  set P := m.primeFactors
  set c : ℕ → ℝ := fun p => if (p : ℝ) < (2 : ℝ) ^ L then L + 1 else 1 with hc
  have hpt : ∀ p ∈ P, ((m.factorization p + 1 : ℕ) : ℝ) ≤
      c p * (p : ℝ) ^ ((m.factorization p : ℝ) / L) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    push_cast
    simp only [hc]
    split_ifs with h
    · exact succ_le_rpow_mul _ p hpp.two_le L hL
    · rw [one_mul]; exact succ_le_rpow_large _ p L hL (not_lt.mp h)
  rw [Nat.card_divisors hm]
  push_cast
  have hprod : ∏ p ∈ P, ((m.factorization p : ℝ) + 1) ≤
      ∏ p ∈ P, (c p * (p : ℝ) ^ ((m.factorization p : ℝ) / L)) :=
    Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => by
      have := hpt p hp; push_cast at this; exact this)
  refine hprod.trans ?_
  rw [Finset.prod_mul_distrib]
  have hmpow : ∏ p ∈ P, (p : ℝ) ^ ((m.factorization p : ℝ) / L) = (m : ℝ) ^ (1 / L) := by
    have h1 : ∀ p ∈ P, (p : ℝ) ^ ((m.factorization p : ℝ) / L) =
        ((p : ℝ) ^ m.factorization p) ^ (1 / L) := by
      intro p _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; ring_nf
    rw [Finset.prod_congr rfl h1, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm]
    push_cast
    rfl
  rw [hmpow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  -- the constant factor
  have hc1 : ∀ p, 1 ≤ c p := fun p => by simp only [hc]; split_ifs <;> linarith
  have hsmall : ∏ p ∈ P, c p = (L + 1) ^ (P.filter fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ L).card := by
    rw [hc, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hsmall]
  have hcard : ((P.filter fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ L).card : ℝ) ≤ (2 : ℝ) ^ L + 1 := by
    have hsub : P.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ L) ⊆ Finset.range ⌈(2 : ℝ) ^ L⌉₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      exact Nat.lt_ceil.mpr hp.2
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have h2 : (⌈(2 : ℝ) ^ L⌉₊ : ℝ) ≤ (2 : ℝ) ^ L + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    exact (by exact_mod_cast this : _ ≤ (⌈(2 : ℝ) ^ L⌉₊ : ℝ)).trans h2
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  nlinarith

/-- `e^a · (2 e^b) = e^(a + log 2 + b)`. -/
private lemma exp_two_exp (a b : ℝ) :
    Real.exp a * (2 * Real.exp b) = Real.exp (a + Real.log 2 + b) := by
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]; ring

/-- The numerical facts used in the dichotomy at scale `N`. -/
private lemma dich_numerics : ∀ᶠ N : ℕ in Filter.atTop,
    2 ≤ N ∧ 300 ≤ LL N ∧
    Real.log N ^ (-(1 / 2 : ℝ)) ≤ 1 / (2 * Real.log N ^ (1 / 100 : ℝ)) ∧
    Real.log N ^ (-((2 / 99 : ℝ) / 2)) ≤ 1 / (2 * Real.log N ^ (1 / 100 : ℝ)) / LL N ^ 10 ∧
    (1 - 2 / 99) * LL N ≤ 99 / 100 * LL N - 1 - LL N / 500 ∧
    1 / Real.log N + 1006 / 1000 * LL N * (1 / (2 * Real.log N ^ (1 / 100 : ℝ))) ≤
      Real.log N ^ (-(1 / 101 : ℝ)) / 12 ∧
    Real.exp (((2 : ℝ) ^ LL N + 1) * Real.log (LL N + 1)) * ((N : ℝ) ^ 2) ^ (1 / LL N) *
      (4 * Real.log N ^ (1 / 101 : ℝ)) < (N : ℝ) ^ (5 / LL N) := by
  have hLLt : Filter.Tendsto (fun N : ℕ => LL N) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hlogo := (Real.isLittleO_log_id_atTop.comp_tendsto hLLt).bound
    (show (0 : ℝ) < 1 / 300000 by norm_num)
  filter_upwards [hlogo, LL_large 400000, Filter.eventually_ge_atTop 2] with N hN hL hN2
  simp only [Function.comp, Real.norm_eq_abs, id] at hN
  set L := LL N with hLdef
  have hL0 : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlogL0, abs_of_pos hL0] at hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  set ℓ := Real.log N with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hℓL : ℓ = Real.exp L := by rw [hLdef, LL, ← hℓ, Real.exp_log hℓ0]
  have hpow : ∀ a : ℝ, ℓ ^ a = Real.exp (a * L) := by
    intro a; rw [hℓL, ← Real.exp_mul]; ring_nf
  have hNpow : ∀ a : ℝ, (N : ℝ) ^ a = Real.exp (a * ℓ) := by
    intro a; rw [Real.rpow_def_of_pos hN0, ← hℓ]; ring_nf
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLexp : L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have he27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexpn : ∀ n : ℕ, (2.7 : ℝ) ^ n ≤ Real.exp n := by
    intro n
    rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he27.le n
  refine ⟨hN2, by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [hpow, hpow, le_div_iff₀ (by positivity), exp_two_exp, Real.exp_le_one_iff]
    linarith
  · have h10 : L ^ 10 = Real.exp (10 * Real.log L) := by
      rw [show (10 : ℝ) * Real.log L = (10 : ℕ) * Real.log L by norm_num, Real.exp_nat_mul,
        ← hLexp]
    rw [hpow, hpow, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), h10]
    calc Real.exp (-((2 / 99 : ℝ) / 2) * L) * Real.exp (10 * Real.log L) *
          (2 * Real.exp (1 / 100 * L))
        = Real.exp (-((2 / 99 : ℝ) / 2) * L + 10 * Real.log L + Real.log 2 + 1 / 100 * L) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add,
            Real.exp_log (show (0 : ℝ) < 2 by norm_num)]; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  · have h1 : 1 / ℓ ≤ ℓ ^ (-(1 / 101 : ℝ)) / 24 := by
      rw [hpow, hℓL, div_le_div_iff₀ (Real.exp_pos _) (by norm_num), one_mul]
      have h24 : Real.log 24 < 4 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have := hexpn 4; push_cast at this; linarith
      calc (24 : ℝ) = Real.exp (Real.log 24) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (-(1 / 101 : ℝ) * L) * Real.exp L := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : 1006 / 1000 * L * (1 / (2 * ℓ ^ (1 / 100 : ℝ))) ≤
        ℓ ^ (-(1 / 101 : ℝ)) / 24 := by
      rw [hpow, hpow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [show 1006 / 1000 * L * 24 = Real.exp (Real.log (1006 / 1000 * 24) + Real.log L) by
        rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 1006 / 1000 * 24 by norm_num), ← hLexp]
        ring]
      have hc : Real.log (1006 / 1000 * 24) < 4 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have := hexpn 4; push_cast at this; linarith
      calc Real.exp (Real.log (1006 / 1000 * 24) + Real.log L)
          ≤ Real.exp (-(1 / 101 : ℝ) * L + Real.log 2 + 1 / 100 * L) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-(1 / 101 : ℝ) * L) * (2 * Real.exp (1 / 100 * L)) :=
            (exp_two_exp _ _).symm
    linarith
  · rw [hpow, hNpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, hNpow]
    push_cast
    rw [show 4 * Real.exp (1 / 101 * L) = Real.exp (Real.log 4 + 1 / 101 * L) by
        rw [Real.exp_add, Real.exp_log (by norm_num)], ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    -- `(2^L + 1) log (L + 1) + log 4 + L/101 < 3 ℓ / L`
    have h2L : (2 : ℝ) ^ L = Real.exp (L * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    have h2L1 : 1 ≤ (2 : ℝ) ^ L := Real.one_le_rpow (by norm_num) hL0.le
    have hlogL1 : Real.log (L + 1) ≤ L := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 1 by linarith); linarith
    have hlogL1' : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
    have hA : ((2 : ℝ) ^ L + 1) * Real.log (L + 1) + (Real.log 4 + 1 / 101 * L) ≤
        4 * (2 : ℝ) ^ L * L := by
      have h1 : ((2 : ℝ) ^ L + 1) * Real.log (L + 1) ≤ 2 * (2 : ℝ) ^ L * L :=
        calc ((2 : ℝ) ^ L + 1) * Real.log (L + 1) ≤ ((2 : ℝ) ^ L + 1) * L :=
              mul_le_mul_of_nonneg_left hlogL1 (by positivity)
          _ ≤ ((2 : ℝ) ^ L + (2 : ℝ) ^ L) * L :=
              mul_le_mul_of_nonneg_right (by linarith) hL0.le
          _ = 2 * (2 : ℝ) ^ L * L := by ring
      have h2 : Real.log 4 + 1 / 101 * L ≤ 2 * (2 : ℝ) ^ L * L := by
        have h3 := mul_le_mul_of_nonneg_right h2L1 hL0.le
        rw [hlog4]; linarith
      linarith
    -- `4 · 2^L · L < 3 e^L / L`
    set u := L * (1 - Real.log 2) with hu
    have hu0 : 3 / 10 * L ≤ u := by rw [hu]; nlinarith
    have hexpu := Real.pow_div_factorial_le_exp (x := u) (by linarith) 3
    norm_num [Nat.factorial] at hexpu
    have heL : Real.exp L = (2 : ℝ) ^ L * Real.exp u := by
      rw [h2L, ← Real.exp_add, hu]; ring_nf
    have hcube : (3 / 10 * L) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu0 3
    have hB : 4 * (2 : ℝ) ^ L * L * L < 3 * ℓ := by
      rw [hℓL, heL]
      have h2pos : 0 < (2 : ℝ) ^ L := by positivity
      have e1 : (3 / 10 * L) ^ 3 = 27 / 1000 * (L * (L * L)) := by ring
      have hLL2 : 0 < L * L := by positivity
      have e2 : 400000 * (L * L) ≤ L * (L * L) := mul_le_mul_of_nonneg_right hL hLL2.le
      have hLL : 4 * L * L < 3 * (u ^ 3 / 6) := by nlinarith
      nlinarith
    have hfin : 4 * (2 : ℝ) ^ L * L < 5 / L * ℓ - 2 * (1 / L) * ℓ := by
      rw [show 5 / L * ℓ - 2 * (1 / L) * ℓ = 3 * ℓ / L by field_simp; ring, lt_div_iff₀ hL0]
      linarith
    linarith

/-- Prime powers up to `N` have reciprocal sum at most `1.006 log log N`. -/
private lemma sum_ppA_le : ∀ᶠ N : ℕ in Filter.atTop, ∀ Q : Finset ℕ,
    (∀ q ∈ Q, IsPrimePow q ∧ q ≤ N) → ∑ q ∈ Q, (1 : ℝ) / q ≤ 1006 / 1000 * LL N := by
  obtain ⟨u₀, hu₀, hmert⟩ := mertens_upper (1 / 200) (by norm_num) (by norm_num)
  have hp0 : 0 ≤ primeRecip u₀ := Finset.sum_nonneg fun _ _ => by positivity
  filter_upwards [Filter.eventually_ge_atTop ⌈u₀⌉₊,
    LL_large (1000 * (primeRecip u₀ + 2 * |lln u₀| + 3))] with N hN hL
  intro Q hQ
  have hNu : u₀ ≤ N := (Nat.le_ceil u₀).trans (by exact_mod_cast hN)
  have h1 := sum_inv_primePow_le Q N hQ
  have h2 := hmert u₀ N le_rfl hNu
  have hl : lln (N : ℝ) = LL N := rfl
  rw [hl] at h2
  have h3 := neg_abs_le (lln u₀)
  have h4 := abs_nonneg (lln u₀)
  linarith

/-- Two distinct points of a short interval share few prime powers. -/
private lemma pair_overlap (N : ℕ) (A : Finset ℕ)
    (hPD : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∑ q ∈ (Finset.range (m + 1)).filter (fun q => IsPrimePow q ∧ q ∣ m), (1 : ℝ) / q ≤
        LL N / 100)
    (x x' : ℤ) (hne : x ≠ x') (hxx : |x - x'| ≤ N) :
    ∑ r ∈ (ppA A).filter (fun r : ℕ => (r : ℤ) ∣ x ∧ (r : ℤ) ∣ x'), (1 : ℝ) / r ≤
      LL N / 100 := by
  set m := (x - x').natAbs with hm
  have hm0 : x - x' ≠ 0 := sub_ne_zero.mpr hne
  have hm1 : 1 ≤ m := by rw [hm]; exact Int.natAbs_pos.mpr hm0
  have hmN : m ≤ N := by
    have h : ((x - x').natAbs : ℤ) = |x - x'| := Int.natCast_natAbs _
    rw [hm]; omega
  refine le_trans ?_ (hPD m hm1 hmN)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hrA, h1, h2⟩ := hr
    have hrpp : IsPrimePow r := by
      obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp hrA
      exact isPrimePow_of_mem_ppf hn
    have hrm : r ∣ m := by rw [hm]; exact Int.natCast_dvd.mp (dvd_sub h1 h2)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hrm), hrpp, hrm⟩
  · intro _ _ _; positivity

private lemma rs_union_le (s t : Finset ℕ) : rs (s ∪ t) ≤ rs s + rs t := by
  classical
  unfold rs
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun n => (1 : ℝ) / n)
  have h0 : 0 ≤ ∑ n ∈ s ∩ t, (1 : ℝ) / n := Finset.sum_nonneg fun _ _ => by positivity
  linarith

private lemma rs_mono {s t : Finset ℕ} (h : s ⊆ t) : rs s ≤ rs t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private lemma rs_biUnion_le (s : Finset ℕ) (t : ℕ → Finset ℕ) :
    rs (s.biUnion t) ≤ ∑ i ∈ s, rs (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rs]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (rs_union_le _ _).trans (by linarith)

open Classical in
/-- The local analysis of one interval: the prime powers whose local part mostly hits the
interval keep a large local part there. -/
private lemma interval_analysis (N M w : ℕ) (c : ℤ) (A : Finset ℕ) (η : ℝ)
    (hMpos : 0 < M) (hA : ∀ n ∈ A, M ≤ n ∧ n ≤ N)
    (hloc : ∀ q ∈ ppA A, 2 * η ≤ rsq A q) :
    ∀ q ∈ ppA A, (((loc A q).filter fun n => ¬ hits n c w).card : ℝ) < η * M / q →
      q ∈ (ppA A).filter (fun q => η < rsq (A.filter fun n => hits n c w) q) := by
  intro q hq hcard
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => lt_of_lt_of_le hMpos (hA n hn).1
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hqpos : (0 : ℝ) < q := by
    obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hq
    exact_mod_cast (isPrimePow_of_mem_ppf hm).pos
  refine Finset.mem_filter.mpr ⟨hq, ?_⟩
  have hsplit : rsq A q = rsq (A.filter fun n => hits n c w) q +
      ∑ n ∈ (loc A q).filter (fun n => ¬ hits n c w), (q : ℝ) / n := by
    rw [rsq, rsq, ← Finset.sum_filter_add_sum_filter_not (loc A q) (fun n => hits n c w)]
    congr 1
    unfold loc
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1; ext n; simp only [Finset.mem_filter]; tauto
  have hmiss : ∑ n ∈ (loc A q).filter (fun n => ¬ hits n c w), (q : ℝ) / n < η := by
    calc ∑ n ∈ (loc A q).filter (fun n => ¬ hits n c w), (q : ℝ) / n
        ≤ ∑ _n ∈ (loc A q).filter (fun n => ¬ hits n c w), (q : ℝ) / M := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnA : n ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
          exact div_le_div_of_nonneg_left hqpos.le hMR (by exact_mod_cast (hA n hnA).1)
      _ = (((loc A q).filter fun n => ¬ hits n c w).card : ℝ) * (q / M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < η * M / q * (q / M) := mul_lt_mul_of_pos_right hcard (by positivity)
      _ = η := by field_simp
  linarith [hloc q hq]

/-- Three weighted sums against their union and pairwise overlaps. -/
private lemma sum_three_le (U F1 F2 F3 : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h1 : F1 ⊆ U) (h2 : F2 ⊆ U) (h3 : F3 ⊆ U) :
    ∑ i ∈ F1, f i + ∑ i ∈ F2, f i + ∑ i ∈ F3, f i ≤
      ∑ i ∈ U, f i + ∑ i ∈ F1 ∩ F2, f i + ∑ i ∈ F1 ∩ F3, f i + ∑ i ∈ F2 ∩ F3, f i := by
  classical
  have e1 := Finset.sum_union_inter (s₁ := F1) (s₂ := F2) (f := f)
  have e2 := Finset.sum_union_inter (s₁ := F1 ∪ F2) (s₂ := F3) (f := f)
  have e3 := Finset.sum_union_inter (s₁ := F1 ∩ F3) (s₂ := F2 ∩ F3) (f := f)
  rw [Finset.union_inter_distrib_right] at e2
  have hU : ∑ i ∈ F1 ∪ F2 ∪ F3, f i ≤ ∑ i ∈ U, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.union_subset h1 h2) h3)
      (fun i _ _ => hf i)
  have hI : 0 ≤ ∑ i ∈ F1 ∩ F3 ∩ (F2 ∩ F3), f i := Finset.sum_nonneg fun i _ => hf i
  linarith

/-- Two weighted sums against their union and overlap. -/
private lemma sum_two_le (U F1 F2 : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h1 : F1 ⊆ U) (h2 : F2 ⊆ U) :
    ∑ i ∈ F1, f i + ∑ i ∈ F2, f i ≤ ∑ i ∈ U, f i + ∑ i ∈ F1 ∩ F2, f i := by
  classical
  have e1 := Finset.sum_union_inter (s₁ := F1) (s₂ := F2) (f := f)
  have hU : ∑ i ∈ F1 ∪ F2, f i ≤ ∑ i ∈ U, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset h1 h2) (fun i _ _ => hf i)
  linarith

open Classical in
/-- Two distinct attached points, with the elements away from them carrying a third of the
reciprocal sum, are impossible. -/
private lemma two_points_false (N M w : ℕ) (c : ℤ) (A : Finset ℕ) (η : ℝ) (E : Finset ℕ)
    (xq : ℕ → ℤ) (w1 w2 : ℤ)
    (hMpos : 0 < M) (hA : ∀ n ∈ A, M ≤ n ∧ n ≤ N) (hN0 : (0 : ℝ) < N)
    (hℓ0 : 0 < Real.log N) (hL1 : 1 ≤ LL N)
    (hEdef : ∀ q ∈ ppA A, q ∉ E → rsq (A.filter fun n => hits n c w) q ≤ η)
    (hxq : ∀ q ∈ E, (q : ℤ) ∣ xq q)
    (htwo : ∀ q ∈ E, xq q = w1 ∨ xq q = w2)
    (hw1 : c - w ≤ w1 ∧ w1 ≤ c + w) (hw2 : c - w ≤ w2 ∧ w2 ≤ c + w)
    (hmiss : ((A.filter fun n => ¬ hits n c w).card : ℝ) < M / Real.log N)
    (hA0 : rs A / 3 < rs (A.filter fun n : ℕ => ¬ (n : ℤ) ∣ w1 ∧ ¬ (n : ℤ) ∣ w2))
    (hRA : Real.log N ^ (-(1 / 101 : ℝ)) ≤ rs A)
    (hSum : ∑ q ∈ ppA A, (1 : ℝ) / q ≤ 1006 / 1000 * LL N) (hη0 : 0 ≤ η)
    (hcontra : 1 / Real.log N + 1006 / 1000 * LL N * η ≤ Real.log N ^ (-(1 / 101 : ℝ)) / 12)
    (hw : (2 * w + 1 : ℝ) ≤ M * (N : ℝ) ^ (-(5 / LL N))) (h2wN : 2 * w ≤ N)
    (hdiv : Real.exp (((2 : ℝ) ^ LL N + 1) * Real.log (LL N + 1)) *
      ((N : ℝ) ^ 2) ^ (1 / LL N) * (4 * Real.log N ^ (1 / 101 : ℝ)) <
        (N : ℝ) ^ (5 / LL N)) : False := by
  set L := LL N with hLdef
  set ℓ := Real.log N with hℓ
  set AI := A.filter fun n => hits n c w with hAI
  set miss := A.filter fun n => ¬ hits n c w with hmissdef
  set A0 := A.filter fun n : ℕ => ¬ (n : ℤ) ∣ w1 ∧ ¬ (n : ℤ) ∣ w2 with hA0def
  set A' := (A0.filter fun n => hits n c w).filter (fun n => ∀ q ∈ ppf n, q ∈ E) with hA'def
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => lt_of_lt_of_le hMpos (hA n hn).1
  have h0 : ∀ n ∈ A, n ≠ 0 := fun n hn => (hpos n hn).ne'
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hA'A : A' ⊆ A := fun n hn =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
  have hcover : A0 ⊆ A' ∪ miss ∪ (ppA A \ E).biUnion (loc AI) := by
    intro n hn
    have hnA : n ∈ A := (Finset.mem_filter.mp hn).1
    by_cases hh : hits n c w
    · by_cases hall : ∀ q ∈ ppf n, q ∈ E
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn, hh⟩, hall⟩))
      · push Not at hall
        obtain ⟨q, hq, hqE⟩ := hall
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨n, hnA, hq⟩, hqE⟩, ?_⟩
        have h0I : ∀ m ∈ AI, m ≠ 0 := fun m hm => h0 m (Finset.filter_subset _ _ hm)
        exact (mem_loc_iff h0I (isPrimePow_of_mem_ppf hq)).mpr
          ⟨Finset.mem_filter.mpr ⟨hnA, hh⟩, hq⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnA, hh⟩))
  have hrsle : ∀ B : Finset ℕ, B ⊆ A → rs B ≤ B.card / (M : ℝ) := by
    intro B hB
    unfold rs
    calc ∑ n ∈ B, (1 : ℝ) / n ≤ ∑ _n ∈ B, (1 : ℝ) / M :=
          Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_left (by norm_num) hMR
            (by exact_mod_cast (hA n (hB hn)).1)
      _ = B.card / (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hrsmiss : rs miss < 1 / ℓ := by
    calc rs miss ≤ miss.card / (M : ℝ) := hrsle miss (Finset.filter_subset _ _)
      _ < (M / ℓ) / M := div_lt_div_of_pos_right hmiss hMR
      _ = 1 / ℓ := by field_simp
  have hrsloc : ∑ q ∈ ppA A \ E, rs (loc AI q) ≤ η * ∑ q ∈ ppA A, (1 : ℝ) / q := by
    calc ∑ q ∈ ppA A \ E, rs (loc AI q) ≤ ∑ q ∈ ppA A \ E, η * (1 / (q : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq' := Finset.mem_sdiff.mp hq
          have hqpos : 0 < q := by
            obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hq'.1
            exact (isPrimePow_of_mem_ppf hm).pos
          have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
          rw [rs_loc AI q hqpos, mul_one_div]
          exact div_le_div_of_nonneg_right (hEdef q hq'.1 hq'.2) hqR.le
      _ ≤ ∑ q ∈ ppA A, η * (1 / (q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun _ _ _ => by positivity)
      _ = η * ∑ q ∈ ppA A, (1 : ℝ) / q := by rw [Finset.mul_sum]
  have hA'rs : ℓ ^ (-(1 / 101 : ℝ)) / 4 ≤ rs A' := by
    have h1 := rs_mono hcover
    have h2 := rs_union_le (A' ∪ miss) ((ppA A \ E).biUnion (loc AI))
    have h3 := rs_union_le A' miss
    have h4 := rs_biUnion_le (ppA A \ E) (loc AI)
    have h5 : η * ∑ q ∈ ppA A, (1 : ℝ) / q ≤ η * (1006 / 1000 * L) :=
      mul_le_mul_of_nonneg_left hSum hη0
    nlinarith
  have hA'card : (M : ℝ) * (ℓ ^ (-(1 / 101 : ℝ)) / 4) ≤ A'.card := by
    have h := hA'rs.trans (hrsle A' hA'A)
    rw [le_div_iff₀ hMR] at h
    linarith
  -- pigeonhole over the points of the interval
  have hhit : ∀ n ∈ A', ∃ x : ℤ, x ∈ Finset.Icc (c - w) (c + w) ∧ (n : ℤ) ∣ x := by
    intro n hn
    obtain ⟨x, h1, h2, h3⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    exact ⟨x, Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
  choose! f hf1 hf2 using hhit
  have hIcard : (Finset.Icc (c - w) (c + w)).card = 2 * w + 1 := by
    rw [Int.card_Icc]; omega
  have hpos1 : (0 : ℝ) < 2 * w + 1 := by positivity
  obtain ⟨x, hxI, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A') (t := Finset.Icc (c - w) (c + w)) (f := f) (b := (A'.card : ℝ) / (2 * w + 1))
    hf1 ⟨c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ (by
      rw [hIcard, nsmul_eq_mul]; push_cast
      rw [mul_div_cancel₀ _ hpos1.ne'])
  set A'' := A'.filter (fun n => f n = x) with hA''
  have hℓinv : ℓ ^ (-(1 / 101 : ℝ)) * ℓ ^ (1 / 101 : ℝ) = 1 := by
    rw [← Real.rpow_add hℓ0]; simp
  have hNinv : (N : ℝ) ^ (5 / L) * (N : ℝ) ^ (-(5 / L)) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have hlow : (N : ℝ) ^ (5 / L) * ℓ ^ (-(1 / 101 : ℝ)) / 4 ≤ A''.card := by
    refine le_trans ?_ hfib
    rw [le_div_iff₀ hpos1]
    calc (N : ℝ) ^ (5 / L) * ℓ ^ (-(1 / 101 : ℝ)) / 4 * (2 * w + 1)
        ≤ (N : ℝ) ^ (5 / L) * ℓ ^ (-(1 / 101 : ℝ)) / 4 * (M * (N : ℝ) ^ (-(5 / L))) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = M * (ℓ ^ (-(1 / 101 : ℝ)) / 4) * ((N : ℝ) ^ (5 / L) * (N : ℝ) ^ (-(5 / L))) := by
          ring
      _ = M * (ℓ ^ (-(1 / 101 : ℝ)) / 4) := by rw [hNinv, mul_one]
      _ ≤ A'.card := hA'card
  have hA''ne : A''.Nonempty := by
    rw [← Finset.card_pos]
    have hb : 0 < (N : ℝ) ^ (5 / L) * ℓ ^ (-(1 / 101 : ℝ)) / 4 := by positivity
    have := lt_of_lt_of_le hb hlow
    exact_mod_cast this
  obtain ⟨n₁, hn₁⟩ := hA''ne
  have hn₁A' := (Finset.mem_filter.mp hn₁).1
  have hn₁A0 : n₁ ∈ A0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁A').1).1
  have hn₁x : (n₁ : ℤ) ∣ x := by rw [← (Finset.mem_filter.mp hn₁).2]; exact hf2 n₁ hn₁A'
  have hxw1 : x ≠ w1 := by
    intro h; rw [h] at hn₁x; exact (Finset.mem_filter.mp hn₁A0).2.1 hn₁x
  have hxw2 : x ≠ w2 := by
    intro h; rw [h] at hn₁x; exact (Finset.mem_filter.mp hn₁A0).2.2 hn₁x
  set m := Int.gcd x w1 * Int.gcd x w2 with hm
  have hg : ∀ w' : ℤ, x ≠ w' → Int.gcd x w' ≠ 0 := by
    intro w' hne' h
    rw [Int.gcd_eq_zero_iff] at h
    exact hne' (h.1.trans h.2.symm)
  have hm0 : m ≠ 0 := Nat.mul_ne_zero (hg w1 hxw1) (hg w2 hxw2)
  have hgle : ∀ w' : ℤ, x ≠ w' → c - w ≤ w' → w' ≤ c + w → (Int.gcd x w' : ℝ) ≤ 2 * w := by
    intro w' hne' h1 h2
    have hd : (Int.gcd x w' : ℤ) ∣ x - w' :=
      dvd_sub (Int.gcd_dvd_left x w') (Int.gcd_dvd_right x w')
    have hpos' : 0 < (x - w').natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne')
    have hle : Int.gcd x w' ≤ (x - w').natAbs := Nat.le_of_dvd hpos' (Int.natCast_dvd.mp hd)
    have hx' := Finset.mem_Icc.mp hxI
    have : (x - w').natAbs ≤ 2 * w := by omega
    exact_mod_cast hle.trans this
  have hmN : (m : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [hm]; push_cast
    have h1 := hgle w1 hxw1 hw1.1 hw1.2
    have h2 := hgle w2 hxw2 hw2.1 hw2.2
    have h2w : (2 * w : ℝ) ≤ N := by exact_mod_cast h2wN
    have h3 : (Int.gcd x w1 : ℝ) * Int.gcd x w2 ≤ (2 * w) * (2 * w) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have hsub : A'' ⊆ m.divisors := by
    intro n hn
    rw [Nat.mem_divisors]
    refine ⟨?_, hm0⟩
    have hnA' := (Finset.mem_filter.mp hn).1
    have hnx : (n : ℤ) ∣ x := by rw [← (Finset.mem_filter.mp hn).2]; exact hf2 n hnA'
    have hnA : n ∈ A := hA'A hnA'
    have hall : ∀ q ∈ ppf n, q ∈ E := (Finset.mem_filter.mp hnA').2
    have hnw : (n : ℤ) ∣ w1 * w2 := by
      have := dvd_of_forall_ppA (A := {n}) (by simpa using h0 n hnA) (x := w1 * w2) (by
        intro q hq
        rw [ppA, Finset.singleton_biUnion] at hq
        have hqE := hall q hq
        rcases htwo q hqE with h | h
        · exact (h ▸ hxq q hqE).trans (dvd_mul_right _ _)
        · exact (h ▸ hxq q hqE).trans (dvd_mul_left _ _))
      exact this n (Finset.mem_singleton_self n)
    have h1 : n ∣ Int.gcd x (w1 * w2) := Int.dvd_gcd hnx hnw
    have h2 : Int.gcd x (w1 * w2) ∣ m := by
      rw [hm]; unfold Int.gcd; rw [Int.natAbs_mul]
      exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _
    exact h1.trans h2
  have hcardA'' : (A''.card : ℝ) ≤
      Real.exp (((2 : ℝ) ^ L + 1) * Real.log (L + 1)) * ((N : ℝ) ^ 2) ^ (1 / L) := by
    have h1 : (A''.card : ℝ) ≤ m.divisors.card := by exact_mod_cast Finset.card_le_card hsub
    have h2 := card_divisors_le m hm0 L hL1
    have hL0 : 0 < L := by linarith
    have h3 : (m : ℝ) ^ (1 / L) ≤ ((N : ℝ) ^ 2) ^ (1 / L) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hmN (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  have hfin := mul_le_mul_of_nonneg_right (hlow.trans hcardA'')
    (by positivity : (0 : ℝ) ≤ 4 * ℓ ^ (1 / 101 : ℝ))
  have he : (N : ℝ) ^ (5 / L) * ℓ ^ (-(1 / 101 : ℝ)) / 4 * (4 * ℓ ^ (1 / 101 : ℝ)) =
      (N : ℝ) ^ (5 / L) := by
    rw [show (N : ℝ) ^ (5 / L) * ℓ ^ (-(1 / 101 : ℝ)) / 4 * (4 * ℓ ^ (1 / 101 : ℝ)) =
      (N : ℝ) ^ (5 / L) * (ℓ ^ (-(1 / 101 : ℝ)) * ℓ ^ (1 / 101 : ℝ)) by ring, hℓinv, mul_one]
  rw [he] at hfin
  linarith

open Classical in
/-- The dichotomy of the iterative procedure (Proposition 3 of the source). -/
private lemma dichotomy : ∀ᶠ N : ℕ in Filter.atTop, ∀ (M : ℕ) (A : Finset ℕ),
    Real.sqrt N ≤ M → (∀ n ∈ A, M ≤ n ∧ n ≤ N) →
    (∀ n ∈ A, 99 / 100 * LL N ≤ n.primeFactors.card ∧ (n.primeFactors.card : ℝ) ≤ 2 * LL N) →
    Real.log N ^ (-(1 / 101 : ℝ)) ≤ rs A →
    (∀ q ∈ ppA A, Real.log N ^ (-(1 / 100 : ℝ)) ≤ rsq A q) →
    ((∑ q ∈ ppA A, (1 : ℝ) / q ≤ 2 / 3 * LL N) → ∀ w : ℕ,
        (2 * w + 1 : ℝ) ≤ M * (N : ℝ) ^ (-(5 / LL N)) →
        GoodIntervals A M w (1 / (2 * Real.log N ^ (1 / 100 : ℝ))) (M / Real.log N)) ∧
    ((∃ B ⊆ A, rs A / 3 ≤ rs B ∧ ∑ q ∈ ppA B, (1 : ℝ) / q ≤ 2 / 3 * LL N) ∨
      ∀ w : ℕ, (2 * w + 1 : ℝ) ≤ M * (N : ℝ) ^ (-(5 / LL N)) →
        GoodIntervals A M w (1 / (2 * Real.log N ^ (1 / 100 : ℝ))) (M / Real.log N)) := by
  filter_upwards [large_divisor, ppA_large (2 / 99) (by norm_num) (by norm_num), ppDiv_small,
    sum_ppA_le, dich_numerics] with N hLD hPL hPD hSum hnum
  obtain ⟨hN2, hL300, hηhalf, hη99, hω7, hcontra, hdivb⟩ := hnum
  intro M A hsqrt hA hω hRA hloc
  set L := LL N with hLdef
  set ℓ := Real.log N with hℓ
  set η : ℝ := 1 / (2 * ℓ ^ (1 / 100 : ℝ)) with hη
  have hL0 : 0 < L := by linarith
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le (Real.sqrt_pos.mpr hN0) hsqrt
    exact_mod_cast this
  have hη0 : 0 < η := by positivity
  have hloc2 : ∀ q ∈ ppA A, 2 * η ≤ rsq A q := by
    intro q hq
    have h := hloc q hq
    have : ℓ ^ (-(1 / 100 : ℝ)) = 2 * η := by
      rw [hη, Real.rpow_neg hℓ0.le]; field_simp
    linarith
  have hppN : ∀ q ∈ ppA A, IsPrimePow q ∧ q ≤ N := by
    intro q hq
    obtain ⟨n, hn, hqn⟩ := Finset.mem_biUnion.mp hq
    have hnpos : 0 < n := lt_of_lt_of_le hMpos (hA n hn).1
    exact ⟨isPrimePow_of_mem_ppf hqn,
      (Nat.le_of_dvd hnpos (dvd_of_mem_ppf hqn)).trans (hA n hn).2⟩
  have hSumA := hSum (ppA A) hppN
  have hκ : (353 / 1000 : ℝ) * L ≤ (1 - 2 * (2 / 99)) * Real.exp (-1) * L := by
    apply mul_le_mul_of_nonneg_right _ hL0.le
    have := Real.exp_neg_one_gt_d9
    norm_num at this ⊢; linarith
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    have h1 : rs (∅ : Finset ℕ) = 0 := by simp [rs]
    have h2 : 0 < ℓ ^ (-(1 / 101 : ℝ)) := Real.rpow_pos_of_pos hℓ0 _
    linarith
  have h2wN : ∀ w : ℕ, (2 * w + 1 : ℝ) ≤ M * (N : ℝ) ^ (-(5 / L)) → 2 * w ≤ N := by
    intro w hw
    obtain ⟨n, hn⟩ := hAne
    have hMN : (M : ℝ) ≤ N := by exact_mod_cast (hA n hn).1.trans (hA n hn).2
    have hNle : (N : ℝ) ^ (-(5 / L)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
        have : 0 ≤ 5 / L := by positivity
        linarith)
    have h1 : (M : ℝ) * (N : ℝ) ^ (-(5 / L)) ≤ M :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hNle
    have h2 : 2 * w + 1 ≤ N := by exact_mod_cast hw.trans (h1.trans hMN)
    omega
  have hpts : ∀ w : ℕ, (2 * w + 1 : ℝ) ≤ M * (N : ℝ) ^ (-(5 / L)) → ∀ c : ℤ,
      ∀ q ∈ (ppA A).filter (fun q => η < rsq (A.filter fun n => hits n c w) q),
        ∃ x : ℤ, c - w ≤ x ∧ x ≤ c + w ∧ (q : ℤ) ∣ x ∧
          353 / 1000 * L ≤ ∑ r ∈ (ppA A).filter (fun r : ℕ => (r : ℤ) ∣ x), (1 : ℝ) / r := by
    intro w hw c q hq
    have hq' := Finset.mem_filter.mp hq
    have hwM : (2 * w + 1 : ℝ) ≤ M * (N : ℝ) ^ (-(1 / (2 * L))) := by
      refine hw.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have : 1 / (2 * L) ≤ 5 / L := by
        rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith
      linarith
    obtain ⟨x, h1, h2, h3, h4⟩ := interval_point N M w c A q η hMpos hA hω hsqrt hwM hLD hPL
      hq'.1 hq'.2 hη0.le hηhalf hη99 hω7 hL0
    exact ⟨x, h1, h2, h3, hκ.trans h4⟩
  -- notation for the prime powers of `A` dividing a point
  have hFsub : ∀ x : ℤ, (ppA A).filter (fun r : ℕ => (r : ℤ) ∣ x) ⊆ ppA A :=
    fun x => Finset.filter_subset _ _
  have hpairI : ∀ w : ℕ, (2 * w + 1 : ℝ) ≤ M * (N : ℝ) ^ (-(5 / L)) → ∀ c x x' : ℤ,
      c - w ≤ x → x ≤ c + w → c - w ≤ x' → x' ≤ c + w → x ≠ x' →
      ∑ r ∈ (ppA A).filter (fun r : ℕ => (r : ℤ) ∣ x) ∩
        (ppA A).filter (fun r : ℕ => (r : ℤ) ∣ x'), (1 : ℝ) / r ≤ L / 100 := by
    intro w hw c x x' h1 h2 h3 h4 hne
    have h5 := h2wN w hw
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (pair_overlap N A hPD x x' hne (by rw [abs_le]; constructor <;> omega))
    intro r hr
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hr
    exact Finset.mem_filter.mpr ⟨hr.1.1, hr.1.2, hr.2.2⟩
  have hf : ∀ i : ℕ, (0 : ℝ) ≤ 1 / i := fun i => by positivity
  -- the attached points of one interval coincide or there are exactly two of them
  refine ⟨fun hsmall w hw c => ?_, ?_⟩
  · by_cases hT : (M : ℝ) / ℓ ≤ ((A.filter fun n => ¬ hits n c w).card : ℝ)
    · exact Or.inl hT
    right
    have hDE := interval_analysis N M w c A η hMpos hA hloc2
    choose! xq hxq1 hxq2 hxq3 hxq4 using hpts w hw c
    by_cases hEne : ((ppA A).filter (fun q => η < rsq (A.filter fun n => hits n c w) q)).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hEne
      refine ⟨xq q₀, hxq1 q₀ hq₀, hxq2 q₀ hq₀, fun q hq hlt => ?_⟩
      have hqE := hDE q hq hlt
      have heq : xq q = xq q₀ := by
        by_contra hne
        have h1 := sum_two_le (ppA A) _ _ (fun i => (1 : ℝ) / i) hf (hFsub (xq q)) (hFsub (xq q₀))
        have h2 := hpairI w hw c (xq q) (xq q₀) (hxq1 q hqE) (hxq2 q hqE) (hxq1 q₀ hq₀)
          (hxq2 q₀ hq₀) hne
        have h3 := hxq4 q hqE
        have h4 := hxq4 q₀ hq₀
        linarith
      rw [← heq]; exact hxq3 q hqE
    · exact ⟨c, by omega, by omega, fun q hq hlt => absurd ⟨q, hDE q hq hlt⟩ hEne⟩
  · by_cases hB : ∃ B ⊆ A, rs A / 3 ≤ rs B ∧ ∑ q ∈ ppA B, (1 : ℝ) / q ≤ 2 / 3 * L
    · exact Or.inl hB
    right
    push Not at hB
    intro w hw c
    by_cases hT : (M : ℝ) / ℓ ≤ ((A.filter fun n => ¬ hits n c w).card : ℝ)
    · exact Or.inl hT
    right
    have hDE := interval_analysis N M w c A η hMpos hA hloc2
    choose! xq hxq1 hxq2 hxq3 hxq4 using hpts w hw c
    set E := (ppA A).filter (fun q => η < rsq (A.filter fun n => hits n c w) q) with hE
    by_cases hall : ∀ q ∈ E, ∀ q' ∈ E, xq q = xq q'
    · by_cases hEne : E.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hEne
        refine ⟨xq q₀, hxq1 q₀ hq₀, hxq2 q₀ hq₀, fun q hq hlt => ?_⟩
        have hqE := hDE q hq hlt
        rw [← hall q hqE q₀ hq₀]; exact hxq3 q hqE
      · exact ⟨c, by omega, by omega, fun q hq hlt => absurd ⟨q, hDE q hq hlt⟩ hEne⟩
    · exfalso
      push Not at hall
      obtain ⟨q1, hq1, q2, hq2, hne⟩ := hall
      set w1 := xq q1 with hw1
      set w2 := xq q2 with hw2
      have htwo : ∀ q ∈ E, xq q = w1 ∨ xq q = w2 := by
        intro q hq
        by_contra h
        push Not at h
        have h3 := sum_three_le (ppA A) _ _ _ (fun i => (1 : ℝ) / i) hf (hFsub (xq q))
          (hFsub w1) (hFsub w2)
        have p1 := hpairI w hw c (xq q) w1 (hxq1 q hq) (hxq2 q hq) (hxq1 q1 hq1) (hxq2 q1 hq1) h.1
        have p2 := hpairI w hw c (xq q) w2 (hxq1 q hq) (hxq2 q hq) (hxq1 q2 hq2) (hxq2 q2 hq2) h.2
        have p3 := hpairI w hw c w1 w2 (hxq1 q1 hq1) (hxq2 q1 hq1) (hxq1 q2 hq2) (hxq2 q2 hq2) hne
        have s1 := hxq4 q hq
        have s2 := hxq4 q1 hq1
        have s3 := hxq4 q2 hq2
        linarith
      -- the sets of elements dividing `w1` or `w2`
      have hsmallB : ∀ w' : ℤ, ∀ w'' : ℤ, w' ≠ w'' →
          c - w ≤ w' → w' ≤ c + w → c - w ≤ w'' → w'' ≤ c + w →
          353 / 1000 * L ≤ ∑ r ∈ (ppA A).filter (fun r : ℕ => (r : ℤ) ∣ w''), (1 : ℝ) / r →
          ∑ q ∈ ppA (A.filter fun n : ℕ => (n : ℤ) ∣ w'), (1 : ℝ) / q ≤ 2 / 3 * L := by
        intro w' w'' hne' h1 h2 h3 h4 hS
        have hsub : ppA (A.filter fun n : ℕ => (n : ℤ) ∣ w') ⊆
            (ppA A).filter (fun r : ℕ => (r : ℤ) ∣ w') := by
          intro r hr
          obtain ⟨n, hn, hrn⟩ := Finset.mem_biUnion.mp hr
          have hn' := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨n, hn'.1, hrn⟩,
            (Int.natCast_dvd_natCast.mpr (dvd_of_mem_ppf hrn)).trans hn'.2⟩
        have e1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)
        have e2 := sum_two_le (ppA A) _ _ (fun i => (1 : ℝ) / i) hf (hFsub w') (hFsub w'')
        have e3 := hpairI w hw c w' w'' h1 h2 h3 h4 hne'
        linarith
      have hB1 := hsmallB w1 w2 hne (hxq1 q1 hq1) (hxq2 q1 hq1) (hxq1 q2 hq2) (hxq2 q2 hq2)
        (hxq4 q2 hq2)
      have hB2 := hsmallB w2 w1 (Ne.symm hne) (hxq1 q2 hq2) (hxq2 q2 hq2) (hxq1 q1 hq1)
        (hxq2 q1 hq1) (hxq4 q1 hq1)
      have hrs1 : rs (A.filter fun n : ℕ => (n : ℤ) ∣ w1) < rs A / 3 := by
        by_contra h; push Not at h
        have := hB _ (Finset.filter_subset _ _) h; linarith
      have hrs2 : rs (A.filter fun n : ℕ => (n : ℤ) ∣ w2) < rs A / 3 := by
        by_contra h; push Not at h
        have := hB _ (Finset.filter_subset _ _) h; linarith
      have hcov : A ⊆ (A.filter fun n : ℕ => ¬ (n : ℤ) ∣ w1 ∧ ¬ (n : ℤ) ∣ w2) ∪
          (A.filter fun n : ℕ => (n : ℤ) ∣ w1) ∪ (A.filter fun n : ℕ => (n : ℤ) ∣ w2) := by
        intro n hn
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hrsA : rs A ≤ rs (A.filter fun n : ℕ => ¬ (n : ℤ) ∣ w1 ∧ ¬ (n : ℤ) ∣ w2) +
          rs (A.filter fun n : ℕ => (n : ℤ) ∣ w1) + rs (A.filter fun n : ℕ => (n : ℤ) ∣ w2) := by
        have h1 := rs_mono hcov
        have h2 := rs_union_le ((A.filter fun n : ℕ => ¬ (n : ℤ) ∣ w1 ∧ ¬ (n : ℤ) ∣ w2) ∪
          (A.filter fun n : ℕ => (n : ℤ) ∣ w1)) (A.filter fun n : ℕ => (n : ℤ) ∣ w2)
        have h3 := rs_union_le (A.filter fun n : ℕ => ¬ (n : ℤ) ∣ w1 ∧ ¬ (n : ℤ) ∣ w2)
          (A.filter fun n : ℕ => (n : ℤ) ∣ w1)
        linarith
      have hA0 : rs A / 3 < rs (A.filter fun n : ℕ => ¬ (n : ℤ) ∣ w1 ∧ ¬ (n : ℤ) ∣ w2) := by
        linarith
      have hEdef : ∀ q ∈ ppA A, q ∉ E → rsq (A.filter fun n => hits n c w) q ≤ η := by
        intro q hq hqE
        by_contra h; push Not at h
        exact hqE (Finset.mem_filter.mpr ⟨hq, h⟩)
      exact two_points_false N M w c A η E xq w1 w2 hMpos hA hN0 hℓ0 (by linarith) hEdef
        hxq3 htwo ⟨hxq1 q1 hq1, hxq2 q1 hq1⟩ ⟨hxq1 q2 hq2, hxq2 q2 hq2⟩
        (lt_of_not_ge hT) hA0 hRA hSumA hη0.le hcontra hw (h2wN w hw) hdivb

/-- The lowest common multiple of a set whose prime powers are at most `X`. -/
private lemma lcm_le_exp (A : Finset ℕ) (X : ℝ) (hX : 0 ≤ X) (h0 : ∀ n ∈ A, n ≠ 0)
    (hq : ∀ q ∈ ppA A, (q : ℝ) ≤ X) :
    ((A.lcm id : ℕ) : ℝ) ≤ Real.exp ((Real.log 4 + 4) * X) := by
  have hdvd : A.lcm id ∣ Nat.lcmUpto ⌊X⌋₊ := by
    apply Finset.lcm_dvd
    intro n hn
    have := dvd_of_forall_ppA h0 (x := (Nat.lcmUpto ⌊X⌋₊ : ℤ)) (by
      intro q hq'
      apply Int.natCast_dvd_natCast.mpr
      apply Finset.dvd_lcm (f := id)
      have hq1 : 1 ≤ q := by
        obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hq'
        exact (isPrimePow_of_mem_ppf hm).one_lt.le
      exact Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor (hq q hq')⟩) n hn
    exact Int.natCast_dvd_natCast.mp this
  have hle : A.lcm id ≤ Nat.lcmUpto ⌊X⌋₊ :=
    Nat.le_of_dvd (Nat.lcmUpto_pos _) hdvd
  have hpsi : ((Nat.lcmUpto ⌊X⌋₊ : ℕ) : ℝ) = Real.exp (Chebyshev.psi ⌊X⌋₊) := by
    rw [Chebyshev.psi_eq_log_lcmUpto, Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos _)]
  calc ((A.lcm id : ℕ) : ℝ) ≤ (Nat.lcmUpto ⌊X⌋₊ : ℕ) := by exact_mod_cast hle
    _ = Real.exp (Chebyshev.psi ⌊X⌋₊) := hpsi
    _ ≤ Real.exp ((Real.log 4 + 4) * ⌊X⌋₊) :=
        Real.exp_le_exp.mpr (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _))
    _ ≤ Real.exp ((Real.log 4 + 4) * X) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left (Nat.floor_le hX)
        have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith

/-- The circle method with its size conditions in terms of a bound `X` on prime powers. -/
private lemma circle_apply (A : Finset ℕ) (M N k w W : ℕ) (η T₀ X : ℝ)
    (hMpos : 0 < M) (hA : ∀ n ∈ A, M ≤ n ∧ n ≤ N) (hk : 1 ≤ k) (hN : 144 ≤ N)
    (hR1 : 2 / (k : ℝ) - 1 / M ≤ rs A) (hR2 : rs A < 2 / k) (hkA : ∃ n ∈ A, k ∣ n)
    (hw : 2 * w ≤ M) (hwN : w + 1 ≤ N) (hX0 : 0 ≤ X)
    (hqX : ∀ q ∈ ppA A, (q : ℝ) ≤ X)
    (hcardA : 4 ≤ (M : ℝ) * (2 / k - 1 / M))
    (hLX : Real.exp ((Real.log 4 + 4) * X) ≤ 2 ^ ((M : ℝ) * (2 / k - 1 / M) / 2))
    (hm1 : Real.exp ((Real.log 4 + 4) * X) *
      Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) ≤ 1 / 8)
    (hW1 : 1 ≤ W) (hW : ∀ n ∈ A, n.primeFactors.card ≤ W)
    (hq : 4 * W * Real.log N * (N : ℝ) ^ 2 * X ≤ η * M * ((w : ℝ) + 1) ^ 2)
    (h4 : GoodIntervals A M w η T₀) :
    ∃ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n = 1 / k := by
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => lt_of_lt_of_le hMpos (hA n hn).1
  have h0 : ∀ n ∈ A, n ≠ 0 := fun n hn => (hpos n hn).ne'
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  -- `|A| ≥ M R(A)`
  have hcard : (M : ℝ) * (2 / k - 1 / M) ≤ A.card := by
    have : rs A ≤ A.card / (M : ℝ) := by
      unfold rs
      calc ∑ n ∈ A, (1 : ℝ) / n ≤ ∑ _n ∈ A, (1 : ℝ) / M := by
            refine Finset.sum_le_sum fun n hn => ?_
            apply div_le_div_of_nonneg_left (by norm_num) hMR
            exact_mod_cast (hA n hn).1
        _ = A.card / (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h1 := hR1.trans this
    rw [le_div_iff₀ hMR] at h1
    linarith
  have hlcm := lcm_le_exp A X hX0 h0 hqX
  have hdiv : k ∣ A.lcm id := by
    obtain ⟨n, hn, hkn⟩ := hkA
    exact hkn.trans (Finset.dvd_lcm (f := id) hn)
  refine circle_method A M N k w W η T₀ hMpos hA hk hN hR1 hR2 hdiv hw hwN ?_ ?_ ?_ hW1 hW
    ?_ h4
  · have : (4 : ℝ) ≤ A.card := hcardA.trans hcard
    exact_mod_cast this
  · calc ((A.lcm id : ℕ) : ℝ) ≤ Real.exp ((Real.log 4 + 4) * X) := hlcm
      _ ≤ 2 ^ ((M : ℝ) * (2 / k - 1 / M) / 2) := hLX
      _ ≤ 2 ^ ((A.card : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · calc ((A.lcm id : ℕ) : ℝ) * Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2))
        ≤ Real.exp ((Real.log 4 + 4) * X) * Real.exp (-(T₀ * ((w : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hlcm (Real.exp_pos _).le
      _ ≤ 1 / 8 := hm1
  · intro q hq'
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    calc 4 * W * Real.log N * (N : ℝ) ^ 2 * q ≤ 4 * W * Real.log N * (N : ℝ) ^ 2 * X :=
          mul_le_mul_of_nonneg_left (hqX q hq') (by positivity)
      _ ≤ η * M * ((w : ℝ) + 1) ^ 2 := hq

/-! ### The main proposition -/

/-- The iteration over candidate moduli `k ∈ [a, b]` of the source's proof of its
Proposition 1: prune to `R ≈ 2/k` until some element is a multiple of `k`. -/
private lemma chain (a b M : ℕ) (U : Finset ℕ) (e c : ℝ) (G : Prop) (hab : a ≤ b)
    (hdiv : ∀ n ∈ U, ∃ d, a ≤ d ∧ d ≤ b ∧ d ∣ n)
    (hprune : ∀ D ⊆ U, ∀ k, a ≤ k → k ≤ b → 2 / (k : ℝ) + e ≤ rs D →
      ∃ D' ⊆ D, 2 / (k : ℝ) - 1 / M ≤ rs D' ∧ rs D' < 2 / k ∧ ∀ q ∈ ppA D', c ≤ rsq D' q)
    (harith : ∀ k, a ≤ k → k < b → 2 / ((k : ℝ) + 1) + e ≤ 2 / (k : ℝ) - 1 / M)
    (hpos : ∀ k, a ≤ k → k ≤ b → 0 < 2 / (k : ℝ) - 1 / M)
    (hfinal : ∀ k, a ≤ k → k ≤ b → ∀ D' ⊆ U, 2 / (k : ℝ) - 1 / M ≤ rs D' → rs D' < 2 / k →
      (∀ q ∈ ppA D', c ≤ rsq D' q) → (∃ n ∈ D', k ∣ n) →
      (∀ n ∈ D', ∀ d, a ≤ d → d < k → ¬ d ∣ n) → G) :
    ∀ D ⊆ U, 2 / (a : ℝ) + e ≤ rs D → G := by
  have key : ∀ m i : ℕ, b - (a + i) = m → a + i ≤ b → ∀ D ⊆ U,
      (∀ n ∈ D, ∀ d, a ≤ d → d < a + i → ¬ d ∣ n) → 2 / ((a + i : ℕ) : ℝ) + e ≤ rs D → G := by
    intro m
    induction m with
    | zero =>
      intro i hm hi D hDU hinv hrs
      obtain ⟨D', hD'D, h1, h2, h3⟩ := hprune D hDU (a + i) (by omega) hi hrs
      by_cases hk : ∃ n ∈ D', (a + i) ∣ n
      · exact hfinal (a + i) (by omega) hi D' (hD'D.trans hDU) h1 h2 h3 hk
          (fun n hn => hinv n (hD'D hn))
      · exfalso
        have hne : D'.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; rintro rfl
          have : rs (∅ : Finset ℕ) = 0 := by simp [rs]
          linarith [hpos (a + i) (by omega) hi]
        obtain ⟨n, hn⟩ := hne
        obtain ⟨d, hd1, hd2, hdn⟩ := hdiv n (hD'D.trans hDU hn)
        rcases lt_or_ge d (a + i) with h | h
        · exact hinv n (hD'D hn) d hd1 h hdn
        · have : d = a + i := by omega
          exact hk ⟨n, hn, this ▸ hdn⟩
    | succ m ih =>
      intro i hm hi D hDU hinv hrs
      obtain ⟨D', hD'D, h1, h2, h3⟩ := hprune D hDU (a + i) (by omega) hi hrs
      by_cases hk : ∃ n ∈ D', (a + i) ∣ n
      · exact hfinal (a + i) (by omega) hi D' (hD'D.trans hDU) h1 h2 h3 hk
          (fun n hn => hinv n (hD'D hn))
      · push Not at hk
        refine ih (i + 1) (by omega) (by omega) D' (hD'D.trans hDU) ?_ ?_
        · intro n hn d hd1 hd2
          rcases lt_or_ge d (a + i) with h | h
          · exact hinv n (hD'D hn) d hd1 h
          · have : d = a + i := by omega
            rw [this]; exact hk n hn
        · have := harith (a + i) (by omega) (by omega)
          push_cast at this h1 ⊢
          rw [show (a : ℝ) + (i + 1) = (a : ℝ) + i + 1 by ring]
          linarith
  intro D hDU hrs
  exact key (b - a) 0 (by omega) (by omega) D hDU (fun n _ d h1 h2 => by omega)
    (by simpa using hrs)

/-! ### Asymptotic bookkeeping -/

/-- `N^(1 / log log N)` beats any fixed multiple of `(log N)^3`. -/
private lemma growth (C : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, C * Real.log N ^ 3 ≤ (N : ℝ) ^ (1 / LL N) := by
  filter_upwards [LL_large (6 * (|Real.log (|C| + 1)| + 3) + 1), log_large 2] with N hL hl
  set ℓ := Real.log N with hℓ
  set L := LL N with hLdef
  have hL0 : 0 < L := by
    have : 0 ≤ |Real.log (|C| + 1)| := abs_nonneg _
    linarith
  have hN : (0 : ℝ) < N := by
    by_contra h; push Not at h
    have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hℓ, this, Real.log_zero] at hl; linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hexpL : Real.exp L = ℓ := by rw [hLdef, LL, Real.exp_log hℓ0]
  have hY : (N : ℝ) ^ (1 / L) = Real.exp (ℓ / L) := by
    rw [Real.rpow_def_of_pos hN, hℓ]; ring_nf
  rw [hY]
  -- `C ℓ³ ≤ (|C|+1) ℓ³ = exp(log(|C|+1) + 3L) ≤ exp(ℓ/L)`
  have h1 : C * ℓ ^ 3 ≤ (|C| + 1) * ℓ ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); linarith [le_abs_self C]
  have h2 : (|C| + 1) * ℓ ^ 3 = Real.exp (Real.log (|C| + 1) + 3 * L) := by
    rw [Real.exp_add, Real.exp_log (by positivity), show 3 * L = (3 : ℕ) * L by norm_num,
      Real.exp_nat_mul, hexpL]
  have h3 : Real.log (|C| + 1) + 3 * L ≤ ℓ / L := by
    rw [le_div_iff₀ hL0]
    -- `ℓ = exp L ≥ L^3/6`
    have hexp := Real.pow_div_factorial_le_exp (x := L) hL0.le 3
    rw [hexpL] at hexp
    norm_num [Nat.factorial] at hexp
    have hc : Real.log (|C| + 1) ≤ |Real.log (|C| + 1)| := le_abs_self _
    have hc0 : 0 ≤ |Real.log (|C| + 1)| := abs_nonneg _
    have hcL : Real.log (|C| + 1) ≤ L / 6 := by linarith
    have hL19 : 19 ≤ L := by linarith
    calc (Real.log (|C| + 1) + 3 * L) * L ≤ (L / 6 + 3 * L) * L :=
          mul_le_mul_of_nonneg_right (by linarith) hL0.le
      _ = 19 / 6 * L ^ 2 := by ring
      _ ≤ L ^ 3 / 6 := by nlinarith
      _ ≤ ℓ := hexp
  rw [h2] at h1
  exact h1.trans (Real.exp_le_exp.mpr h3)

/-- The lower end `⌈N^(1 - 1/log log N)⌉` of the working window. -/
private noncomputable def Mof (N : ℕ) : ℕ := ⌈(N : ℝ) ^ (1 - 1 / LL N)⌉₊

/-- The half-width of the intervals in the circle method. -/
private noncomputable def wof (N : ℕ) : ℕ :=
  ⌊((Mof N : ℝ) * (N : ℝ) ^ (-(5 / LL N)) - 1) / 2⌋₊

/-- The bound `N^(1 - 14/log log N)` on prime powers. -/
private noncomputable def Xof (N : ℕ) : ℝ := (N : ℝ) ^ (1 - 14 / LL N)

/-- The bound on the number of prime factors. -/
private noncomputable def Wof (N : ℕ) : ℕ := ⌈2 * LL N⌉₊

private lemma rpow_log_large (a : ℝ) (ha : 0 < a) (B : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, B ≤ Real.log N ^ a :=
  ((tendsto_rpow_atTop ha).comp (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop B



/-- Window facts behind `asym`. -/
private lemma asym_A (N Y ℓ M X V w z : ℝ) (hN : 0 < N) (hY0 : 0 < Y) (hℓ1 : 1 ≤ ℓ)
    (hYℓ : 384 * ℓ ^ 3 ≤ Y) (hzℓ : z + 1 ≤ ℓ) (hz : 1 ≤ z) (hY26 : Y ^ 26 ≤ N)
    (hMge : N / Y ≤ M) (hMle : M ≤ N) (hX : X = N / Y ^ 14) (hV : V = M / Y ^ 5)
    (hw1 : 2 * w + 1 ≤ V) (hℓ100 : ℓ ^ (1 / 100 : ℝ) ≤ ℓ)
    (hℓ100pos : 0 < ℓ ^ (1 / 100 : ℝ)) :
    Real.sqrt N ≤ M ∧ 2 * w ≤ M ∧ w + 1 ≤ N ∧ 4 * z ≤ M ∧ 4 * (z + 1) ^ 2 ≤ M ∧
      X ≤ M / ℓ ^ (1 / 100 : ℝ) ∧ 0 ≤ X ∧ Y ^ 13 ≤ M ∧ X ≤ M / Y ^ 13 := by
  have hℓ3 : ℓ ≤ ℓ ^ 3 := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hY1 : 1 ≤ Y := by linarith
  have hY13pos : 0 < Y ^ 13 := pow_pos hY0 13
  have hY13ge : Y ≤ Y ^ 13 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 13 := pow_le_pow_right₀ hY1 (by norm_num)
  have hY13 : Y ^ 13 * Y ^ 13 ≤ N := by rw [← pow_add]; exact hY26
  have hNY : Y ^ 13 ≤ N / Y := by
    rw [le_div_iff₀ hY0]
    calc Y ^ 13 * Y ≤ Y ^ 13 * Y ^ 13 := mul_le_mul_of_nonneg_left hY13ge hY13pos.le
      _ ≤ N := hY13
  have hMY : Y ^ 13 ≤ M := hNY.trans hMge
  have hMpos : 0 < M := lt_of_lt_of_le hY13pos hMY
  have hsqrt : Real.sqrt N ≤ N / Y := by
    have hYs : Y ≤ Real.sqrt N := by
      rw [Real.le_sqrt hY0.le hN.le]
      calc Y ^ 2 ≤ Y ^ 26 := pow_le_pow_right₀ hY1 (by norm_num)
        _ ≤ N := hY26
    rw [le_div_iff₀ hY0]
    calc Real.sqrt N * Y ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left hYs (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt hN.le
  have hVM : V ≤ M := by rw [hV]; exact div_le_self hMpos.le (one_le_pow₀ hY1)
  have hz2 : 4 * (z + 1) ^ 2 ≤ M := by
    have h1 : (z + 1) ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ (by linarith) hzℓ 3
    have h2 : (z + 1) ^ 2 ≤ (z + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 0 ≤ (z + 1) ^ 2 := by positivity
    linarith
  have hXM : X ≤ M / Y ^ 13 := by
    rw [hX, show N / Y ^ 14 = (N / Y) / Y ^ 13 by field_simp]
    exact div_le_div_of_nonneg_right hMge hY13pos.le
  refine ⟨hsqrt.trans hMge, by linarith, by linarith, ?_, hz2, ?_, ?_, hMY, hXM⟩
  · nlinarith
  · refine hXM.trans (div_le_div_of_nonneg_left hMpos.le hℓ100pos ?_)
    linarith
  · rw [hX]; positivity

/-- The small-quantity facts behind `asym`. -/
private lemma asym_B (z M ℓ : ℝ) (hz : 1 ≤ z) (hM : 4 * (z + 1) ^ 2 ≤ M) (hℓ0 : 0 < ℓ)
    (hl200 : 8 * (z + 1) ^ 2 ≤ ℓ ^ (1 / 200 : ℝ)) (hl101 : z + 1 ≤ ℓ ^ (1 / 101 : ℝ)) :
    1 / ℓ ^ (1 / 200 : ℝ) < 1 / z ∧ 1 / M + 1 / ℓ ^ (1 / 200 : ℝ) ≤ 2 / (z * (z + 1)) ∧
      1 / (3 * M) + 1 / ℓ ^ (1 / 200 : ℝ) ≤ 1 / (6 * z) ∧ ℓ ^ (-(1 / 101 : ℝ)) ≤ 1 / z := by
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < z + 1 := by linarith
  have hsq : 0 < (z + 1) ^ 2 := by positivity
  have he : 1 / ℓ ^ (1 / 200 : ℝ) ≤ 1 / (8 * (z + 1) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hl200
  have hinvM : 1 / M ≤ 1 / (4 * (z + 1) ^ 2) := one_div_le_one_div_of_le (by positivity) hM
  have hzz : z * (z + 1) ≤ (z + 1) ^ 2 := by nlinarith
  have hzz' : z ≤ (z + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt he (one_div_lt_one_div_of_lt hz0 ?_)
    nlinarith
  · calc 1 / M + 1 / ℓ ^ (1 / 200 : ℝ) ≤ 1 / (4 * (z + 1) ^ 2) + 1 / (8 * (z + 1) ^ 2) :=
          add_le_add hinvM he
      _ = 3 / (8 * (z + 1) ^ 2) := by field_simp; ring
      _ ≤ 2 / (z * (z + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · have h3M : 1 / (3 * M) ≤ 1 / (12 * (z + 1) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc 1 / (3 * M) + 1 / ℓ ^ (1 / 200 : ℝ) ≤ 1 / (12 * (z + 1) ^ 2) + 1 / (8 * (z + 1) ^ 2) :=
          add_le_add h3M he
      _ = 5 / (24 * (z + 1) ^ 2) := by field_simp; ring
      _ ≤ 1 / (6 * z) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [Real.rpow_neg hℓ0.le, ← one_div]
    exact one_div_le_one_div_of_le hz0 (by linarith)

/-- `exp((log 4 + 4) X) ≤ 2^(M/z/2)`. -/
private lemma asym_C (z M X Y : ℝ) (hz : 1 ≤ z) (hMpos : 0 < M) (hXM : X ≤ M / Y ^ 13)
    (hY13pos : 0 < Y ^ 13) (hY : 4 * z * (Real.log 4 + 4) ≤ Y ^ 13) :
    Real.exp ((Real.log 4 + 4) * X) ≤ 2 ^ (M / z / 2) := by
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hz0 : 0 < z := by linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (Real.log 4 + 4) * X ≤ (Real.log 4 + 4) * (M / Y ^ 13) :=
    mul_le_mul_of_nonneg_left hXM (by linarith)
  have h2 : (Real.log 4 + 4) * (M / Y ^ 13) ≤ M / (4 * z) := by
    rw [mul_div_assoc', div_le_div_iff₀ hY13pos (by positivity)]
    have := mul_le_mul_of_nonneg_left hY hMpos.le
    nlinarith
  have h3 : M / (4 * z) ≤ Real.log 2 * (M / z / 2) := by
    have h0 : 0 ≤ M / z / 2 := by positivity
    have : M / (4 * z) = (1 / 2) * (M / z / 2) := by field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hlog2 h0
  linarith

/-- The bound on the first family of minor arcs. -/
private lemma asym_D (N ℓ Y M X V w : ℝ) (hℓ0 : 0 < ℓ) (hℓ1 : 1 ≤ ℓ) (hY0 : 0 < Y)
    (hN : 0 < N) (hX : X = N / Y ^ 14) (hMge : N / Y ≤ M) (hVge : N / Y ^ 6 ≤ V)
    (hw_ge : V / 4 ≤ w + 1) (hY13 : Y ^ 13 * Y ^ 13 ≤ N) (hYℓ : 384 * ℓ ^ 3 ≤ Y) :
    Real.exp ((Real.log 4 + 4) * X) * Real.exp (-(M / ℓ * (w + 1) ^ 2 / N ^ 2)) ≤ 1 / 8 := by
  have hlog4 : Real.log 4 + 4 ≤ 6 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9]
  have hlog8 : Real.log 8 ≤ 3 := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9]
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
    linarith
  have hY13pos : 0 < Y ^ 13 := pow_pos hY0 13
  have hY6pos : 0 < Y ^ 6 := pow_pos hY0 6
  have hY13ge : Y ≤ Y ^ 13 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 13 := pow_le_pow_right₀ hY1 (by norm_num)
  have hℓ3 : ℓ ≤ ℓ ^ 3 := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ1 (by norm_num)
  rw [← Real.exp_add, show (1 : ℝ) / 8 = Real.exp (-Real.log 8) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  apply Real.exp_le_exp.mpr
  set Q := N / Y ^ 13 with hQ
  have hQpos : 0 < Q := by positivity
  have hw4 : N / (4 * Y ^ 6) ≤ w + 1 := by
    have : N / (4 * Y ^ 6) = N / Y ^ 6 / 4 := by field_simp
    linarith
  have hw4pos : 0 < N / (4 * Y ^ 6) := by positivity
  have hsq : (N / (4 * Y ^ 6)) ^ 2 ≤ (w + 1) ^ 2 := pow_le_pow_left₀ hw4pos.le hw4 2
  have hT : Q / (16 * ℓ) ≤ M / ℓ * (w + 1) ^ 2 / N ^ 2 := by
    calc Q / (16 * ℓ) = (N / Y) / ℓ * (N / (4 * Y ^ 6)) ^ 2 / N ^ 2 := by
          rw [hQ]; field_simp; ring
      _ ≤ M / ℓ * (w + 1) ^ 2 / N ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul (div_le_div_of_nonneg_right hMge hℓ0.le) hsq (by positivity)
            (div_nonneg (le_trans (by positivity) hMge) hℓ0.le)
  have hXQ : (Real.log 4 + 4) * X ≤ Q / (32 * ℓ) := by
    rw [hX, show N / Y ^ 14 = Q / Y by rw [hQ]; field_simp]
    rw [mul_div_assoc', div_le_div_iff₀ hY0 (by positivity)]
    have : (Real.log 4 + 4) * (32 * ℓ) ≤ Y := by nlinarith
    nlinarith
  have hQbig : 96 * ℓ ≤ Q := by
    rw [hQ, le_div_iff₀ hY13pos]
    have : 96 * ℓ ≤ Y ^ 13 := by nlinarith
    nlinarith
  have : Q / (32 * ℓ) - Q / (16 * ℓ) = -(Q / (32 * ℓ)) := by field_simp; ring
  have h3 : 3 ≤ Q / (32 * ℓ) := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- The condition on prime powers in the circle method. -/
private lemma asym_E (N ℓ Y M X V w W : ℝ) (hℓ0 : 0 < ℓ) (hY0 : 0 < Y)
    (hN : 0 < N) (hX : X = N / Y ^ 14) (hMge : N / Y ≤ M) (hVge : N / Y ^ 6 ≤ V)
    (hw_ge : V / 4 ≤ w + 1) (hYℓ : 384 * ℓ ^ 3 ≤ Y)
    (hℓ100 : ℓ ^ (1 / 100 : ℝ) ≤ ℓ) (hW : W ≤ 3 * ℓ) :
    4 * W * ℓ * N ^ 2 * X ≤ 1 / (2 * ℓ ^ (1 / 100 : ℝ)) * M * (w + 1) ^ 2 := by
  have hY13pos : 0 < Y ^ 13 := pow_pos hY0 13
  have hY6pos : 0 < Y ^ 6 := pow_pos hY0 6
  have hw4 : N / (4 * Y ^ 6) ≤ w + 1 := by
    have : N / (4 * Y ^ 6) = N / Y ^ 6 / 4 := by field_simp
    linarith
  have hw4pos : 0 < N / (4 * Y ^ 6) := by positivity
  have hsq : (N / (4 * Y ^ 6)) ^ 2 ≤ (w + 1) ^ 2 := pow_le_pow_left₀ hw4pos.le hw4 2
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMge
  have hR : N ^ 3 / (32 * ℓ * Y ^ 13) ≤ 1 / (2 * ℓ ^ (1 / 100 : ℝ)) * M * (w + 1) ^ 2 := by
    calc N ^ 3 / (32 * ℓ * Y ^ 13) = 1 / (2 * ℓ) * (N / Y) * (N / (4 * Y ^ 6)) ^ 2 := by
          field_simp; ring
      _ ≤ 1 / (2 * ℓ ^ (1 / 100 : ℝ)) * M * (w + 1) ^ 2 := by
          apply mul_le_mul _ hsq (by positivity) (by positivity)
          apply mul_le_mul _ hMge (by positivity) (by positivity)
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hL : 4 * W * ℓ * N ^ 2 * X ≤ 12 * ℓ ^ 2 * N ^ 3 / Y ^ 14 := by
    rw [hX]
    have h1 : 4 * W * ℓ * N ^ 2 * (N / Y ^ 14) ≤ 4 * (3 * ℓ) * ℓ * N ^ 2 * (N / Y ^ 14) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hℓ0.le
      linarith
    calc 4 * W * ℓ * N ^ 2 * (N / Y ^ 14) ≤ 4 * (3 * ℓ) * ℓ * N ^ 2 * (N / Y ^ 14) := h1
      _ = 12 * ℓ ^ 2 * N ^ 3 / Y ^ 14 := by ring
  refine hL.trans (le_trans ?_ hR)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 12 * ℓ ^ 2 * (32 * ℓ) ≤ Y := by nlinarith
  have h2 : 12 * ℓ ^ 2 * (32 * ℓ * Y ^ 13) ≤ Y ^ 14 := by
    rw [show Y ^ 14 = Y * Y ^ 13 by ring]
    calc 12 * ℓ ^ 2 * (32 * ℓ * Y ^ 13) = (12 * ℓ ^ 2 * (32 * ℓ)) * Y ^ 13 := by ring
      _ ≤ Y * Y ^ 13 := mul_le_mul_of_nonneg_right h1 hY13pos.le
  have hN3 : 0 ≤ N ^ 3 := by positivity
  calc 12 * ℓ ^ 2 * N ^ 3 * (32 * ℓ * Y ^ 13) = N ^ 3 * (12 * ℓ ^ 2 * (32 * ℓ * Y ^ 13)) := by
        ring
    _ ≤ N ^ 3 * Y ^ 14 := mul_le_mul_of_nonneg_left h2 hN3

/-- The numerical facts used to run the source's Proposition 1 at scale `N`. -/
private lemma asym (z : ℕ) (hz : 1 ≤ z) : ∀ᶠ N : ℕ in Filter.atTop,
    144 ≤ N ∧ Real.sqrt N ≤ Mof N ∧ Mof N ≤ N ∧
    (2 * wof N + 1 : ℝ) ≤ (Mof N : ℝ) * (N : ℝ) ^ (-(5 / LL N)) ∧
    2 * wof N ≤ Mof N ∧ wof N + 1 ≤ N ∧
    1 / Real.log N ^ (1 / 200 : ℝ) < 1 / z ∧
    1 / (Mof N : ℝ) + 1 / Real.log N ^ (1 / 200 : ℝ) ≤ 2 / ((z : ℝ) * (z + 1)) ∧
    1 / (3 * (Mof N : ℝ)) + 1 / Real.log N ^ (1 / 200 : ℝ) ≤ 1 / (6 * z) ∧
    Real.log N ^ (-(1 / 101 : ℝ)) ≤ 1 / z ∧ 4 * (z : ℝ) ≤ Mof N ∧
    Xof N ≤ Mof N / Real.log N ^ (1 / 100 : ℝ) ∧ 0 ≤ Xof N ∧
    Real.exp ((Real.log 4 + 4) * Xof N) ≤ 2 ^ ((Mof N : ℝ) / z / 2) ∧
    Real.exp ((Real.log 4 + 4) * Xof N) *
      Real.exp (-((Mof N : ℝ) / Real.log N * ((wof N : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)) ≤ 1 / 8 ∧
    4 * (Wof N : ℝ) * Real.log N * (N : ℝ) ^ 2 * Xof N ≤
      1 / (2 * Real.log N ^ (1 / 100 : ℝ)) * Mof N * ((wof N : ℝ) + 1) ^ 2 ∧
    1 ≤ Wof N ∧ 2 * LL N ≤ Wof N := by
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  filter_upwards [growth 384, growth (4 * z * (Real.log 4 + 4)), LL_large 26, log_large 2,
    rpow_log_large (1 / 200) (by norm_num) (8 * ((z : ℝ) + 1) ^ 2),
    rpow_log_large (1 / 101) (by norm_num) ((z : ℝ) + 1),
    Filter.eventually_ge_atTop 144] with N hY hYz hL hl2 hl200 hl101 hN144
  set ℓ := Real.log N with hℓ
  set L := LL N with hLdef
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hL0 : 0 < L := by linarith
  set Y := (N : ℝ) ^ (1 / L) with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hN _
  have hℓ31 : (1 : ℝ) ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
  have hY384 : 384 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hpow : ∀ a : ℕ, (N : ℝ) ^ ((a : ℝ) / L) = Y ^ a := by
    intro a
    rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]; congr 1; ring
  have hsub : ∀ a : ℕ, (N : ℝ) ^ (1 - (a : ℝ) / L) = N / Y ^ a := by
    intro a
    rw [Real.rpow_sub hN, Real.rpow_one, hpow]
  have hneg : (N : ℝ) ^ (-(5 / L)) = 1 / Y ^ 5 := by
    rw [Real.rpow_neg hN.le, show (5 : ℝ) / L = ((5 : ℕ) : ℝ) / L by norm_num, hpow, one_div]
  have hY26 : Y ^ 26 ≤ N := by
    rw [← hpow 26]
    calc (N : ℝ) ^ (((26 : ℕ) : ℝ) / L) ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [div_le_one hL0]; push_cast; linarith
      _ = N := Real.rpow_one _
  have hY13 : Y ^ 13 * Y ^ 13 ≤ N := by rw [← pow_add]; exact hY26
  have hY13ge : Y ≤ Y ^ 13 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 13 := pow_le_pow_right₀ hY1 (by norm_num)
  have hMrdef : (N : ℝ) ^ (1 - 1 / L) = N / Y := by
    have := hsub 1; push_cast at this; rw [this, pow_one]
  have hMof : Mof N = ⌈(N : ℝ) / Y⌉₊ := by rw [Mof, ← hLdef, hMrdef]
  have hMge : (N : ℝ) / Y ≤ Mof N := by rw [hMof]; exact Nat.le_ceil _
  have hMN : Mof N ≤ N := by rw [hMof]; exact Nat.ceil_le.mpr (div_le_self hN.le hY1)
  have hMle : (Mof N : ℝ) ≤ N := by exact_mod_cast hMN
  have hX : Xof N = N / Y ^ 14 := by
    unfold Xof; rw [← hLdef, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, hsub]
  set V := (Mof N : ℝ) * (N : ℝ) ^ (-(5 / L)) with hVdef
  have hV : V = Mof N / Y ^ 5 := by rw [hVdef, hneg]; ring
  have hVge : N / Y ^ 6 ≤ V := by
    rw [hV, show (N : ℝ) / Y ^ 6 = (N / Y) / Y ^ 5 by field_simp]
    exact div_le_div_of_nonneg_right hMge (by positivity)
  have hV2 : 2 ≤ V := by
    refine le_trans ?_ hVge
    rw [le_div_iff₀ (by positivity)]
    have h20 : (2 : ℝ) ≤ Y ^ 20 := by
      calc (2 : ℝ) ≤ Y := by linarith
        _ = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ 20 := pow_le_pow_right₀ hY1 (by norm_num)
    calc 2 * Y ^ 6 ≤ Y ^ 20 * Y ^ 6 := mul_le_mul_of_nonneg_right h20 (by positivity)
      _ = Y ^ 26 := by rw [← pow_add]
      _ ≤ N := hY26
  have hwdef : wof N = ⌊(V - 1) / 2⌋₊ := by rw [wof, hVdef, ← hLdef]
  have hw1 : (2 * wof N + 1 : ℝ) ≤ V := by
    have := Nat.floor_le (show 0 ≤ (V - 1) / 2 by linarith)
    rw [← hwdef] at this; linarith
  have hw_ge : V / 4 ≤ (wof N : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((V - 1) / 2)
    rw [← hwdef] at this; linarith
  have hℓ100 : ℓ ^ (1 / 100 : ℝ) ≤ ℓ := by
    calc ℓ ^ (1 / 100 : ℝ) ≤ ℓ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
      _ = ℓ := Real.rpow_one ℓ
  have hℓ100pos : 0 < ℓ ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hzℓ : (z : ℝ) + 1 ≤ ℓ := by
    calc (z : ℝ) + 1 ≤ ℓ ^ (1 / 101 : ℝ) := hl101
      _ ≤ ℓ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
      _ = ℓ := Real.rpow_one ℓ
  have hWge : 2 * L ≤ Wof N := by rw [Wof, ← hLdef]; exact Nat.le_ceil _
  have hWle : (Wof N : ℝ) ≤ 2 * L + 1 := by
    rw [Wof, ← hLdef]; exact (Nat.ceil_lt_add_one (by linarith)).le
  have hLℓ : L ≤ ℓ := by
    rw [hLdef, LL, ← hℓ]
    have := Real.log_le_sub_one_of_pos hℓ0; linarith
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9⟩ :=
    asym_A N Y ℓ (Mof N) (Xof N) V (wof N) z hN hY0 hℓ1 hY hzℓ hzR hY26 hMge hMle hX hV
      hw1 hℓ100 hℓ100pos
  obtain ⟨hB1, hB2, hB3, hB4⟩ := asym_B z (Mof N) ℓ hzR hA5 hℓ0 hl200 hl101
  have hYz13 : 4 * (z : ℝ) * (Real.log 4 + 4) ≤ Y ^ 13 := by
    have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h0 : 0 ≤ 4 * (z : ℝ) * (Real.log 4 + 4) := by positivity
    have : 4 * (z : ℝ) * (Real.log 4 + 4) ≤ 4 * z * (Real.log 4 + 4) * ℓ ^ 3 :=
      le_mul_of_one_le_right h0 hℓ31
    linarith
  refine ⟨hN144, hA1, hMN, hw1, by exact_mod_cast hA2, by exact_mod_cast hA3, hB1, hB2, hB3, hB4,
    hA4, hA6, hA7, asym_C z (Mof N) (Xof N) Y hzR (by linarith [pow_pos hY0 13]) hA9
      (pow_pos hY0 13) hYz13,
    asym_D N ℓ Y (Mof N) (Xof N) V (wof N) hℓ0 hℓ1 hY0 hN hX hMge hVge hw_ge hY13 hY,
    asym_E N ℓ Y (Mof N) (Xof N) V (wof N) (Wof N) hℓ0 hY0 hN hX hMge hVge hw_ge hY
      hℓ100 (by linarith), ?_, hWge⟩
  have : (1 : ℝ) ≤ Wof N := by linarith
  exact_mod_cast this

/-- The main proposition at one scale: a large, regular set in `[N^(1 - 1/log log N), N]` has a
subset with reciprocal sum `1/d` for some `d ∈ [y, z]`. -/
private lemma main_prop (y z : ℕ) (hy : 1 ≤ y) (hyz : y ≤ z) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ,
      (∀ n ∈ A, (N : ℝ) ^ (1 - 1 / LL N) ≤ n ∧ n ≤ N) →
      2 / (y : ℝ) + Real.log N ^ (-(1 / 200 : ℝ)) ≤ rs A →
      (∀ n ∈ A, ∃ d₁ d₂ : ℕ, y ≤ d₁ ∧ 4 * d₁ ≤ d₂ ∧ d₂ ≤ z ∧ d₁ ∣ n ∧ d₂ ∣ n) →
      (∀ n ∈ A, ∀ q ∈ ppf n, (q : ℝ) ≤ (N : ℝ) ^ (1 - 14 / LL N)) →
      (∀ n ∈ A, 99 / 100 * LL N ≤ n.primeFactors.card ∧
        (n.primeFactors.card : ℝ) ≤ 2 * LL N) →
      ∃ S ⊆ A, ∃ d : ℕ, y ≤ d ∧ d ≤ z ∧ ∑ n ∈ S, (1 : ℚ) / n = 1 / d := by
  have hz : 1 ≤ z := le_trans hy hyz
  filter_upwards [asym z hz, pruning, dichotomy] with N hasym hprune hdich
  intro A hA hRA hdiv hpp hω
  obtain ⟨h144, hsqrt, hMN, hwV, hwM, hwN, he1, he2, he3, h101, h4z, hXM, hX0, hexp2, hm1,
    hloc, hW1, hW2⟩ := hasym
  set M := Mof N with hMdef
  set w := wof N with hwdef
  set X := Xof N with hXdef
  set W := Wof N with hWdef
  set e := 1 / Real.log N ^ (1 / 200 : ℝ) with hedef
  set c := Real.log N ^ (-(1 / 100 : ℝ)) with hcdef
  set η := 1 / (2 * Real.log N ^ (1 / 100 : ℝ)) with hηdef
  have hlogN : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (144 : ℝ) ≤ N := by exact_mod_cast h144
    linarith
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hMR : (4 : ℝ) * z ≤ M := h4z
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have hMRpos : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hzM : (z : ℝ) ≤ M := by linarith
  have hAM : ∀ n ∈ A, M ≤ n ∧ n ≤ N := fun n hn =>
    ⟨by rw [hMdef, Mof]; exact Nat.ceil_le.mpr (hA n hn).1, (hA n hn).2⟩
  have hppA : ∀ q ∈ ppA A, (q : ℝ) ≤ X := by
    intro q hq
    obtain ⟨n, hn, hqn⟩ := Finset.mem_biUnion.mp hq
    exact hpp n hn q hqn
  have he_eq : Real.log N ^ (-(1 / 200 : ℝ)) = e := by
    rw [hedef, Real.rpow_neg (by linarith), inv_eq_one_div]
  have hωD : ∀ D ⊆ A, ∀ n ∈ D, 99 / 100 * LL N ≤ n.primeFactors.card ∧
      (n.primeFactors.card : ℝ) ≤ 2 * LL N := fun D hD n hn => hω n (hD hn)
  -- pruning inside `A`
  have hpr : ∀ D ⊆ A, ∀ k : ℕ, 1 ≤ k → k ≤ z → 2 / (k : ℝ) + e ≤ rs D →
      ∃ D' ⊆ D, 2 / (k : ℝ) - 1 / M ≤ rs D' ∧ rs D' < 2 / k ∧
        ∀ q ∈ ppA D', c ≤ rsq D' q := by
    intro D hD k hk1 hkz hrs
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkzR : (k : ℝ) ≤ z := by exact_mod_cast hkz
    refine hprune M D (2 / k) hsqrt (fun n hn => hAM n (hD hn)) ?_ hrs
      (fun q hq => (hppA q (ppA_mono hD hq)).trans hXM)
    have : 1 / (z : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (by linarith) hkzR
    rw [show 2 / Real.log N ^ (1 / 200 : ℝ) = 2 * e by rw [hedef]; ring,
      show (2 : ℝ) / k = 2 * (1 / k) by ring]
    linarith
  -- the circle method inside `A`
  have hcirc : ∀ D ⊆ A, ∀ k : ℕ, 1 ≤ k → k ≤ z → 2 / (k : ℝ) - 1 / M ≤ rs D →
      rs D < 2 / k → (∃ n ∈ D, k ∣ n) → GoodIntervals D M w η (M / Real.log N) →
      ∃ S ⊆ D, ∑ n ∈ S, (1 : ℚ) / n = 1 / k := by
    intro D hD k hk1 hkz h1 h2 hkD hgood
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkzR : (k : ℝ) ≤ z := by exact_mod_cast hkz
    have hMz : (M : ℝ) / z ≤ M * (2 / k - 1 / M) := by
      rw [mul_sub, mul_one_div_cancel hMRpos.ne']
      have h1 : (M : ℝ) / z ≤ M / k * 1 := by
        rw [mul_one]; exact div_le_div_of_nonneg_left hMRpos.le (by linarith) hkzR
      have h2 : (M : ℝ) / z ≥ 1 := by rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
      have : (M : ℝ) * (2 / k) = 2 * (M / k) := by ring
      linarith
    refine circle_apply D M N k w W η (M / Real.log N) X hMpos (fun n hn => hAM n (hD hn)) hk1
      h144 h1 h2 hkD hwM hwN hX0 (fun q hq => hppA q (ppA_mono hD hq)) ?_ ?_ hm1 hW1 ?_ hloc
      hgood
    · have : (4 : ℝ) ≤ M / z := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    · exact hexp2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    · intro n hn
      have h := (hω n (hD hn)).2
      have : (n.primeFactors.card : ℝ) ≤ W := h.trans hW2
      exact_mod_cast this
  -- lower bound for the dichotomy
  have hR101 : ∀ k : ℕ, 1 ≤ k → k ≤ z → ∀ D : Finset ℕ, 2 / (k : ℝ) - 1 / M ≤ rs D →
      Real.log N ^ (-(1 / 101 : ℝ)) ≤ rs D := by
    intro k hk1 hkz D hD
    have hkzR : (k : ℝ) ≤ z := by exact_mod_cast hkz
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h1 : 2 / (z : ℝ) ≤ 2 / k := div_le_div_of_nonneg_left (by norm_num) (by linarith) hkzR
    have h2 : 1 / (M : ℝ) ≤ 1 / z := one_div_le_one_div_of_le (by linarith) hzM
    have h3 : 2 / (z : ℝ) = 1 / z + 1 / z := by ring
    linarith
  have harith : ∀ k : ℕ, 1 ≤ k → k < z → 2 / ((k : ℝ) + 1) + e ≤ 2 / (k : ℝ) - 1 / M := by
    intro k hk1 hkz
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkzR : (k : ℝ) + 1 ≤ z := by exact_mod_cast hkz
    have h1 : 2 / ((z : ℝ) * (z + 1)) ≤ 2 / (k : ℝ) - 2 / ((k : ℝ) + 1) := by
      rw [show 2 / (k : ℝ) - 2 / ((k : ℝ) + 1) = 2 / ((k : ℝ) * (k + 1)) by field_simp; ring]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    linarith
  have hposk : ∀ k : ℕ, 1 ≤ k → k ≤ z → 0 < 2 / (k : ℝ) - 1 / M := by
    intro k hk1 hkz
    have hkzR : (k : ℝ) ≤ z := by exact_mod_cast hkz
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h1 : 2 / (z : ℝ) ≤ 2 / k := div_le_div_of_nonneg_left (by norm_num) (by linarith) hkzR
    have h2 : 1 / (M : ℝ) ≤ 1 / z := one_div_le_one_div_of_le (by linarith) hzM
    have h3 : 0 < 1 / (z : ℝ) := by positivity
    have h4 : 2 / (z : ℝ) = 2 * (1 / z) := by ring
    linarith
  -- `y ≤ z / 4`
  have hApos : 0 < rs A := by
    have : 0 < Real.log N ^ (-(1 / 200 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 < 2 / (y : ℝ) := by positivity
    linarith
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [rs] at hApos
  have hyz4 : y ≤ z / 4 := by
    obtain ⟨n, hn⟩ := hAne
    obtain ⟨d₁, d₂, h1, h2, h3, -, -⟩ := hdiv n hn
    omega
  -- the first chain
  refine chain y (z / 4) M A e c _ hyz4 ?_ ?_ ?_ ?_ ?_ A subset_rfl (by rw [← he_eq]; exact hRA)
  · intro n hn
    obtain ⟨d₁, d₂, h1, h2, h3, h4, -⟩ := hdiv n hn
    exact ⟨d₁, h1, by omega, h4⟩
  · intro D hD k hk1 hk2 hrs
    exact hpr D hD k (by omega) (by omega) hrs
  · intro k hk1 hk2
    exact harith k (by omega) (by omega)
  · intro k hk1 hk2
    exact hposk k (by omega) (by omega)
  · intro k hk1 hk2 D' hD'A h1 h2 h3 hkD' hinv
    have hk1' : 1 ≤ k := by omega
    have hkz : k ≤ z := by omega
    obtain ⟨hd1, hd2⟩ := hdich M D' hsqrt (fun n hn => hAM n (hD'A hn)) (hωD D' hD'A)
      (hR101 k hk1' hkz D' h1) h3
    rcases hd2 with ⟨B, hBD', hBrs, hBsum⟩ | hgood
    · -- second chain over `[4k, z]`
      have hBA : B ⊆ A := hBD'.trans hD'A
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1'
      have hkzR : (k : ℝ) ≤ z := by exact_mod_cast hkz
      refine chain (4 * k) z M B e c _ (by omega) ?_ ?_ ?_ ?_ ?_ B subset_rfl ?_
      · intro n hn
        obtain ⟨d₁, d₂, h1, h2, h3, h4, h5⟩ := hdiv n (hBA hn)
        have hd1k : k ≤ d₁ := by
          by_contra hlt
          exact hinv n (hBD' hn) d₁ h1 (by omega) h4
        exact ⟨d₂, by omega, h3, h5⟩
      · intro D hD k' hk1 hk2 hrs
        exact hpr D (hD.trans hBA) k' (by omega) hk2 hrs
      · intro k' hk1 hk2
        exact harith k' (by omega) hk2
      · intro k' hk1 hk2
        exact hposk k' (by omega) hk2
      · intro k' hk1 hk2 D'' hD''B h1' h2' h3' hkD'' _
        have hD''A : D'' ⊆ A := hD''B.trans hBA
        have hsum : ∑ q ∈ ppA D'', (1 : ℝ) / q ≤ 2 / 3 * LL N :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (ppA_mono hD''B)
            (fun _ _ _ => by positivity)) hBsum
        have hgood := (hdich M D'' hsqrt (fun n hn => hAM n (hD''A hn)) (hωD D'' hD''A)
          (hR101 k' (by omega) hk2 D'' h1') h3').1 hsum w hwV
        obtain ⟨S, hSD, hS⟩ := hcirc D'' hD''A k' (by omega) hk2 h1' h2' hkD'' hgood
        exact ⟨S, hSD.trans hD''A, k', by omega, hk2, hS⟩
      · -- `R(B) ≥ 2/(4k) + e`
        have h6 : 1 / (3 * (M : ℝ)) + e ≤ 1 / (6 * k) := by
          refine he3.trans ?_
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have : 2 / (((4 * k : ℕ) : ℝ)) = 1 / (2 * k) := by push_cast; field_simp; ring
        rw [this]
        have h7 : rs D' / 3 ≤ rs B := hBrs
        have h8 : (2 / (k : ℝ) - 1 / M) / 3 = 1 / (2 * k) + (1 / (6 * k) - 1 / (3 * M)) := by
          field_simp; ring
        linarith
    · obtain ⟨S, hSD, hS⟩ := hcirc D' hD'A k hk1' hkz h1 h2 hkD' (hgood w hwV)
      exact ⟨S, hSD.trans hD'A, k, hk1, hkz, hS⟩

/-! ### A sieve with finitely many primes -/

/-- The integers in `[1, N]` divisible by no prime of `S`. -/
private def sifted (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => ∀ p ∈ S, ¬ p ∣ n

private lemma sifted_insert (S : Finset ℕ) (p N : ℕ) (hp : p.Prime) (hpS : p ∉ S)
    (hS : ∀ q ∈ S, q.Prime) :
    (sifted (insert p S) N).card + (sifted S (N / p)).card = (sifted S N).card := by
  classical
  have hsplit : sifted S N = sifted (insert p S) N ∪ (sifted S N).filter (fun n => p ∣ n) := by
    ext n
    simp only [sifted, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hpn : p ∣ n
      · exact Or.inr ⟨⟨h1, h2⟩, hpn⟩
      · exact Or.inl ⟨h1, fun q hq => hq.elim (fun h => h ▸ hpn) (h2 q)⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩)
      · exact ⟨h1, fun q hq => h2 q (Or.inr hq)⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint (sifted (insert p S) N) ((sifted S N).filter (fun n => p ∣ n)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [sifted, Finset.mem_filter, Finset.mem_insert] at h1 h2
    exact h1.2 p (Or.inl rfl) h2.2
  have hbij : ((sifted S N).filter (fun n => p ∣ n)).card = (sifted S (N / p)).card := by
    refine Finset.card_bij' (fun n _ => n / p) (fun m _ => p * m) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [sifted, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
      obtain ⟨m, rfl⟩ := h4
      rw [Nat.mul_div_cancel_left m hp.pos]
      refine ⟨⟨?_, ?_⟩, fun q hq hqm => h3 q hq (dvd_mul_of_dvd_right hqm p)⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
    · intro m hm
      simp only [sifted, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨⟨by nlinarith [hp.pos], ?_⟩, fun q hq hqpm => ?_⟩, dvd_mul_right p m⟩
      · have := (Nat.le_div_iff_mul_le hp.pos).mp h2; linarith [mul_comm p m]
      · have hqp : q ≠ p := fun h => hpS (h ▸ hq)
        rcases (Nat.Prime.dvd_mul (hS q hq)).mp hqpm with h | h
        · exact hqp ((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp h)
        · exact h3 q hq h
    · intro n hn
      simp only [sifted, Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro m _
      exact Nat.mul_div_cancel_left m hp.pos
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hbij]

/-- Legendre's sieve with finitely many primes: `|#sifted - N ∏ (1 - 1/p)| ≤ 3^|S|`. -/
private lemma sifted_approx (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∀ N : ℕ, |((sifted S N).card : ℝ) - N * ∏ p ∈ S, (1 - 1 / (p : ℝ))| ≤ 3 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro N
    simp [sifted]
  | insert p S hpS ih =>
    intro N
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hrec := sifted_insert S p N hp hpS hS'
    have h1 := ih hS' N
    have h2 := ih hS' (N / p)
    rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS, pow_succ]
    set Pr := ∏ q ∈ S, (1 - 1 / (q : ℝ)) with hPr
    have hPr0 : 0 ≤ Pr := Finset.prod_nonneg fun q hq => by
      have := (hS' q hq).two_le
      have : (2 : ℝ) ≤ q := by exact_mod_cast this
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hPr1 : Pr ≤ 1 := Finset.prod_le_one₀ (fun q hq => by
      have := (hS' q hq).two_le
      have : (2 : ℝ) ≤ q := by exact_mod_cast this
      rw [sub_nonneg, div_le_one (by linarith)]; linarith) (fun q _ => by
      have : (0 : ℝ) ≤ 1 / q := by positivity
      linarith)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hfl : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := N) hp.pos
      have h' : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
      rw [div_sub_one hp0.ne', div_le_iff₀ hp0]; linarith
    have hfl' : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      rw [le_div_iff₀ hp0]; exact_mod_cast Nat.div_mul_le_self N p
    have hcast : ((sifted (insert p S) N).card : ℝ) =
        (sifted S N).card - (sifted S (N / p)).card := by
      rw [← hrec]; push_cast; ring
    rw [hcast]
    have h3 : (3 : ℝ) ^ S.card ≥ 1 := one_le_pow₀ (by norm_num)
    rw [abs_le] at h1 h2 ⊢
    constructor
    · have : ((N / p : ℕ) : ℝ) * Pr ≤ (N : ℝ) / p * Pr := mul_le_mul_of_nonneg_right hfl' hPr0
      have e : (N : ℝ) * (Pr * (1 - 1 / p)) = N * Pr - (N : ℝ) / p * Pr := by ring
      nlinarith
    · have : ((N : ℝ) / p - 1) * Pr ≤ ((N / p : ℕ) : ℝ) * Pr := mul_le_mul_of_nonneg_right hfl hPr0
      have e : (N : ℝ) * (Pr * (1 - 1 / p)) = N * Pr - (N : ℝ) / p * Pr := by ring
      nlinarith

/-- `∏ (1 - 1/p) ≤ exp (-∑ 1/p)`. -/
private lemma prod_one_sub_le_exp (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ S, (1 : ℝ) / p) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q _ => ?_)
  · have : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]

/-- Divergence of `∑ 1/p`, in the form of blocks of primes with a large reciprocal sum. -/
private lemma exists_prime_block (a : ℕ) (s : ℝ) :
    ∃ b c : ℕ, a ≤ b ∧ b ≤ c ∧ s ≤ ∑ p ∈ (Finset.Ioc b c).filter Nat.Prime, (1 : ℝ) / p := by
  obtain ⟨u₀, hu₀, hlow⟩ := mertens_lower (1 / 2) (by norm_num) (by norm_num)
  set u : ℝ := max (a : ℝ) u₀ with hu
  have hu₀u : u₀ ≤ u := le_max_right _ _
  have hu1 : 1 < u := lt_of_lt_of_le (by linarith [Real.add_one_le_exp 2]) (hu₀.trans hu₀u)
  -- `lln v → ∞`
  have htend : Filter.Tendsto (fun v : ℝ => lln v) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨v, hv⟩ := (htend.eventually_ge_atTop (2 * s + 1 + lln u)).and
    (Filter.eventually_ge_atTop u) |>.exists
  have h := hlow u v hu₀u hv.2
  obtain ⟨hsum, -⟩ := primeRecip_sub_eq hv.2
  refine ⟨⌊u⌋₊, ⌊v⌋₊, ?_, Nat.floor_mono hv.2, ?_⟩
  · exact Nat.le_floor (le_max_left _ _)
  · rw [← hsum]; linarith [hv.1]

open Classical in
/-- Most integers have two prime factors `p₁ < p₂/4` from a fixed range `[y, z]`. -/
private lemma sieve_choice (δ : ℝ) (hδ : 0 < δ) (y : ℕ) : ∃ z : ℕ, y ≤ z ∧
    ∀ᶠ N : ℕ in Filter.atTop, (((Finset.Icc 1 N).filter fun n => ¬ ∃ d₁ d₂ : ℕ, y ≤ d₁ ∧
      4 * d₁ ≤ d₂ ∧ d₂ ≤ z ∧ d₁ ∣ n ∧ d₂ ∣ n).card : ℝ) ≤ δ / 16 * N := by
  set s := Real.log (64 / δ) with hs
  obtain ⟨b₁, c₁, hyb₁, hbc₁, hP₁⟩ := exists_prime_block y s
  obtain ⟨b₂, c₂, hb₂, hbc₂, hP₂⟩ := exists_prime_block (4 * c₁) s
  set P₁ := (Finset.Ioc b₁ c₁).filter Nat.Prime
  set P₂ := (Finset.Ioc b₂ c₂).filter Nat.Prime
  have hP₁p : ∀ q ∈ P₁, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hP₂p : ∀ q ∈ P₂, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  refine ⟨c₂, by omega, ?_⟩
  set C : ℝ := 3 ^ P₁.card + 3 ^ P₂.card
  filter_upwards [Filter.eventually_ge_atTop ⌈32 * C / δ⌉₊] with N hN
  have hsub : ((Finset.Icc 1 N).filter fun n => ¬ ∃ d₁ d₂ : ℕ, y ≤ d₁ ∧
      4 * d₁ ≤ d₂ ∧ d₂ ≤ c₂ ∧ d₁ ∣ n ∧ d₂ ∣ n) ⊆ sifted P₁ N ∪ sifted P₂ N := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [sifted, Finset.mem_filter, not_and, not_forall, not_not] at h1 h2
    obtain ⟨p₁, hp₁, hp₁n⟩ := h1 hn.1
    obtain ⟨p₂, hp₂, hp₂n⟩ := h2 hn.1
    have hp₁' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
    have hp₂' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
    exact hn.2 ⟨p₁, p₂, by omega, by omega, hp₂'.2, hp₁n, hp₂n⟩
  have hexp : Real.exp (-s) = δ / 64 := by
    rw [hs, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have h1 := sifted_approx P₁ hP₁p N
  have h2 := sifted_approx P₂ hP₂p N
  have hprod1 := (prod_one_sub_le_exp P₁ hP₁p).trans (Real.exp_le_exp.mpr (neg_le_neg hP₁))
  have hprod2 := (prod_one_sub_le_exp P₂ hP₂p).trans (Real.exp_le_exp.mpr (neg_le_neg hP₂))
  rw [hexp] at hprod1 hprod2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNC : 32 * C / δ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hCδ : C ≤ δ / 32 * N := by
    rw [div_le_iff₀ hδ] at hNC; linarith
  rw [abs_le] at h1 h2
  calc _ ≤ ((sifted P₁ N ∪ sifted P₂ N).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (sifted P₁ N).card + (sifted P₂ N).card := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ (N * (δ / 64) + 3 ^ P₁.card) + (N * (δ / 64) + 3 ^ P₂.card) := by
        have a1 : (N : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) ≤ N * (δ / 64) :=
          mul_le_mul_of_nonneg_left hprod1 hN0
        have a2 : (N : ℝ) * ∏ p ∈ P₂, (1 - 1 / (p : ℝ)) ≤ N * (δ / 64) :=
          mul_le_mul_of_nonneg_left hprod2 hN0
        linarith [h1.2, h2.2]
    _ ≤ δ / 16 * N := by linarith

/-! ### The number of prime factors (Turán's estimate) -/

private lemma card_multiples_Icc (N d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 N).filter fun n => d ∣ n).card : ℝ) ≤ N / d := by
  have h := Nat.Ioc_filter_dvd_card_eq_div N d
  rw [show Finset.Icc 1 N = Finset.Ioc 0 N by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  rw [h, le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Nat.div_mul_le_self N d

private lemma card_multiples_Icc_ge (N d : ℕ) (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ (((Finset.Icc 1 N).filter fun n => d ∣ n).card : ℝ) := by
  have h := Nat.Ioc_filter_dvd_card_eq_div N d
  rw [show Finset.Icc 1 N = Finset.Ioc 0 N by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  rw [h]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have := Nat.lt_div_mul_add (a := N) hd
  have h' : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
  rw [div_sub_one hd'.ne', div_le_iff₀ hd']; linarith

/-- `ω(n)` as a sum over the primes up to `N`. -/
private lemma omega_eq_sum (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (n.primeFactors.card : ℝ) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, if p ∣ n then (1 : ℝ) else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Finset.filter_filter]
  congr 1
  ext p
  have hn' := Finset.mem_Icc.mp hn
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hpn, -⟩
    exact ⟨⟨hp.one_lt.le, (Nat.le_of_dvd (by omega) hpn).trans hn'.2⟩, hp, hpn⟩
  · rintro ⟨-, hp, hpn⟩
    exact ⟨hp, hpn, by omega⟩

/-- First moment: `∑_{n ≤ N} ω(n) ≥ N ∑_{p ≤ N} 1/p - N`. -/
private lemma sum_omega_ge (N : ℕ) :
    (N : ℝ) * primeRecip N - N ≤ ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) := by
  set P := (Finset.Icc 1 N).filter Nat.Prime with hP
  rw [Finset.sum_congr rfl fun n hn => omega_eq_sum N n hn, Finset.sum_comm]
  have hrec : primeRecip N = ∑ p ∈ P, (1 : ℝ) / p := by
    unfold primeRecip
    rw [Nat.floor_natCast]
    congr 1
  have hcardP : (P.card : ℝ) ≤ N := by
    have : P.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
  have hterm : ∀ p ∈ P, (N : ℝ) / p - 1 ≤
      ∑ n ∈ Finset.Icc 1 N, if p ∣ n then (1 : ℝ) else 0 := by
    intro p hp
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact card_multiples_Icc_ge N p (Finset.mem_filter.mp hp).2.pos
  calc (N : ℝ) * primeRecip N - N ≤ ∑ p ∈ P, ((N : ℝ) / p - 1) := by
        rw [Finset.sum_sub_distrib, hrec, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have : ∑ i ∈ P, (N : ℝ) * (1 / i) = ∑ i ∈ P, (N : ℝ) / i := by
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        linarith
    _ ≤ _ := Finset.sum_le_sum hterm

/-- Second moment: `∑_{n ≤ N} ω(n)² ≤ N S² + N S` with `S = ∑_{p ≤ N} 1/p`. -/
private lemma sum_omega_sq_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 ≤
      N * primeRecip N ^ 2 + N * primeRecip N := by
  classical
  set P := (Finset.Icc 1 N).filter Nat.Prime with hP
  have hrec : primeRecip N = ∑ p ∈ P, (1 : ℝ) / p := by
    unfold primeRecip
    rw [Nat.floor_natCast]
    congr 1
  have hsq : ∀ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 =
      ∑ p ∈ P, ∑ p' ∈ P, (if p ∣ n ∧ p' ∣ n then (1 : ℝ) else 0) := by
    intro n hn
    rw [omega_eq_sum N n hn, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_comm)]
  have hpair : ∀ p ∈ P, ∀ p' ∈ P, (∑ n ∈ Finset.Icc 1 N,
      (if p ∣ n ∧ p' ∣ n then (1 : ℝ) else 0)) ≤
        N * ((1 : ℝ) / p * (1 / p')) + if p = p' then N * (1 / (p : ℝ)) else 0 := by
    intro p hp p' hp'
    have hpP := (Finset.mem_filter.mp hp).2
    have hp'P := (Finset.mem_filter.mp hp').2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hpp : p = p'
    · subst hpp
      simp only [and_self, ite_true]
      have := card_multiples_Icc N p hpP.pos
      have h0 : (0 : ℝ) ≤ N * (1 / p * (1 / p)) := by positivity
      have hx : (N : ℝ) / p = N * (1 / p) := by ring
      linarith
    · simp only [hpp, ite_false, add_zero]
      have hcop : Nat.Coprime p p' := (Nat.coprime_primes hpP hp'P).mpr hpp
      have hfilt : (Finset.Icc 1 N).filter (fun n => p ∣ n ∧ p' ∣ n) =
          (Finset.Icc 1 N).filter (fun n => p * p' ∣ n) := by
        ext n; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, (dvd_mul_right p p').trans h2, (dvd_mul_left p' p).trans h2⟩
      rw [hfilt]
      have := card_multiples_Icc N (p * p') (Nat.mul_pos hpP.pos hp'P.pos)
      push_cast at this
      calc _ ≤ (N : ℝ) / (p * p') := this
        _ = N * ((1 : ℝ) / p * (1 / p')) := by field_simp
  calc ∑ p ∈ P, ∑ p' ∈ P, ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ p' ∣ n then (1 : ℝ) else 0)
      ≤ ∑ p ∈ P, ∑ p' ∈ P, (N * ((1 : ℝ) / p * (1 / p')) +
          if p = p' then N * (1 / (p : ℝ)) else 0) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => hpair p hp p' hp'
    _ = N * primeRecip N ^ 2 + N * primeRecip N := by
        rw [Finset.sum_congr rfl (fun p _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
        have e1 : ∑ p ∈ P, ∑ p' ∈ P, (N : ℝ) * ((1 : ℝ) / p * (1 / p')) =
            N * primeRecip N ^ 2 := by
          rw [hrec, sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
        have e2 : ∑ p ∈ P, ∑ p' ∈ P, (if p = p' then (N : ℝ) * (1 / (p : ℝ)) else 0) =
            N * primeRecip N := by
          rw [Finset.sum_congr rfl (fun p hp => Finset.sum_ite_eq_of_mem P p _ hp), hrec,
            Finset.mul_sum]
        rw [e1, e2]

/-- `|∑_{p ≤ N} 1/p - log log N| ≤ η log log N + C` for large `N`. -/
private lemma primeRecip_near_LL (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop, |primeRecip N - LL N| ≤ η * LL N + C := by
  obtain ⟨u₁, hu₁, hup⟩ := mertens_upper η hη hη1
  obtain ⟨u₂, hu₂, hlo⟩ := mertens_lower η hη hη1
  set u := max u₁ u₂
  refine ⟨|primeRecip u| + 2 * |lln u| + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ⌈u⌉₊, LL_large 0] with N hN hL0
  have hNu : u ≤ N := (Nat.le_ceil u).trans (by exact_mod_cast hN)
  have h1 := hup u N (le_max_left _ _) hNu
  have h2 := hlo u N (le_max_right _ _) hNu
  have hLN : lln (N : ℝ) = LL N := rfl
  rw [hLN] at h1 h2
  have ha := le_abs_self (primeRecip u)
  have hb := neg_abs_le (primeRecip u)
  have hc := le_abs_self (lln u)
  have hd := neg_abs_le (lln u)
  rw [abs_le]
  constructor <;> nlinarith

/-- Turán's estimate: few `n ≤ N` have `ω(n)` outside `[0.99 log log N, 2 log log N]`. -/
private lemma turan (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in Filter.atTop,
    (((Finset.Icc 1 N).filter fun n => ¬ (99 / 100 * LL N ≤ n.primeFactors.card ∧
      (n.primeFactors.card : ℝ) ≤ 2 * LL N)).card : ℝ) ≤ ε * N := by
  set η := min 1 (ε / 100000) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 100000 := min_le_right _ _
  obtain ⟨C, hC0, hC⟩ := primeRecip_near_LL η hη0 hη1
  have hK : 0 < ε / 4 / (10000 * (2 * C ^ 2 + C + 4)) := by positivity
  filter_upwards [hC, LL_large 1, LL_large (1 / (ε / 4 / (10000 * (2 * C ^ 2 + C + 4))))]
    with N hN hL1 hLbig
  set L := LL N with hLdef
  set S := primeRecip N with hS
  set bad := (Finset.Icc 1 N).filter fun n => ¬ (99 / 100 * L ≤ n.primeFactors.card ∧
      (n.primeFactors.card : ℝ) ≤ 2 * L)
  have hL0 : 0 < L := by linarith
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hcardI : ((Finset.Icc 1 N).card : ℝ) = N := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  -- variance bound
  have hV : ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - L) ^ 2 ≤
      N * ((S - L) ^ 2 + S + 2 * L) := by
    have h1 := sum_omega_sq_le N
    have h2 := sum_omega_ge N
    have hexp : ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - L) ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 -
          2 * L * ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) + N * L ^ 2 := by
      rw [Finset.sum_congr rfl (fun n _ => (by ring : ((n.primeFactors.card : ℝ) - L) ^ 2 =
        (n.primeFactors.card : ℝ) ^ 2 - 2 * L * n.primeFactors.card + L ^ 2)),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, hcardI]
    rw [hexp]
    nlinarith
  -- each bad `n` contributes at least `(L/100)²`
  have hbad : (bad.card : ℝ) * (L / 100) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - L) ^ 2 := by
    calc (bad.card : ℝ) * (L / 100) ^ 2 = ∑ _n ∈ bad, (L / 100) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad, ((n.primeFactors.card : ℝ) - L) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := (Finset.mem_filter.mp hn).2
          rw [not_and_or, not_le, not_le] at hn'
          rcases hn' with h | h
          · nlinarith
          · nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
  -- assemble
  have hSL := abs_le.mp hN
  have hSL2 : (S - L) ^ 2 ≤ 2 * η ^ 2 * L ^ 2 + 2 * C ^ 2 := by
    have : (S - L) ^ 2 ≤ (η * L + C) ^ 2 :=
      sq_le_sq' (by linarith [hSL.1]) (by linarith [hSL.2])
    nlinarith [sq_nonneg (η * L - C)]
  have hSup : S ≤ 2 * L + C := by nlinarith [hSL.2]
  have hmain : (bad.card : ℝ) * (L / 100) ^ 2 ≤
      N * (2 * η ^ 2 * L ^ 2 + 2 * C ^ 2 + 4 * L + C) := by
    calc (bad.card : ℝ) * (L / 100) ^ 2 ≤ N * ((S - L) ^ 2 + S + 2 * L) := hbad.trans hV
      _ ≤ N * (2 * η ^ 2 * L ^ 2 + 2 * C ^ 2 + 4 * L + C) := by
          apply mul_le_mul_of_nonneg_left _ hNR; linarith
  have hL2 : 0 < (L / 100) ^ 2 := by positivity
  have hcard : (bad.card : ℝ) ≤ N * (10000 * (2 * η ^ 2 + (2 * C ^ 2 + C + 4) / L)) := by
    have h1 := (le_div_iff₀ hL2).mpr hmain
    refine h1.trans ?_
    rw [div_le_iff₀ hL2]
    have hL2' : (2 * C ^ 2 + C) ≤ (2 * C ^ 2 + C) * L := le_mul_of_one_le_right (by positivity) hL1
    have e : N * (10000 * (2 * η ^ 2 + (2 * C ^ 2 + C + 4) / L)) * (L / 100) ^ 2 =
        N * (2 * η ^ 2 * L ^ 2 + (2 * C ^ 2 + C + 4) * L) := by field_simp; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hNR
    nlinarith
  have hη2 : 10000 * (2 * η ^ 2) ≤ ε / 2 := by
    have : η ^ 2 ≤ η * (ε / 100000) := by rw [sq]; exact mul_le_mul_of_nonneg_left hηε hη0.le
    nlinarith
  have hLterm : 10000 * ((2 * C ^ 2 + C + 4) / L) ≤ ε / 4 := by
    have hpos : 0 < 10000 * (2 * C ^ 2 + C + 4) := by positivity
    rw [show 10000 * ((2 * C ^ 2 + C + 4) / L) = 10000 * (2 * C ^ 2 + C + 4) / L by ring,
      div_le_iff₀ hL0]
    rw [one_div] at hLbig
    have h1 := mul_le_mul_of_nonneg_left hLbig hK.le
    rw [mul_inv_cancel₀ hK.ne'] at h1
    have h2 : 10000 * (2 * C ^ 2 + C + 4) ≤ ε / 4 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at h1; linarith
    linarith
  calc (bad.card : ℝ) ≤ N * (10000 * (2 * η ^ 2 + (2 * C ^ 2 + C + 4) / L)) := hcard
    _ ≤ N * (ε / 2 + ε / 4) := by
        apply mul_le_mul_of_nonneg_left _ hNR
        rw [mul_add]; linarith
    _ ≤ ε * N := by nlinarith

/-! ### Integers with a large prime power factor -/

/-- Prime powers up to `N` which are not primes are few. -/
private lemma card_nonprime_primePow (N : ℕ) :
    ((Finset.Icc 1 N).filter fun q => IsPrimePow q ∧ ¬ q.Prime).card ≤
      Nat.sqrt N * Nat.log 2 N := by
  classical
  set g : ℕ → ℕ × ℕ := fun q : ℕ => (q.minFac, q.factorization q.minFac)
  have hspec : ∀ q : ℕ, IsPrimePow q → q.minFac ^ q.factorization q.minFac = q :=
    fun q hq => hq.minFac_pow_factorization_eq
  calc ((Finset.Icc 1 N).filter fun q => IsPrimePow q ∧ ¬ q.Prime).card
      ≤ (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)).card := by
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro q hq
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hq
          obtain ⟨⟨hq1, hqN⟩, hpp, hnp⟩ := hq
          have hmin : q.minFac.Prime := Nat.minFac_prime hpp.one_lt.ne'
          have hk := hspec q hpp
          have hk2 : 2 ≤ q.factorization q.minFac := by
            by_contra hlt
            have hk0 : q.factorization q.minFac ≠ 0 := by
              intro h0; rw [h0, pow_zero] at hk; exact hpp.one_lt.ne' hk.symm
            have : q.factorization q.minFac = 1 := by omega
            rw [this, pow_one] at hk
            exact hnp (hk ▸ hmin)
          simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc, g]
          refine ⟨⟨hmin.one_lt.le, ?_⟩, hk2, ?_⟩
          · rw [Nat.le_sqrt]
            calc q.minFac * q.minFac = q.minFac ^ 2 := by ring
              _ ≤ q.minFac ^ q.factorization q.minFac := Nat.pow_le_pow_right hmin.pos hk2
              _ = q := hk
              _ ≤ N := hqN
          · apply Nat.le_log_of_pow_le (by norm_num)
            calc 2 ^ q.factorization q.minFac ≤ q.minFac ^ q.factorization q.minFac :=
                  Nat.pow_le_pow_left hmin.two_le _
              _ = q := hk
              _ ≤ N := hqN
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
          rw [← hspec a ha.2.1, ← hspec b hb.2.1]
          simp only [g, Prod.mk.injEq] at hab
          rw [hab.2, hab.1]
    _ ≤ Nat.sqrt N * Nat.log 2 N := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_left _ (by omega)

/-- `-log(1 - x) ≤ 2x` for `0 ≤ x ≤ 1/2`. -/
private lemma neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : 1 - (1 - x)⁻¹ ≥ -(2 * x) := by
    rw [ge_iff_le, neg_le_sub_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
  linarith

/-- Few integers up to `N` have an exact prime power factor above `N^(1 - 14/log log N)`. -/
private lemma large_pp_count (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in Filter.atTop,
    (((Finset.Icc 1 N).filter fun n => ∃ q ∈ ppf n, Xof N < q).card : ℝ) ≤ ε * N := by
  classical
  set η := min 1 (ε / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 4 := min_le_right _ _
  obtain ⟨u₀, hu₀, hmert⟩ := mertens_upper η hη0 hη1
  have hu₁ : 1 < u₀ := lt_of_lt_of_le (by linarith [Real.add_one_le_exp 2]) hu₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogo : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log N ≤ (ε / 4 * Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (show 0 < ε / 4 * Real.log 2 by positivity)
    filter_upwards [h, Filter.eventually_ge_atTop 1] with N hN hN1
    simp only [Function.comp, Real.norm_eq_abs] at hN
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [abs_of_nonneg (Real.log_nonneg hN1'),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hN
    exact hN
  filter_upwards [LL_large (max 56 (224 / ε)), hlogo, Filter.eventually_ge_atTop ⌈u₀ ^ 4⌉₊,
    Filter.eventually_ge_atTop 2] with N hL hlog hNu hN2
  set L := LL N with hLdef
  set X := Xof N with hXdef
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL56 : 56 ≤ L := le_trans (le_max_left _ _) hL
  have hLε : 224 / ε ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  -- `X ≥ N^(3/4)`
  have hX34 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ X := by
    rw [hXdef, Xof]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [← hLdef]
    have : 14 / L ≤ 1 / 4 := by rw [div_le_iff₀ hL0]; linarith
    linarith
  have hXpos : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hX34
  have hXu : u₀ ≤ X := by
    have hNu' : u₀ ^ 4 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNu)
    have h1 : (u₀ ^ 4) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hNu' (by norm_num)
    have h2 : (u₀ ^ 4) ^ (3 / 4 : ℝ) = u₀ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h3 : u₀ ≤ u₀ ^ 3 := by
      calc u₀ = u₀ ^ 1 := (pow_one _).symm
        _ ≤ u₀ ^ 3 := pow_le_pow_right₀ hu₁.le (by norm_num)
    linarith
  have hXN : X ≤ N := by
    rw [hXdef, Xof]
    calc (N : ℝ) ^ (1 - 14 / LL N) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by
            have : 0 ≤ 14 / LL N := by rw [← hLdef]; positivity
            linarith)
      _ = N := Real.rpow_one _
  set Q := (Finset.Icc 1 N).filter fun q : ℕ => IsPrimePow q ∧ X < (q : ℝ) with hQ
  have hsub : ((Finset.Icc 1 N).filter fun n => ∃ q ∈ ppf n, X < q) ⊆
      Q.biUnion fun q : ℕ => (Finset.Icc 1 N).filter fun n : ℕ => q ∣ n := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, q, hq, hXq⟩ := hn
    have hnI' := Finset.mem_Icc.mp hnI
    have hqn := dvd_of_mem_ppf hq
    rw [Finset.mem_biUnion]
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(isPrimePow_of_mem_ppf hq).one_lt.le,
      (Nat.le_of_dvd (by omega) hqn).trans hnI'.2⟩, isPrimePow_of_mem_ppf hq, hXq⟩,
      Finset.mem_filter.mpr ⟨hnI, hqn⟩⟩
  have hcard1 : (((Finset.Icc 1 N).filter fun n => ∃ q ∈ ppf n, X < q).card : ℝ) ≤
      N * ∑ q ∈ Q, (1 : ℝ) / q := by
    calc _ ≤ ((Q.biUnion fun q : ℕ => (Finset.Icc 1 N).filter fun n : ℕ => q ∣ n).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q, (((Finset.Icc 1 N).filter fun n : ℕ => q ∣ n).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Q, (N : ℝ) / q := Finset.sum_le_sum fun q hq =>
          card_multiples_Icc N q (Finset.mem_filter.mp hq).2.1.pos
      _ = N * ∑ q ∈ Q, (1 : ℝ) / q := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; ring
  -- primes
  have hprimes : ∑ q ∈ Q.filter Nat.Prime, (1 : ℝ) / q ≤ ε / 2 := by
    have hsub2 : Q.filter Nat.Prime ⊆ (Finset.Ioc ⌊X⌋₊ ⌊(N : ℝ)⌋₊).filter Nat.Prime := by
      intro q hq
      simp only [hQ, Finset.mem_filter, Finset.mem_Icc] at hq
      rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
      exact ⟨⟨Nat.floor_lt hXpos.le |>.mpr hq.1.2.2, hq.1.1.2⟩, hq.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity :
      ∀ i ∈ (Finset.Ioc ⌊X⌋₊ ⌊(N : ℝ)⌋₊).filter Nat.Prime, i ∉ Q.filter Nat.Prime →
        (0 : ℝ) ≤ 1 / i)
    obtain ⟨hsum, -⟩ := primeRecip_sub_eq hXN
    rw [← hsum] at h1
    have h2 := hmert X N hXu hXN
    -- `lln N - lln X ≤ 28 / L`
    have hlogX : Real.log X = (1 - 14 / L) * Real.log N := by
      rw [hXdef, Xof, Real.log_rpow hN, ← hLdef]
    have hlogN : 0 < Real.log N := Real.log_pos (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith)
    have hx0 : 0 ≤ 14 / L := by positivity
    have hx1 : 14 / L ≤ 1 / 2 := by rw [div_le_iff₀ hL0]; linarith
    have hdiff : lln N - lln X = -Real.log (1 - 14 / L) := by
      unfold lln
      rw [hlogX, Real.log_mul (by linarith) hlogN.ne']
      ring
    have h3 : lln N - lln X ≤ 28 / L := by
      rw [hdiff]; have := neg_log_one_sub_le hx0 hx1
      have e : 2 * (14 / L) = 28 / L := by ring
      linarith
    have h4 : 28 / L ≤ ε / 8 := by
      rw [div_le_iff₀ hL0]
      have : 224 / ε * ε = 224 := by field_simp
      nlinarith
    have hlln0 : 0 ≤ lln N - lln X := by
      rw [hdiff]
      have : Real.log (1 - 14 / L) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
    calc ∑ q ∈ Q.filter Nat.Prime, (1 : ℝ) / q ≤ primeRecip N - primeRecip X := h1
      _ ≤ (1 + η) * (lln N - lln X) + η := h2
      _ ≤ 2 * (ε / 8) + ε / 4 := by nlinarith
      _ = ε / 2 := by ring
  -- non-prime prime powers
  have hnonprime : ∑ q ∈ Q.filter (fun q => ¬ Nat.Prime q), (1 : ℝ) / q ≤ ε / 4 := by
    have hle : ∀ q ∈ Q.filter (fun q => ¬ Nat.Prime q), (1 : ℝ) / q ≤ 1 / X := by
      intro q hq
      exact one_div_le_one_div_of_le hXpos (Finset.mem_filter.mp
        (Finset.mem_filter.mp hq).1).2.2.le
    have hcardQ : ((Q.filter (fun q => ¬ Nat.Prime q)).card : ℝ) ≤
        Real.sqrt N * (Real.log N / Real.log 2) := by
      have hsub3 : Q.filter (fun q => ¬ Nat.Prime q) ⊆
          (Finset.Icc 1 N).filter fun q => IsPrimePow q ∧ ¬ q.Prime := by
        intro q hq
        simp only [hQ, Finset.mem_filter] at hq ⊢
        exact ⟨hq.1.1, hq.1.2.1, hq.2⟩
      have h1 := (Finset.card_le_card hsub3).trans (card_nonprime_primePow N)
      have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hN.le]
        exact_mod_cast Nat.sqrt_le' N
      have h3 : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
        rw [le_div_iff₀ hlog2, ← Real.log_pow]
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      calc ((Q.filter (fun q => ¬ Nat.Prime q)).card : ℝ) ≤ (Nat.sqrt N * Nat.log 2 N : ℕ) := by
            exact_mod_cast h1
        _ = (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by push_cast; ring
        _ ≤ Real.sqrt N * (Real.log N / Real.log 2) :=
            mul_le_mul h2 h3 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    calc ∑ q ∈ Q.filter (fun q => ¬ Nat.Prime q), (1 : ℝ) / q
        ≤ ∑ _q ∈ Q.filter (fun q => ¬ Nat.Prime q), (1 : ℝ) / X := Finset.sum_le_sum hle
      _ = ((Q.filter (fun q => ¬ Nat.Prime q)).card : ℝ) / X := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Real.sqrt N * (Real.log N / Real.log 2) / (N : ℝ) ^ (3 / 4 : ℝ) := by
          apply div_le_div₀ (by positivity) hcardQ (Real.rpow_pos_of_pos hN _) hX34
      _ ≤ ε / 4 := by
          have hsq : Real.sqrt N = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
          have hsplit : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hN]; norm_num
          rw [hsq, hsplit, div_le_iff₀ (by positivity)]
          have hpos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN _
          have : Real.log N / Real.log 2 ≤ ε / 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [div_le_iff₀ hlog2]; linarith
          calc (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log N / Real.log 2)
              ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (ε / 4 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left this hpos.le
            _ = ε / 4 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
  have hsplitQ : ∑ q ∈ Q, (1 : ℝ) / q = ∑ q ∈ Q.filter Nat.Prime, (1 : ℝ) / q +
      ∑ q ∈ Q.filter (fun q => ¬ Nat.Prime q), (1 : ℝ) / q :=
    (Finset.sum_filter_add_sum_filter_not Q _ _).symm
  calc (((Finset.Icc 1 N).filter fun n => ∃ q ∈ ppf n, Xof N < q).card : ℝ)
      ≤ N * ∑ q ∈ Q, (1 : ℝ) / q := hcard1
    _ ≤ N * (ε / 2 + ε / 4) := by
        apply mul_le_mul_of_nonneg_left _ hN.le; rw [hsplitQ]; linarith
    _ ≤ ε * N := by nlinarith

/-- Few integers up to `N` lie below `N^(1 - 1/log log N)`. -/
private lemma small_count (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in Filter.atTop,
    (((Finset.Icc 1 N).filter fun n : ℕ => (n : ℝ) < (N : ℝ) ^ (1 - 1 / LL N)).card : ℝ) ≤
      ε * N := by
  filter_upwards [growth (1 / ε), LL_large 1, log_large 1] with N hY hL hl
  have hN : (0 : ℝ) < N := by
    by_contra h; push Not at h
    have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [this, Real.log_zero] at hl; linarith
  set L := LL N with hLdef
  have hL0 : 0 < L := by linarith
  set Y := (N : ℝ) ^ (1 / L) with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hN _
  have hY : 1 / ε ≤ Y := by
    have : (1 : ℝ) ≤ Real.log N ^ 3 := one_le_pow₀ hl
    have h1 : 0 ≤ 1 / ε := by positivity
    nlinarith
  have hsub : (N : ℝ) ^ (1 - 1 / L) = N / Y := by
    rw [Real.rpow_sub hN, Real.rpow_one]
  have hfilt : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) < (N : ℝ) ^ (1 - 1 / LL N)) ⊆
      Finset.Icc 1 ⌊(N : ℝ) ^ (1 - 1 / LL N)⌋₊ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_Icc.mpr ⟨hn.1.1, Nat.le_floor hn.2.le⟩
  calc (((Finset.Icc 1 N).filter fun n : ℕ => (n : ℝ) < (N : ℝ) ^ (1 - 1 / LL N)).card : ℝ)
      ≤ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 - 1 / LL N)⌋₊).card := by
        exact_mod_cast Finset.card_le_card hfilt
    _ = ⌊(N : ℝ) ^ (1 - 1 / LL N)⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ (N : ℝ) ^ (1 - 1 / LL N) := Nat.floor_le (Real.rpow_nonneg hN.le _)
    _ = N / Y := by rw [← hLdef, hsub]
    _ ≤ ε * N := by
        rw [div_le_iff₀ hY0]
        have : 1 ≤ ε * Y := by rw [div_le_iff₀ hε] at hY; linarith
        nlinarith

/-- Reduction: in a set of upper density `δ`, at the right scales `N` the elements of
`[1, N]` meeting the conditions of `main_prop` have reciprocal sum bounded below. -/
private lemma reduction (δ : ℝ) (hδ : 0 < δ) :
    ∃ y z : ℕ, 1 ≤ y ∧ y ≤ z ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Set ℕ,
      δ * N ≤ (A ∩ Set.Icc 1 N).ncard →
      ∃ B : Finset ℕ, (B : Set ℕ) ⊆ A ∧
        (∀ n ∈ B, (N : ℝ) ^ (1 - 1 / LL N) ≤ n ∧ n ≤ N) ∧
        2 / (y : ℝ) + Real.log N ^ (-(1 / 200 : ℝ)) ≤ rs B ∧
        (∀ n ∈ B, ∃ d₁ d₂ : ℕ, y ≤ d₁ ∧ 4 * d₁ ≤ d₂ ∧ d₂ ≤ z ∧ d₁ ∣ n ∧ d₂ ∣ n) ∧
        (∀ n ∈ B, ∀ q ∈ ppf n, (q : ℝ) ≤ (N : ℝ) ^ (1 - 14 / LL N)) ∧
        (∀ n ∈ B, 99 / 100 * LL N ≤ n.primeFactors.card ∧
          (n.primeFactors.card : ℝ) ≤ 2 * LL N) := by
  classical
  set y := ⌈16 / δ⌉₊ + 1 with hy
  have hy1 : 1 ≤ y := by omega
  have hyδ : 2 / (y : ℝ) ≤ δ / 8 := by
    have h1 : 16 / δ ≤ (y : ℝ) := by
      rw [hy]; push_cast; linarith [Nat.le_ceil (16 / δ)]
    have hypos : (0 : ℝ) < y := by exact_mod_cast hy1
    rw [div_le_iff₀ hypos]
    rw [div_le_iff₀ hδ] at h1
    linarith
  obtain ⟨z, hyz, hsieve⟩ := sieve_choice δ hδ y
  refine ⟨y, z, hy1, hyz, ?_⟩
  filter_upwards [hsieve, turan (δ / 16) (by positivity), large_pp_count (δ / 16) (by positivity),
    small_count (δ / 16) (by positivity),
    rpow_log_large (1 / 200) (by norm_num) (8 / δ), log_large 1] with N hS hT hP hM hlog hl1
  intro A hA
  set A₀ := (Finset.Icc 1 N).filter (fun n => n ∈ A) with hA₀
  have hA₀card : δ * N ≤ A₀.card := by
    have : A ∩ Set.Icc 1 N = (A₀ : Set ℕ) := by
      ext n
      simp only [hA₀, Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc,
        Set.mem_ofPred_eq]
      tauto
    rw [this, Set.ncard_coe_finset] at hA; exact hA
  set good : ℕ → Prop := fun n => (N : ℝ) ^ (1 - 1 / LL N) ≤ n ∧
    (∃ d₁ d₂ : ℕ, y ≤ d₁ ∧ 4 * d₁ ≤ d₂ ∧ d₂ ≤ z ∧ d₁ ∣ n ∧ d₂ ∣ n) ∧
    (∀ q ∈ ppf n, (q : ℝ) ≤ (N : ℝ) ^ (1 - 14 / LL N)) ∧
    (99 / 100 * LL N ≤ n.primeFactors.card ∧ (n.primeFactors.card : ℝ) ≤ 2 * LL N) with hgood
  set B := A₀.filter good with hB
  -- the elements dropped are in one of four small sets
  have hdrop : A₀ \ B ⊆
      ((Finset.Icc 1 N).filter fun n : ℕ => (n : ℝ) < (N : ℝ) ^ (1 - 1 / LL N)) ∪
      ((Finset.Icc 1 N).filter fun n => ¬ ∃ d₁ d₂ : ℕ, y ≤ d₁ ∧ 4 * d₁ ≤ d₂ ∧ d₂ ≤ z ∧
        d₁ ∣ n ∧ d₂ ∣ n) ∪
      ((Finset.Icc 1 N).filter fun n => ∃ q ∈ ppf n, Xof N < q) ∪
      ((Finset.Icc 1 N).filter fun n => ¬ (99 / 100 * LL N ≤ n.primeFactors.card ∧
        (n.primeFactors.card : ℝ) ≤ 2 * LL N)) := by
    intro n hn
    have hnA₀ := (Finset.mem_sdiff.mp hn).1
    have hnB := (Finset.mem_sdiff.mp hn).2
    have hnI : n ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hnA₀).1
    have hng : ¬ good n := fun h => hnB (Finset.mem_filter.mpr ⟨hnA₀, h⟩)
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : (N : ℝ) ^ (1 - 1 / LL N) ≤ n
    · by_cases h2 : ∃ d₁ d₂ : ℕ, y ≤ d₁ ∧ 4 * d₁ ≤ d₂ ∧ d₂ ≤ z ∧ d₁ ∣ n ∧ d₂ ∣ n
      · by_cases h3 : ∀ q ∈ ppf n, (q : ℝ) ≤ (N : ℝ) ^ (1 - 14 / LL N)
        · exact Or.inr ⟨hnI, fun h4 => hng ⟨h1, h2, h3, h4⟩⟩
        · push Not at h3
          obtain ⟨q, hq, hq'⟩ := h3
          exact Or.inl (Or.inr ⟨hnI, q, hq, by rw [Xof]; exact hq'⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hnI, h2⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hnI, lt_of_not_ge h1⟩))
  have hdropcard : ((A₀ \ B).card : ℝ) ≤ δ / 4 * N := by
    set S1 := (Finset.Icc 1 N).filter fun n : ℕ => (n : ℝ) < (N : ℝ) ^ (1 - 1 / LL N)
    set S2 := (Finset.Icc 1 N).filter fun n => ¬ ∃ d₁ d₂ : ℕ, y ≤ d₁ ∧ 4 * d₁ ≤ d₂ ∧ d₂ ≤ z ∧
        d₁ ∣ n ∧ d₂ ∣ n
    set S3 := (Finset.Icc 1 N).filter fun n => ∃ q ∈ ppf n, Xof N < q
    set S4 := (Finset.Icc 1 N).filter fun n => ¬ (99 / 100 * LL N ≤ n.primeFactors.card ∧
        (n.primeFactors.card : ℝ) ≤ 2 * LL N)
    have h := Finset.card_le_card hdrop
    have hu1 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
    have hu2 := Finset.card_union_le (S1 ∪ S2) S3
    have hu3 := Finset.card_union_le S1 S2
    have hsum : (A₀ \ B).card ≤ S1.card + S2.card + S3.card + S4.card := by omega
    have hsumR : ((A₀ \ B).card : ℝ) ≤ S1.card + S2.card + S3.card + S4.card := by
      exact_mod_cast hsum
    linarith
  have hBA₀ : B ⊆ A₀ := Finset.filter_subset _ _
  have hBcard : 3 * δ / 4 * N ≤ B.card := by
    have h1 : ((A₀ \ B).card : ℝ) + B.card = A₀.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hBA₀
    linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra h; push Not at h
    have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [this, Real.log_zero] at hl1; linarith
  have hmemB : ∀ n ∈ B, n ∈ A ∧ 1 ≤ n ∧ n ≤ N ∧ good n := by
    intro n hn
    rw [hB, Finset.mem_filter, hA₀, Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.2, hn.1.1.1, hn.1.1.2, hn.2⟩
  refine ⟨B, fun n hn => (hmemB n hn).1, fun n hn => ⟨(hmemB n hn).2.2.2.1,
    by exact_mod_cast (hmemB n hn).2.2.1⟩, ?_, fun n hn => (hmemB n hn).2.2.2.2.1,
    fun n hn => (hmemB n hn).2.2.2.2.2.1, fun n hn => (hmemB n hn).2.2.2.2.2.2⟩
  have hrs : (B.card : ℝ) / N ≤ rs B := by
    unfold rs
    calc (B.card : ℝ) / N = ∑ _n ∈ B, (1 : ℝ) / N := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ n ∈ B, (1 : ℝ) / n := Finset.sum_le_sum fun n hn => by
          have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (hmemB n hn).2.1
          exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (hmemB n hn).2.2.1)
  have hlogδ : Real.log N ^ (-(1 / 200 : ℝ)) ≤ δ / 8 := by
    rw [Real.rpow_neg (by linarith), ← one_div]
    calc 1 / Real.log N ^ (1 / 200 : ℝ) ≤ 1 / (8 / δ) :=
          one_div_le_one_div_of_le (by positivity) hlog
      _ = δ / 8 := by field_simp
  have hBN : 3 * δ / 4 ≤ (B.card : ℝ) / N := by
    rw [le_div_iff₀ hNpos]; linarith
  linarith

/-- Core: for each `δ > 0` there is `D` such that every set of positive integers of upper
density at least `δ` has a finite part with reciprocal sum `1/d` for some `d ≤ D`. -/
private lemma part_core (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ A : Set ℕ, 0 ∉ A →
      (∃ᶠ N : ℕ in Filter.atTop, δ * N ≤ (A ∩ Set.Icc 1 N).ncard) →
      ∃ T : Finset ℕ, (T : Set ℕ) ⊆ A ∧ ∃ d ∈ Icc 1 D, ∑ n ∈ T, (1 : ℚ) / n = 1 / d := by
  obtain ⟨y, z, hy, hyz, hred⟩ := reduction δ hδ
  refine ⟨z, fun A _ hA => ?_⟩
  obtain ⟨N, hN1, hN2⟩ := (hA.and_eventually (hred.and (main_prop y z hy hyz))).exists
  obtain ⟨B, hBA, h1, h2, h3, h4, h5⟩ := hN2.1 A hN1
  obtain ⟨S, hSB, d, hyd, hdz, hS⟩ := hN2.2 B h1 h2 h3 h4 h5
  exact ⟨S, fun x hx => hBA (hSB hx), d, Finset.mem_Icc.mpr ⟨le_trans hy hyd, hdz⟩, hS⟩

/-- A set of positive upper density has, beyond every bound, a finite part with
reciprocal sum `1/d` for some `d ≤ D`, with `D` independent of the bound. -/
private lemma part_above (A : Set ℕ) (h0 : 0 ∉ A)
    (hA : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, δ * N ≤ (A ∩ Set.Icc 1 N).ncard) :
    ∃ D : ℕ, ∀ M : ℕ, ∃ T : Finset ℕ, (T : Set ℕ) ⊆ A ∧ (∀ n ∈ T, M < n) ∧
      ∃ d ∈ Icc 1 D, ∑ n ∈ T, (1 : ℚ) / n = 1 / d := by
  obtain ⟨δ, hδ, hev⟩ := hA
  obtain ⟨D, hD⟩ := part_core (δ / 2) (by positivity)
  refine ⟨D, fun M => ?_⟩
  set A' : Set ℕ := A ∩ Set.Ioi M with hA'
  have h0' : 0 ∉ A' := fun h => h0 h.1
  have hev' : ∃ᶠ N : ℕ in Filter.atTop, δ / 2 * N ≤ (A' ∩ Set.Icc 1 N).ncard := by
    refine (hev.and_eventually (Filter.eventually_ge_atTop (⌈2 * M / δ⌉₊))).mono ?_
    rintro N ⟨hN, hNM⟩
    have hsplit : A ∩ Set.Icc 1 N ⊆ (A' ∩ Set.Icc 1 N) ∪ Set.Icc 1 M := by
      intro x ⟨hxA, hx⟩
      by_cases hxM : M < x
      · exact Or.inl ⟨⟨hxA, hxM⟩, hx⟩
      · exact Or.inr ⟨hx.1, not_lt.mp hxM⟩
    have hfin1 : (A' ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
    have h1 := (Set.ncard_le_ncard hsplit (hfin1.union (Set.finite_Icc 1 M))).trans
      (Set.ncard_union_le _ _)
    rw [Set.ncard_eq_toFinset_card' (Set.Icc 1 M), Set.toFinset_Icc, Nat.card_Icc,
      Nat.add_sub_cancel] at h1
    have h2 : δ * N ≤ ((A' ∩ Set.Icc 1 N).ncard : ℝ) + M := by
      exact hN.trans (by exact_mod_cast h1)
    have h3 : 2 * M / δ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNM)
    have h4 : 2 * (M : ℝ) ≤ δ * N := by
      rw [div_le_iff₀ hδ] at h3; linarith
    linarith
  obtain ⟨T, hTA, hT⟩ := hD A' h0' hev'
  exact ⟨T, fun x hx => (hTA hx).1, fun n hn => (hTA hn).2, hT⟩

/-- Disjoint parts from parts beyond every bound. -/
private lemma parts_of_part_above (A : Set ℕ) (D : ℕ)
    (hpart : ∀ M : ℕ, ∃ T : Finset ℕ, (T : Set ℕ) ⊆ A ∧ (∀ n ∈ T, M < n) ∧
      ∃ d ∈ Icc 1 D, ∑ n ∈ T, (1 : ℚ) / n = 1 / d) (k : ℕ) :
    ∃ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ T ∈ F, (T : Set ℕ) ⊆ A) ∧
      (∀ T ∈ F, ∃ d ∈ Icc 1 D, ∑ n ∈ T, (1 : ℚ) / n = 1 / d) ∧ F.card = k := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨F, hdisj, hsub, hval, hcard⟩ := ih
    let M : ℕ := (F.biUnion id).sup id
    obtain ⟨T, hTA, hTM, hTval⟩ := hpart M
    have hTF : ∀ U ∈ F, Disjoint T U := by
      intro U hU
      rw [Finset.disjoint_left]
      intro x hxT hxU
      have hle : x ≤ M := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨U, hU, hxU⟩)
      exact absurd (hTM x hxT) (not_lt.mpr hle)
    have hTnot : T ∉ F := by
      intro hT
      have hd := hTF T hT
      rw [disjoint_self, Finset.bot_eq_empty] at hd
      obtain ⟨d, hd1, hdv⟩ := hTval
      rw [hd, Finset.sum_empty] at hdv
      have : (d : ℚ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hd1).1; exact_mod_cast (show d ≠ 0 by omega)
      exact one_div_ne_zero this hdv.symm
    refine ⟨insert T F, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      refine hdisj.insert fun U hU _ => ?_
      exact hTF U hU
    · intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact hTA
      · exact hsub U hU
    · intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact hTval
      · exact hval U hU
    · rw [Finset.card_insert_of_notMem hTnot, hcard]

/-- Core: a set of positive upper density contains many disjoint parts with reciprocal sums
`1/d`, `d ≤ D`. -/
private lemma parts_of_upperDensity (A : Set ℕ) (h0 : 0 ∉ A)
    (hA : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, δ * N ≤ (A ∩ Set.Icc 1 N).ncard) :
    ∃ D : ℕ, ∃ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ T ∈ F, (T : Set ℕ) ⊆ A) ∧
      (∀ T ∈ F, ∃ d ∈ Icc 1 D, ∑ n ∈ T, (1 : ℚ) / n = 1 / d) ∧ D * D < F.card := by
  obtain ⟨D, hD⟩ := part_above A h0 hA
  obtain ⟨F, hdisj, hsub, hval, hcard⟩ := parts_of_part_above A D hD (D * D + 1)
  exact ⟨D, F, hdisj, hsub, hval, by omega⟩

/-- Unit sums in sets of positive upper density. -/
private lemma unitSum_of_upperDensity (A : Set ℕ) (h0 : 0 ∉ A)
    (hA : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, δ * N ≤ (A ∩ Set.Icc 1 N).ncard) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ A ∧ ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  obtain ⟨D, F, hdisj, hsub, hval, hcard⟩ := parts_of_upperDensity A h0 hA
  obtain ⟨S, hS, hsum⟩ := unitSum_of_parts D F hdisj hval hcard
  refine ⟨S, fun x hx => ?_, hsum⟩
  obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp (hS hx)
  exact hsub T hT hxT

/--
Resolved true: Bloom proved that every set of positive integers of positive upper density contains a
finite `S` with `∑_{n ∈ S} 1/n = 1` (formalized in Lean 3 by Bloom and Mehta). erdosproblems.com/298
lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #298,
https://www.erdosproblems.com/298 (status PROVED (LEAN)); P. Erdős and R. L. Graham, Old and new
problems and results in combinatorial number theory (1980); resolution: T. F. Bloom, On a density
conjecture about unit fractions, arXiv:2112.03726 (2021); formalized in Lean 3 by T. F. Bloom and B.
Mehta, abstract: any A ⊂ ℕ of positive upper density contains a
finite S ⊂ A with ∑_{n∈S} 1/n = 1, answering the Erdős-Graham question,
https://arxiv.org/abs/2112.03726.
-/
public theorem positiveUpperDensityHasUnitSum_holds : positiveUpperDensityHasUnitSum :=
  fun A h0 hA => unitSum_of_upperDensity A h0 hA

end MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298Wanted
