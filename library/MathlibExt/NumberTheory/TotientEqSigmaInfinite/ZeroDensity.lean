/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TotientEqSigmaInfinite.ZeroClusters
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Primorial
import MathlibExt.NumberTheory.SelbergSieve
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PartialSumZero

/-!
# Counting zeros of Dirichlet L-functions for prime moduli

The main result is the log-free zero-density estimate of Gallagher, for prime moduli.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Finset Real

namespace Internal

open scoped ComplexConjugate in
private lemma detection_bound {ι : Type*} (s : Finset ι) (N : ℕ) (a : ℕ → ℂ)
    (v : ι → ℕ → ℂ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ n ∈ range N, ‖a n‖ ^ 2 ≤ A)
    (hd : ∀ i ∈ s, 1 ≤ (∑ n ∈ range N, a n * v i n).re)
    (hg : ∀ i ∈ s, ∑ j ∈ s, ‖∑ n ∈ range N, v i n * conj (v j n)‖ ≤ B) :
    (s.card : ℝ) ≤ A * B := by
  let V (n : ℕ) := ∑ i ∈ s, v i n
  have hv : ∑ n ∈ range N, ‖V n‖ ^ 2 ≤ s.card * B := by
    have he : ((∑ n ∈ range N, ‖V n‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ n ∈ range N, v i n * conj (v j n) := by
      simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        V, map_sum, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [← Real.norm_of_nonneg (show 0 ≤ ∑ n ∈ range N, ‖V n‖ ^ 2 by positivity),
      ← Complex.norm_real, he]
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := s) (fun i hi => (norm_sum_le _ _).trans (hg i hi))
  have hh : (s.card : ℝ) ≤ Real.sqrt A * Real.sqrt (s.card * B) := by
    calc
      _ = ∑ _i ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ s, (∑ n ∈ range N, a n * v i n).re := sum_le_sum hd
      _ = (∑ n ∈ range N, a n * V n).re := by
        rw [← Complex.re_sum, sum_comm]; simp only [V, mul_sum]
      _ ≤ ∑ n ∈ range N, ‖a n‖ * ‖V n‖ := by
        simpa only [norm_mul] using (Complex.re_le_norm _).trans
          (norm_sum_le (range N) (fun n => a n * V n))
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
        (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hv) (by positivity) (by positivity))
  rcases eq_or_ne s.card 0 with h | h
  · rw [h, Nat.cast_zero]; positivity
  have h2 := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (by positivity)] at h2
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < s.card by positivity)
  linarith

private noncomputable def profile (k : ℕ) := 1 / ((k : ℝ) + 1) ^ 2

private lemma profile_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k, ((s.filter fun i => f i = k).card : ℝ) ≤ D) :
    ∑ i ∈ s, profile (f i) ≤ 2 * D := by
  classical
  let N := s.sup f + 1
  have hs (i : ι) (hi : i ∈ s) : f i ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  let F (k : ℕ) := 2 / ((k : ℝ) + 1) * D
  rw [← sum_fiberwise_of_maps_to hs]
  calc
    _ ≤ ∑ k ∈ range N, (F k - F (k + 1)) := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ = ∑ _i ∈ s.filter (fun i => f i = k), profile k :=
          sum_congr rfl fun i hi => congrArg profile (mem_filter.mp hi).2
        _ ≤ D * profile k := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (h k) (by unfold profile; positivity)
        _ ≤ _ := by
          simp only [profile, F, Nat.cast_add, Nat.cast_one]
          field_simp
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hD]
    _ ≤ _ := by
      rw [sum_range_sub']
      have h0 : 0 ≤ F N := by unfold F; positivity
      exact (sub_le_self _ h0).trans_eq (by simp [F])

private noncomputable def test {T : ℝ} (w : ℕ → ℂ) (i : Event T) (n : ℕ) :=
  w n * i.1.2.val n / (n : ℂ) ^ i.2.1

open scoped ComplexConjugate in
private noncomputable def gram {T : ℝ} (N : ℕ) (w : ℕ → ℂ) (i j : Event T) :=
  ‖∑ n ∈ range N, test w i n * conj (test w j n)‖

open MathlibExt.SelbergSieve

-- Selberg's quadratic form for the probability measure proportional to n^(-s).
private noncomputable def mass (s : ℝ) (n : ℕ) := (n : ℝ) ^ (-s)

private lemma mass_mul (s : ℝ) (m n : ℕ) : mass s (m * n) = mass s m * mass s n := by
  simp only [mass, Nat.cast_mul, Real.mul_rpow (by positivity : (0 : ℝ) ≤ m)
    (by positivity : (0 : ℝ) ≤ n)]

private noncomputable def densitySieve (R : ℕ) (s : ℝ) (hs : 1 < s) : BoundingSieve where
  support := ∅
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  prodPrimes := primorial R
  prodPrimes_squarefree := squarefree_primorial R
  nu := ⟨mass s, by unfold mass; rw [Nat.cast_zero, Real.zero_rpow (by linarith)]⟩
  nu_mult := ⟨by simp [mass], fun {_ _} _ => mass_mul _ _ _⟩
  nu_pos_of_prime := fun p hp _ => Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  nu_lt_one_of_prime := fun p hp _ =>
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

private noncomputable def fiberMass (P R : ℕ) (s : ℝ) (d : ℕ) :=
  ∑ n ∈ Icc 1 R with n.gcd P = d, mass s n

-- Dividing a number in the d-fibre by d puts it in an e-fibre with e dividing d.
private lemma fiber_step {P R d : ℕ} (hp : P ≠ 0) (s : ℝ) :
    fiberMass P R s d ≤ mass s d * ∑ e ∈ P.divisors, if e ∣ d then fiberMass P R s e else 0 := by
  have hmap (n) (_ : n ∈ Icc 1 R) : n.gcd P ∈ P.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hp⟩
  have he : (∑ e ∈ P.divisors, if e ∣ d then fiberMass P R s e else 0) =
      ∑ n ∈ Icc 1 R, if n.gcd P ∣ d then mass s n else 0 := by
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun e _ => ?_
    unfold fiberMass
    split <;> rename_i h
    · exact sum_congr rfl fun n hn => (ite_eq_left (by rwa [(mem_filter.mp hn).2])).symm
    · symm
      exact sum_eq_zero fun n hn => ite_eq_right (by rwa [(mem_filter.mp hn).2])
  rw [he, ← sum_filter, mul_sum]
  have hdvd (n : ℕ) (hn : n ∈ (Icc 1 R).filter (fun n : ℕ => n.gcd P = d)) : d ∣ n :=
    (mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n P
  apply sum_le_sum_of_injOn (fun n => n / d)
  · intro n hn m hm hnm
    change n / d = m / d at hnm
    rw [← Nat.mul_div_cancel' (hdvd n hn), hnm, Nat.mul_div_cancel' (hdvd m hm)]
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hn' := mem_Icc.mp (mem_filter.mp hn).1
    have h := hdvd n hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn'.1 h)
      (Nat.pos_of_dvd_of_pos h hn'.1), (Nat.div_le_self n d).trans hn'.2⟩, ?_⟩
    exact (Nat.gcd_dvd_gcd_of_dvd_left P (Nat.div_dvd_of_dvd h)).trans
      (dvd_of_eq (mem_filter.mp hn).2)
  · intro n hn
    rw [← mass_mul, Nat.mul_div_cancel' (hdvd n hn)]
  · intros; unfold mass; positivity

private lemma fiber_le {R : ℕ} {s : ℝ} (hs : 1 < s) (d : ℕ) (hd : d ∣ primorial R) :
    fiberMass (primorial R) R s d ≤ (densitySieve R s hs).selbergTerms d := by
  let S := densitySieve R s hs
  let P := primorial R
  let F := fiberMass P R s
  change F d ≤ S.selbergTerms d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h1 : d = 1
    · subst d
      have hsub : ((Icc 1 R).filter fun n : ℕ => n.gcd P = 1) ⊆ {1} := by
        intro n hn
        obtain ⟨hn', hg⟩ := mem_filter.mp hn
        apply mem_singleton.mpr
        by_contra hne
        have hp := Nat.minFac_prime hne
        have hpn := Nat.minFac_dvd n
        have hpP : n.minFac ∣ P := hp.dvd_primorial_iff.mpr
          ((Nat.le_of_dvd (mem_Icc.mp hn').1 hpn).trans (mem_Icc.mp hn').2)
        exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd hpn hpP)
      have ho : S.selbergTerms 1 = 1 := S.selbergTerms_isMultiplicative.map_one
      rw [ho]
      exact (sum_le_sum_of_subset_of_nonneg (f := mass s) hsub
        (fun _ _ _ => by unfold mass; positivity)).trans (by simp [mass])
    have hdP : d ∣ S.prodPrimes := hd
    have hdmem : d ∈ P.divisors := Nat.mem_divisors.mpr ⟨hd, primorial_ne_zero _⟩
    have hpos := BoundingSieve.nu_pos_of_dvd_prodPrimes (s := S) hdP
    have hlt := BoundingSieve.nu_lt_one_of_dvd_prodPrimes (s := S) hdP h1
    have hi : (∑ e ∈ P.divisors.erase d, if e ∣ d then F e else 0) ≤
        ∑ e ∈ P.divisors.erase d, if e ∣ d then S.selbergTerms e else 0 := by
      refine sum_le_sum fun e he => ?_
      split
      · rename_i hed
        exact ih e (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_mem_divisors hdmem) hed)
          (mem_erase.mp he).1) (hed.trans hd)
      · exact le_rfl
    have hrec : F d ≤ S.nu d * ∑ e ∈ P.divisors, if e ∣ d then F e else 0 :=
      fiber_step (primorial_ne_zero _) s
    have heq : (∑ e ∈ P.divisors, if e ∣ d then S.selbergTerms e else 0) =
        S.selbergTerms d * (S.nu d)⁻¹ :=
      BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (s := S) hdP
    rw [← sum_erase_add _ _ hdmem, ite_eq_left (dvd_refl d)] at heq hrec
    have heq' := congrArg (fun x => S.nu d * x) heq
    rw [mul_left_comm (S.nu d) (S.selbergTerms d), mul_inv_cancel₀ hpos.ne', mul_one] at heq'
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    linarith only [heq', hrec, mul_le_mul_of_nonneg_left hi hpos.le]

private lemma density_denominator {R : ℕ} {s : ℝ} (hs : 1 < s) :
    (∑ n ∈ Icc 1 R, mass s n) ≤ levelSum (densitySieve R s hs) R := by
  let S := densitySieve R s hs
  have hmap (n : ℕ) (hn : n ∈ Icc 1 R) : n.gcd (primorial R) ∈ levelSet S R := by
    obtain ⟨hn1, hnR⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., primorial_ne_zero _⟩,
      (Nat.gcd_le_left _ hn1).trans hnR⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  exact sum_le_sum fun d hd => fiber_le hs d (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)

private lemma mass_summable {s : ℝ} (hs : 1 < s) : Summable (mass s) :=
  Real.summable_nat_rpow.mpr (by linarith)

private lemma mass_nonneg (s : ℝ) (n : ℕ) : 0 ≤ mass s n := by unfold mass; positivity

private lemma density_tail {R : ℕ} {s : ℝ} (hs : 1 < s) (hR : 1 ≤ R) :
    (∑' n, mass s n) ≤ levelSum (densitySieve R s hs) R +
      (R : ℝ) ^ (1 - s) * ∑' n, mass s n := by
  have hsum := mass_summable hs
  refine hsum.tsum_le_of_sum_le fun S => ?_
  rw [← sum_filter_add_sum_filter_not S (fun n => n ∈ Icc 1 R)]
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg
    (fun n hn => (mem_filter.mp hn).2) (fun n _ _ => mass_nonneg s n)).trans
    (density_denominator hs)) ?_
  let J := S.image (fun n => n / R)
  calc
    _ ≤ ∑ p ∈ range R ×ˢ J, mass s R * mass s p.2 := by
      apply sum_le_sum_of_injOn (fun n => (n % R, n / R))
      · intro n _ m _ he
        obtain ⟨h1, h2⟩ : n % R = m % R ∧ n / R = m / R := Prod.mk.inj he
        exact (Nat.div_add_mod n R).symm.trans (by rw [h1, h2, Nat.div_add_mod])
      · intro p hp
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hR),
          mem_image_of_mem _ (mem_filter.mp hn).1⟩
      · intro n hn
        rw [← mass_mul]
        rcases eq_or_ne n 0 with rfl | h
        · simp
        have hle : R ≤ n := by have := (mem_filter.mp hn).2; rw [mem_Icc] at this; omega
        have hpos := Nat.mul_pos hR (Nat.div_pos hle hR)
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpos)
          (Nat.cast_le.mpr (Nat.mul_div_le n R)) (by linarith)
      · intro p _ _
        exact mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)
    _ = (R : ℝ) ^ (1 - s) * ∑ n ∈ J, mass s n := by
      rw [sum_product]
      simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_assoc]
      have hpos : (0 : ℝ) < R := by exact_mod_cast hR
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum _ (fun n _ => mass_nonneg _ _)) (by positivity)

private lemma mass_multiples {s : ℝ} (hs : 1 < s) {d : ℕ} (hd : 0 < d) :
    HasSum (fun n => if d ∣ n then mass s n else 0) (mass s d * ∑' n, mass s n) := by
  have hinj : Function.Injective (fun n => d * n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  apply (hinj.hasSum_iff (by
    intro n hn
    exact ite_eq_right fun h => hn (by obtain ⟨m, rfl⟩ := h; exact ⟨m, rfl⟩))).mp
  simpa only [Function.comp_def, dvd_mul_right, ite_true, mass_mul] using
    (mass_summable hs).hasSum.mul_left (mass s d)

private noncomputable def sieveValue (D : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ D, if d ∣ n then w d else 0

private lemma sieve_mass {s : ℝ} (hs : 1 < s) (R : ℕ) (w : ℕ → ℝ) :
    let S := densitySieve R s hs
    HasSum (fun n => mass s n * sieveValue S.prodPrimes.divisors w n ^ 2)
      (S.mainSum (BoundingSieve.lambdaSquared w) * ∑' n, mass s n) := by
  intro S
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul, sum_mul]
  simp only [sieveValue, sq, mul_sum, sum_mul]
  refine hasSum_sum fun d hd => hasSum_sum fun e he => ?_
  have hd' := Nat.pos_of_mem_divisors hd
  have he' := Nat.pos_of_mem_divisors he
  have hp : 0 < S.nu (d.gcd e) := BoundingSieve.nu_pos_of_dvd_prodPrimes (s := S)
    ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_of_mem_divisors hd))
  have hm : S.nu (d.gcd e) * mass s (d.lcm e) = S.nu d * S.nu e := by
    change mass s (d.gcd e) * mass s (d.lcm e) = mass s d * mass s e
    rw [← mass_mul, Nat.gcd_mul_lcm, mass_mul]
  have heq : S.nu d * w d * S.nu e * w e * (S.nu (d.gcd e))⁻¹ * (∑' n, mass s n) =
      (w d * w e) * (mass s (d.lcm e) * ∑' n, mass s n) := by
    field_simp
    linear_combination -(w d * w e * (∑' n, mass s n)) * hm
  rw [heq]
  convert (mass_multiples hs (Nat.lcm_pos hd' he')).mul_left (w d * w e) using 1
  funext n
  by_cases h₁ : d ∣ n <;> by_cases h₂ : e ∣ n <;> simp [Nat.lcm_dvd_iff, h₁, h₂]
  ring

-- A weight is given by a bounded, short list of divisor coefficients.
private structure Weight (R : ℕ) where
  D : Finset ℕ
  w : ℕ → ℝ
  mem : 1 ∈ D
  one : w 1 = 1
  support : ∀ d ∈ D, 1 ≤ d ∧ d ≤ R
  bound : ∀ d ∈ D, |w d| ≤ 1

private noncomputable def Weight.val {R : ℕ} (a : Weight R) := sieveValue a.D a.w

private lemma Weight.val_one {R : ℕ} (a : Weight R) : a.val 1 = 1 := by
  unfold Weight.val sieveValue
  rw [sum_eq_single_of_mem 1 a.mem]
  · simp [a.one]
  · exact fun d _ hd => ite_eq_right (fun h => hd (Nat.eq_one_of_dvd_one h))

private lemma exists_weight {s : ℝ} {R : ℕ} (hs : 1 < s) (hR : 1 ≤ R)
    (hsmall : (R : ℝ) ^ (1 - s) ≤ 1 / 2) :
    ∃ a : Weight R, ∀ N : ℕ, ∑ n ∈ Icc 2 N, mass s n * a.val n ^ 2 ≤ 2 * (R : ℝ) ^ (1 - s) := by
  let S := densitySieve R s hs
  let a : Weight R := ⟨levelSet S R, levelWeights S R,
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, S.prodPrimes_ne_zero⟩, hR⟩,
    levelWeights_one S R hR,
    fun _ hd => ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩,
    fun d hd => levelWeights_abs_le S R d hR (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)⟩
  have he (n : ℕ) : a.val n = sieveValue S.prodPrimes.divisors (levelWeights S R) n := by
    change sieveValue (levelSet S R) (levelWeights S R) n = _
    unfold sieveValue levelSet
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have hw : levelWeights S R d = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hd, levelWeights_support S R d h⟩)
    simp [hw]
  have hm := sieve_mass hs R (levelWeights S R)
  change HasSum (fun n => mass s n * sieveValue S.prodPrimes.divisors (levelWeights S R) n ^ 2)
    (S.mainSum (BoundingSieve.lambdaSquared (levelWeights S R)) * ∑' n, mass s n) at hm
  simp_rw [← he, levelWeights_mainSum S R hR] at hm
  refine ⟨a, fun N => ?_⟩
  have h := sum_le_hasSum (insert 1 (Icc 2 N))
    (fun n _ => mul_nonneg (mass_nonneg _ _) (sq_nonneg _)) hm
  rw [sum_insert (by simp), Weight.val_one, one_pow, mul_one,
    show mass s 1 = 1 by simp [mass], one_div, inv_mul_eq_div] at h
  have hG : 0 < levelSum S R := zero_lt_one.trans_le (levelSum_ge_one S R hR)
  let t := (R : ℝ) ^ (1 - s)
  have ht : 0 ≤ t := by unfold t; positivity
  have hZ : (∑' n, mass s n) ≤ levelSum S R + t * (∑' n, mass s n) := density_tail hs hR
  have hh : (∑' n, mass s n) / levelSum S R ≤ 1 + 2 * t := by
    rw [div_le_iff₀ hG]
    have h2 : (∑' n, mass s n) ≤ 2 * levelSum S R := by
      have hz : 0 ≤ ∑' n, mass s n := tsum_nonneg (mass_nonneg s)
      have hh : t ≤ 1 / 2 := hsmall
      linarith [mul_le_mul_of_nonneg_right hh hz]
    linarith [mul_le_mul_of_nonneg_left h2 ht]
  exact le_of_add_le_add_left (h.trans hh)

private noncomputable def shift (T σ : ℝ) := 1 + 2 * depth T σ / log T

private lemma weight_choice {T σ : ℝ} (ht : 2 ≤ T) (hσ : σ < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ a : Weight (⌈T⌉₊ ^ k), ∀ N : ℕ,
      ∑ n ∈ Icc 2 N, mass (shift T σ) n * a.val n ^ 2 ≤ 2 * exp (-2 * k * depth T σ) := by
  have ht' := log_pos (show 1 < T by linarith)
  have hd : 1 ≤ depth T σ := le_add_of_nonneg_right (mul_nonneg (by linarith) ht'.le)
  have hd' : 0 < depth T σ := by linarith
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : 1 < shift T σ := lt_add_of_pos_right _ (by positivity)
  have hl := Nat.le_ceil T
  have hr : 0 < (⌈T⌉₊ : ℝ) := by linarith
  have hr' : 1 ≤ ⌈T⌉₊ ^ k := Nat.one_le_pow _ _ (Nat.cast_pos.mp hr)
  have hh : ((⌈T⌉₊ ^ k : ℕ) : ℝ) ^ (1 - shift T σ) ≤ exp (-2 * k * depth T σ) := by
    rw [Nat.cast_pow, Real.rpow_def_of_pos (by positivity), log_pow, Real.exp_le_exp]
    have hlog := log_le_log (by linarith : 0 < T) hl
    have h := mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ (k : ℝ) * (2 * depth T σ / log T) by positivity)
    unfold shift
    have he : log T * (k * (2 * depth T σ / log T)) = 2 * k * depth T σ := by field_simp
    linarith
  have hm : exp (-2 * k * depth T σ) ≤ 1 / 2 := by
    rw [show -2 * (k : ℝ) * depth T σ = -(2 * k * depth T σ) by ring, exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [Real.add_one_le_exp (2 * k * depth T σ)]
  obtain ⟨a, ha⟩ := exists_weight hs hr' (hh.trans hm)
  exact ⟨a, fun N => (ha N).trans (mul_le_mul_of_nonneg_left hh (by norm_num))⟩

private noncomputable def probe {T : ℝ} {R S : ℕ} (a : Weight R) (b : Weight S)
    (i : Event T) (n : ℕ) : ℂ := (a.val n * b.val n : ℝ) * i.1.2.val n / (n : ℂ) ^ i.2.1

private lemma short_probe_term {T σ : ℝ} (ht : 2 ≤ T) (hσ : σ < 1)
    {i : Event T} (hi : i ∈ events T σ) {R S : ℕ} (a : Weight R) (b : Weight S)
    (n : ℕ) (hn : n ∈ Icc 2 (⌈T⌉₊ ^ 32)) :
    ‖probe a b i n‖ ≤ exp (192 * depth T σ) *
      ((√(mass (shift T σ) n) * |a.val n|) * (√(mass (shift T σ) n) * |b.val n|)) := by
  have hlog := log_pos (show 1 < T by linarith)
  have hr : 0 < (⌈T⌉₊ : ℝ) := by linarith [Nat.le_ceil T]
  have ht' : 0 < T := by linarith
  have hn' : 0 < n := by linarith [(mem_Icc.mp hn).1]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hlogn : log n ≤ 64 * log T := by
    have h := log_le_log hn0 (Nat.cast_le.mpr (mem_Icc.mp hn).2)
    rw [Nat.cast_pow, log_pow] at h
    have h' := Real.log_le_log hr
      (show (⌈T⌉₊ : ℝ) ≤ T ^ 2 by nlinarith [Nat.ceil_lt_add_one ht'.le])
    rw [log_pow] at h'
    push_cast at h h'
    linarith
  have hd : 0 ≤ depth T σ := add_nonneg zero_le_one (mul_nonneg (by linarith) hlog.le)
  have he : shift T σ - i.2.1.re ≤ 3 * depth T σ / log T := by
    have hz : σ ≤ i.2.1.re := (event_mem hi).1.1
    unfold shift
    have h : 1 - σ ≤ depth T σ / log T := (le_div_iff₀ hlog).mpr (by unfold depth; linarith)
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  have he' : log n * (shift T σ - i.2.1.re) ≤ 192 * depth T σ := by
    refine (mul_le_mul_of_nonneg_left he (log_natCast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hlogn (by positivity : 0 ≤ 3 * depth T σ / log T)).trans ?_
    exact le_of_eq (by field_simp; ring)
  have hpow : 1 / (n : ℝ) ^ i.2.1.re ≤ exp (192 * depth T σ) * mass (shift T σ) n := by
    rw [mass, one_div, Real.rpow_def_of_pos hn0, ← exp_neg, Real.rpow_def_of_pos hn0,
      ← exp_add, exp_le_exp]
    linarith
  rw [probe, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    Complex.norm_natCast_cpow_of_pos hn']
  calc
    _ ≤ |a.val n| * |b.val n| * (1 / (n : ℝ) ^ i.2.1.re) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (i.1.2.val.norm_le_one _) (by positivity)) (by positivity)
    _ ≤ |a.val n| * |b.val n| * (exp (192 * depth T σ) * mass (shift T σ) n) := by gcongr
    _ = _ := by
      rw [mul_mul_mul_comm (√_) _ (√_) _, Real.mul_self_sqrt (mass_nonneg _ _)]
      ring

private lemma short_probe {T σ : ℝ} (ht : 2 ≤ T) (hσ : σ < 1)
    {i : Event T} (hi : i ∈ events T σ) {R S : ℕ} (a : Weight R) (b : Weight S)
    (ha : ∀ N, ∑ n ∈ Icc 2 N, mass (shift T σ) n * a.val n ^ 2 ≤ 2 * exp (-2 * depth T σ))
    (hb : ∀ N, ∑ n ∈ Icc 2 N, mass (shift T σ) n * b.val n ^ 2 ≤ 2 * exp (-2000 * depth T σ)) :
    ‖∑ n ∈ Icc 2 (⌈T⌉₊ ^ 32), probe a b i n‖ ≤ 1 / 4 := by
  let d := depth T σ
  have hd : 1 ≤ d := le_add_of_nonneg_right
    (mul_nonneg (by linarith) (log_nonneg (by linarith)))
  let N := ⌈T⌉₊ ^ 32
  let x (n : ℕ) := √(mass (shift T σ) n) * |a.val n|
  let y (n : ℕ) := √(mass (shift T σ) n) * |b.val n|
  have hx : √(∑ n ∈ Icc 2 N, x n ^ 2) ≤ 2 := by
    simp only [x, mul_pow, sq_abs, Real.sq_sqrt (mass_nonneg _ _)]
    rw [Real.sqrt_le_iff]
    have h := Real.exp_le_one_iff.mpr (by linarith : -2 * d ≤ 0)
    exact ⟨by norm_num, (ha N).trans (by change 2 * exp (-2 * d) ≤ _; linarith)⟩
  have hy : √(∑ n ∈ Icc 2 N, y n ^ 2) ≤ 2 * exp (-1000 * d) := by
    simp only [y, mul_pow, sq_abs, Real.sq_sqrt (mass_nonneg _ _)]
    rw [Real.sqrt_le_iff, mul_pow, ← Real.exp_nat_mul]
    push_cast
    refine ⟨by positivity, (hb N).trans ?_⟩
    rw [show 2 * (-1000 * d) = -2000 * d by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum (short_probe_term ht hσ hi a b)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ x y).trans
    (mul_le_mul hx hy (by positivity) (by norm_num))) (exp_pos _).le).trans ?_
  change exp (192 * d) * (2 * (2 * exp (-1000 * d))) ≤ _
  rw [show exp (192 * d) * (2 * (2 * exp (-1000 * d))) = 4 * exp (-(808 * d)) by
    rw [show -(808 * d) = 192 * d + -1000 * d by ring, exp_add]; ring, exp_neg]
  have h := Real.add_one_le_exp (808 * d)
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

-- Truncate the product of the two short divisor sums against the character at its zero.
private lemma probe_truncation {T σ : ℝ} (ht : 2 ≤ T) (hσ : σ < 1)
    (hnear : depth T σ ≤ log T / 1000) (a : Weight ⌈T⌉₊) (b : Weight (⌈T⌉₊ ^ 1000))
    {i : Event T} (hi : i ∈ events T σ) :
    ‖∑ n ∈ Icc 1 (⌈T⌉₊ ^ 10000), probe a b i n‖ ≤ 1 / 4 := by
  have : NeZero i.1.1.val := ⟨(family_prime i.1).ne_zero⟩
  have hχ : i.1.2.val ≠ 1 := family_nontriv i.1
  obtain ⟨hz, -⟩ := event_mem hi
  obtain ⟨hσρ, hρ0, hρ1, hρim, hL⟩ := hz
  have hlog := log_pos (show 1 < T by linarith)
  have hσ' : 999 / 1000 < σ := by
    unfold depth at hnear
    nlinarith
  have hRT : T ≤ ⌈T⌉₊ := Nat.le_ceil T
  have hR2 : (2 : ℝ) ≤ ⌈T⌉₊ := ht.trans hRT
  have hR1 : 1 ≤ ⌈T⌉₊ := by exact_mod_cast (show (1 : ℝ) ≤ ⌈T⌉₊ by linarith)
  set f : ℕ → ℂ := fun n => i.1.2.val n / (n : ℂ) ^ i.2.1 with hf
  have hfm : ∀ m k, f (m * k) = f m * f k := by
    intro m k
    simp only [hf, Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
    exact mul_div_mul_comm _ _ _ _
  have hprobe : ∀ n, probe a b i n = ((a.val n * b.val n : ℝ) : ℂ) * f n := by
    intro n
    simp only [probe, hf]
    ring
  rw [sum_congr rfl fun n _ => hprobe n]
  have hexp := sum_divisorSum_mul_divisorSum (D := a.D) (E := b.D)
    (fun d hd => (a.support d hd).1) (fun e he => (b.support e he).1) a.w b.w f hfm (⌈T⌉₊ ^ 10000)
  simp only [Weight.val, sieveValue]
  rw [hexp]
  -- each pair contributes at most `8 ⌈T⌉₊ ^ 2 / ⌈T⌉₊ ^ 4000`
  have hr : (i.1.1.val : ℝ) ≤ ⌈T⌉₊ := (family_le i.1).trans hRT
  have hρn : ‖i.2.1‖ ≤ 1 + ⌈T⌉₊ := by
    have := Complex.norm_le_abs_re_add_abs_im i.2.1
    rw [abs_of_pos hρ0] at this
    linarith
  have hrat : 2 + ‖i.2.1‖ / i.2.1.re ≤ 4 * ⌈T⌉₊ := by
    have h1 : ‖i.2.1‖ / i.2.1.re ≤ 2 * (1 + ⌈T⌉₊) := by
      rw [div_le_iff₀ hρ0]
      nlinarith
    linarith
  have hpair : ∀ d ∈ a.D, ∀ e ∈ b.D,
      ‖((a.w d * b.w e : ℝ) : ℂ) * (f (Nat.lcm d e) *
        ∑ k ∈ Icc 1 (⌈T⌉₊ ^ 10000 / Nat.lcm d e), f k)‖ ≤
          8 * (⌈T⌉₊ : ℝ) ^ 2 / (⌈T⌉₊ : ℝ) ^ 4000 := by
    intro d hd e he
    obtain ⟨hd1, hdR⟩ := a.support d hd
    obtain ⟨he1, heR⟩ := b.support e he
    have hm1 : 1 ≤ Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hmR : Nat.lcm d e ≤ ⌈T⌉₊ ^ 1001 := by
      calc Nat.lcm d e ≤ d * e := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
            (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
        _ ≤ ⌈T⌉₊ * ⌈T⌉₊ ^ 1000 := Nat.mul_le_mul hdR heR
        _ = ⌈T⌉₊ ^ 1001 := by ring
    set Y := ⌈T⌉₊ ^ 10000 / Nat.lcm d e with hY
    have hYge : ⌈T⌉₊ ^ 8999 ≤ Y := by
      rw [hY, Nat.le_div_iff_mul_le (by omega)]
      calc ⌈T⌉₊ ^ 8999 * Nat.lcm d e ≤ ⌈T⌉₊ ^ 8999 * ⌈T⌉₊ ^ 1001 := Nat.mul_le_mul_left _ hmR
        _ = ⌈T⌉₊ ^ 10000 := by ring
    have hY1 : 1 ≤ Y := le_trans (Nat.one_le_pow _ _ (by omega)) hYge
    have hS := norm_partialSum_le_of_LFunction_eq_zero hχ hρ0 hL hY1
    have hfm1 : ‖f (Nat.lcm d e)‖ ≤ 1 := by
      simp only [hf, norm_div, Complex.norm_natCast_cpow_of_pos (by omega : 0 < Nat.lcm d e)]
      exact div_le_one_of_le₀ ((DirichletCharacter.norm_le_one _ _).trans
        (Real.one_le_rpow (by exact_mod_cast hm1) hρ0.le)) (by positivity)
    have hYpow : (Y : ℝ) ^ (-i.2.1.re) ≤ 1 / (⌈T⌉₊ : ℝ) ^ 4000 := by
      have hY1' : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
      rw [Real.rpow_neg (by positivity), one_div]
      apply inv_anti₀ (by positivity)
      calc (⌈T⌉₊ : ℝ) ^ 4000 = √(((⌈T⌉₊ : ℝ) ^ 4000) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(Y : ℝ) := Real.sqrt_le_sqrt (by
            have h1 : ((⌈T⌉₊ : ℝ) ^ 4000) ^ 2 ≤ (⌈T⌉₊ : ℝ) ^ 8999 := by
              rw [← pow_mul]
              exact pow_le_pow_right₀ (by linarith) (by norm_num)
            exact h1.trans (by exact_mod_cast hYge))
        _ = (Y : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ ≤ (Y : ℝ) ^ i.2.1.re := Real.rpow_le_rpow_of_exponent_le hY1' (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hw1 := a.bound d hd
    have hv1 := b.bound e he
    have hS' : ‖∑ k ∈ Icc 1 Y, f k‖ ≤ 2 * (i.1.1.val : ℝ) * (2 + ‖i.2.1‖ / i.2.1.re) *
        (Y : ℝ) ^ (-i.2.1.re) := hS
    have hYp0 : 0 ≤ (Y : ℝ) ^ (-i.2.1.re) := by positivity
    have hrat0 : 0 ≤ 2 + ‖i.2.1‖ / i.2.1.re := by positivity
    calc |a.w d| * |b.w e| * (‖f (Nat.lcm d e)‖ * ‖∑ k ∈ Icc 1 Y, f k‖)
        ≤ 1 * 1 * (1 * (2 * (i.1.1.val : ℝ) * (2 + ‖i.2.1‖ / i.2.1.re) *
            (Y : ℝ) ^ (-i.2.1.re))) := by
          gcongr
      _ ≤ 2 * ⌈T⌉₊ * (4 * ⌈T⌉₊) * (1 / (⌈T⌉₊ : ℝ) ^ 4000) := by
          rw [one_mul, one_mul, one_mul]
          gcongr
      _ = 8 * (⌈T⌉₊ : ℝ) ^ 2 / (⌈T⌉₊ : ℝ) ^ 4000 := by ring
  have hDa : (a.D.card : ℝ) ≤ ⌈T⌉₊ := by
    have hsub : a.D ⊆ Icc 1 ⌈T⌉₊ := fun d hd => mem_Icc.mpr (a.support d hd)
    have h := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hDb : (b.D.card : ℝ) ≤ (⌈T⌉₊ : ℝ) ^ 1000 := by
    have hsub : b.D ⊆ Icc 1 (⌈T⌉₊ ^ 1000) := fun d hd => mem_Icc.mpr (b.support d hd)
    have h := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hB0 : 0 ≤ 8 * (⌈T⌉₊ : ℝ) ^ 2 / (⌈T⌉₊ : ℝ) ^ 4000 := by positivity
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d ∈ a.D, ‖∑ e ∈ b.D, ((a.w d * b.w e : ℝ) : ℂ) * (f (Nat.lcm d e) *
        ∑ k ∈ Icc 1 (⌈T⌉₊ ^ 10000 / Nat.lcm d e), f k)‖
      ≤ ∑ d ∈ a.D, ∑ _e ∈ b.D, 8 * (⌈T⌉₊ : ℝ) ^ 2 / (⌈T⌉₊ : ℝ) ^ 4000 :=
        sum_le_sum fun d hd => (norm_sum_le _ _).trans (sum_le_sum fun e he => hpair d hd e he)
    _ = (a.D.card : ℝ) * ((b.D.card : ℝ) * (8 * (⌈T⌉₊ : ℝ) ^ 2 / (⌈T⌉₊ : ℝ) ^ 4000)) := by
        simp [sum_const, nsmul_eq_mul]
    _ ≤ ⌈T⌉₊ * ((⌈T⌉₊ : ℝ) ^ 1000 * (8 * (⌈T⌉₊ : ℝ) ^ 2 / (⌈T⌉₊ : ℝ) ^ 4000)) := by gcongr
    _ ≤ 1 / 4 := by
        have h5 : (32 : ℝ) ≤ (⌈T⌉₊ : ℝ) ^ 2997 := by
          calc (32 : ℝ) = 2 ^ 5 := by norm_num
            _ ≤ (⌈T⌉₊ : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hR2 5
            _ ≤ (⌈T⌉₊ : ℝ) ^ 2997 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hpow : 32 * (⌈T⌉₊ : ℝ) ^ 1003 ≤ (⌈T⌉₊ : ℝ) ^ 4000 := by
          calc 32 * (⌈T⌉₊ : ℝ) ^ 1003 ≤ (⌈T⌉₊ : ℝ) ^ 2997 * (⌈T⌉₊ : ℝ) ^ 1003 := by gcongr
            _ = (⌈T⌉₊ : ℝ) ^ 4000 := by rw [← pow_add]
        have hR4 : 0 < (⌈T⌉₊ : ℝ) ^ 4000 := by positivity
        rw [show (⌈T⌉₊ : ℝ) * ((⌈T⌉₊ : ℝ) ^ 1000 * (8 * (⌈T⌉₊ : ℝ) ^ 2 / (⌈T⌉₊ : ℝ) ^ 4000)) =
          8 * (⌈T⌉₊ : ℝ) ^ 1003 / (⌈T⌉₊ : ℝ) ^ 4000 by ring, div_le_iff₀ hR4]
        linarith

-- Write R = ⌈T⌉ and L = log R. Expanding the two short divisor sums leaves
-- character products on multiples of an lcm. Each product has zero mean unless
-- the characters agree. In that case the Selberg energy bounds the mean by a
-- constant times 1/L, up to an exponential in depth. Abel summation gives the
-- Mellin integral on each window. Translating the window through one more length L
-- supplies a second factor of inverse frequency, making the height profile summable.
open scoped ComplexConjugate

private noncomputable def pairChar {T : ℝ} (i j : Family T) (n : ℕ) : ℂ :=
  i.2.val n * conj (j.2.val n)

private lemma pairChar_norm {T : ℝ} (i j : Family T) (n : ℕ) : ‖pairChar i j n‖ ≤ 1 := by
  rw [pairChar, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (i.2.val.norm_le_one _)).trans
    (j.2.val.norm_le_one _)

private lemma sum_mod_cast {r : ℕ} [NeZero r] (f : ZMod r → ℂ) :
    ∑ n ∈ range r, f n = ∑ n : ZMod r, f n := by
  exact sum_bij' (fun n _ => (n : ZMod r)) (fun n _ => n.val) (fun _ _ => mem_univ _)
    (fun n _ => mem_range.mpr n.val_lt) (fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn))
    (fun n _ => ZMod.natCast_zmod_val n) (fun _ _ => rfl)

private lemma pairChar_period {T : ℝ} (i j : Family T) :
    ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ (⌈T⌉₊ : ℝ) ^ 2 ∧ Function.Periodic (pairChar i j) P ∧
      (j ≠ i → ∑ n ∈ range P, pairChar i j n = 0) := by
  obtain ⟨r, χ⟩ := i
  obtain ⟨s, ψ⟩ := j
  have hr : r.val.Prime := Nat.prime_of_mem_primesLE r.property
  have hs : s.val.Prime := Nat.prime_of_mem_primesLE s.property
  have : NeZero r.val := ⟨hr.ne_zero⟩
  have : NeZero s.val := ⟨hs.ne_zero⟩
  have hrT : (r.val : ℝ) ≤ ⌈T⌉₊ := (family_le (T := T) ⟨r, χ⟩).trans (Nat.le_ceil T)
  have hsT : (s.val : ℝ) ≤ ⌈T⌉₊ := (family_le (T := T) ⟨s, ψ⟩).trans (Nat.le_ceil T)
  by_cases hrs : r = s
  · subst s
    refine ⟨r.val, hr.pos, ?_, ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ r.val := by exact_mod_cast hr.pos
      nlinarith
    · intro n; simp [pairChar]
    · intro hne
      have hc : χ.val * ψ.val⁻¹ ≠ 1 := by
        intro e
        have eq : χ = ψ := Subtype.ext (mul_inv_eq_one.mp e)
        exact hne (by rw [eq])
      simpa only [pairChar, starRingEnd_apply, MulChar.star_apply', ← MulChar.mul_apply,
        sum_mod_cast] using (sum_mod_cast (fun x => (χ.val * ψ.val⁻¹) x)).trans
          (MulChar.sum_eq_zero_of_ne_one hc)
  · have hcop := (Nat.coprime_primes hr hs).mpr (fun e => hrs (Subtype.ext e))
    let e := ZMod.chineseRemainder hcop
    let f (p : ZMod r.val × ZMod s.val) := χ.val p.1 * conj (ψ.val p.2)
    refine ⟨r.val * s.val, Nat.mul_pos hr.pos hs.pos, ?_, ?_, ?_⟩
    · rw [Nat.cast_mul, sq]; gcongr
    · intro n; simp [pairChar]
    · intro _
      have he (n : ℕ) : pairChar (T := T) ⟨r, χ⟩ ⟨s, ψ⟩ n = f (e n) := by
        rw [map_natCast]; rfl
      simp_rw [he]
      rw [sum_mod_cast (fun z => f (e z))]
      refine (e.toEquiv.sum_comp f).trans ?_
      rw [Fintype.sum_prod_type]
      have hc : χ.val ≠ 1 := family_nontriv (T := T) ⟨r, χ⟩
      simp only [f, ← mul_sum, ← sum_mul, MulChar.sum_eq_zero_of_ne_one hc, zero_mul]

private lemma periodic_error (F : ℕ → ℂ) {P : ℕ} (hP : 0 < P) (hp : Function.Periodic F P)
    (hf : ∀ n, ‖F n‖ ≤ 1) :
    ∃ m : ℂ, ((∑ n ∈ range P, F n) = 0 → m = 0) ∧
      ∀ x : ℝ, 0 ≤ x → ‖(∑ n ∈ Icc 0 ⌊x⌋₊, F n) - x * m‖ ≤ 3 * P := by
  let m := (∑ n ∈ range P, F n) / (P : ℂ)
  have hm : ‖m‖ ≤ 1 := by
    rw [show m = _ from rfl, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
    exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := range P) fun n _ => hf n)
  have hperiod (k : ℕ) : ∑ n ∈ range (P * k), F n = ((P * k : ℕ) : ℂ) * m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hshift (n : ℕ) : F (P * k + n) = F n := by
        rw [mul_comm P k, add_comm]; exact hp.nat_mul k n
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_add, add_mul]
      simp_rw [hshift]
      rw [show (P : ℂ) * m = _ from mul_div_cancel₀ _ (by exact_mod_cast hP.ne')]
  refine ⟨m, fun h => by simp [m, h], ?_⟩
  intro x hx
  let N := ⌊x⌋₊ + 1
  let k := N / P
  let u := N % P
  have hU : u < P := Nat.mod_lt _ hP
  have he : P * k + u = N := Nat.div_add_mod _ _
  have he' : ((P * k : ℕ) : ℝ) + u = ↑⌊x⌋₊ + (1 : ℝ) := by exact_mod_cast he
  have hx' : |((P * k : ℕ) : ℝ) - x| ≤ P := by
    rw [abs_le]
    have h1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hu' : (u : ℝ) < P := by exact_mod_cast hU
    constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x, Nat.cast_nonneg (α := ℝ) u]
  have hI : Icc 0 ⌊x⌋₊ = range (P * k + u) := by rw [he]; ext; simp [N]
  rw [hI, sum_range_add, hperiod, add_sub_right_comm, ← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have htail : ‖∑ n ∈ range u, F (P * k + n)‖ ≤ u :=
    (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := range u) fun n _ => hf (P * k + n))
  linarith [mul_le_of_le_one_right (abs_nonneg (((P * k : ℕ) : ℝ) - x)) hm,
    (show (u : ℝ) < P by exact_mod_cast hU)]

private lemma dilated_error (F : ℕ → ℂ) (hF : ∀ m n, F (m * n) = F m * F n)
    (hf : ∀ n, ‖F n‖ ≤ 1) {m : ℂ} {B : ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → ‖(∑ n ∈ Icc 0 ⌊x⌋₊, F n) - x * m‖ ≤ B)
    {l : ℕ} (hl : 0 < l) (x : ℝ) (hx : 0 ≤ x) :
    ‖(∑ n ∈ Icc 0 ⌊x⌋₊ with l ∣ n, F n) - x * (F l * m / l)‖ ≤ B := by
  have he : (∑ n ∈ Icc 0 ⌊x⌋₊ with l ∣ n, F n) =
      F l * ∑ n ∈ Icc 0 ⌊x / (l : ℝ)⌋₊, F n := by
    rw [mul_sum]
    symm
    refine sum_bij' (fun n _ => l * n) (fun n _ => n / l) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      have hn' := (Nat.le_floor_iff (by positivity : 0 ≤ x / (l : ℝ))).mp (mem_Icc.mp hn).2
      rw [le_div_iff₀' (by positivity)] at hn'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff hx).mpr
        (by rw [Nat.cast_mul]; exact hn')⟩, dvd_mul_right ..⟩
    · intro n hn
      obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
      refine mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
      rw [le_div_iff₀' (by positivity), ← Nat.cast_mul, Nat.mul_div_cancel' hn2]
      exact (Nat.le_floor_iff hx).mp (mem_Icc.mp hn1).2
    · exact fun _ _ => Nat.mul_div_cancel_left _ hl
    · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
    · exact fun _ _ => (hF _ _).symm
  rw [he, show (x : ℂ) * (F l * m / l) = F l * (↑(x / (l : ℝ)) * m) by push_cast; ring,
    ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf l)).trans (h _ (by positivity))

private noncomputable def corr {T : ℝ} {R : ℕ} (a : Weight R) (i j : Family T) (n : ℕ) :=
  (a.val n : ℂ) ^ 2 * pairChar i j n

private lemma corr_error {T : ℝ} (a : Weight ⌈T⌉₊) (i j : Family T) :
    ∃ m : ℂ, (j ≠ i → m = 0) ∧ ∀ x : ℝ, 0 ≤ x →
      ‖(∑ n ∈ Icc 0 ⌊x⌋₊, corr a i j n) - x * m‖ ≤ 3 * (⌈T⌉₊ : ℝ) ^ 4 := by
  let F := pairChar i j
  obtain ⟨P, hP, hR, hper, hzero⟩ := pairChar_period i j
  obtain ⟨m, hm, h⟩ := periodic_error F hP hper (pairChar_norm i j)
  have hmul (d e : ℕ) : F (d * e) = F d * F e := by
    simp only [F, pairChar, Nat.cast_mul, map_mul]
    ring
  let D := a.D ×ˢ a.D
  let L (p : ℕ × ℕ) := p.1.lcm p.2
  let W (p : ℕ × ℕ) := (a.w p.1 : ℂ) * (a.w p.2 : ℂ)
  refine ⟨∑ p ∈ D, W p * (F (L p) * m / L p), fun hne => by simp [hm (hzero hne)], ?_⟩
  intro x hx
  have he : (∑ n ∈ Icc 0 ⌊x⌋₊, corr a i j n) = ∑ p ∈ D,
      W p * ∑ n ∈ Icc 0 ⌊x⌋₊ with L p ∣ n, F n := by
    simp only [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    unfold D
    rw [corr, Weight.val, sieveValue, Complex.ofReal_sum, sq, sum_mul_sum, sum_product]
    simp only [sum_mul]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    by_cases h₁ : d ∣ n <;> by_cases h₂ : e ∣ n <;>
      simp [W, L, Nat.lcm_dvd_iff, h₁, h₂, F]
  rw [he, mul_sum, ← sum_sub_distrib]
  have hcard : (a.D.card : ℝ) ≤ ⌈T⌉₊ := by
    have hsub : a.D ⊆ Icc 1 ⌈T⌉₊ := fun d hd => mem_Icc.mpr (a.support d hd)
    exact_mod_cast (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ ∑ _p ∈ D, 3 * (P : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have hl : 0 < L p := Nat.lcm_pos (a.support _ h1).1 (a.support _ h2).1
      have hw : ‖W p‖ ≤ 1 := by
        simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (a.bound _ h1)).trans (a.bound _ h2)
      rw [mul_left_comm (x : ℂ) (W p), ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans
        (dilated_error F hmul (pairChar_norm i j) h hl x hx)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, show D = a.D ×ˢ a.D from rfl, card_product, Nat.cast_mul]
      calc
        _ ≤ (⌈T⌉₊ : ℝ) * ⌈T⌉₊ * (3 * (⌈T⌉₊ : ℝ) ^ 2) := by gcongr
        _ = _ := by ring

open MeasureTheory

private noncomputable def cpower (z : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (z - 1)

private noncomputable def window (x y : ℝ) := Ioc ⌊exp x⌋₊ ⌊exp y⌋₊

private noncomputable def mainTerm (z : ℂ) (x y : ℝ) : ℂ :=
  (Complex.exp (y * z) - Complex.exp (x * z)) / z

private lemma power_integral {z : ℂ} (hz : 0 < z.re) {x y : ℝ} (hxy : x ≤ y) :
    (∫ t in Set.Ioc (exp x) (exp y), cpower z t) = mainTerm z x y := by
  rw [← intervalIntegral.integral_of_le (exp_le_exp.mpr hxy)]
  unfold cpower mainTerm
  rw [integral_cpow (Or.inl (by simp; linarith)), sub_add_cancel,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos y).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos x).ne'),
    ← Complex.ofReal_log (exp_pos y).le, ← Complex.ofReal_log (exp_pos x).le, log_exp, log_exp]

private lemma cpower_endpoint (z : ℂ) {x : ℝ} (hx : 0 < x) :
    cpower z x * ↑x = (x : ℂ) ^ z := by
  rw [cpower, Complex.cpow_sub _ _ (by exact_mod_cast hx.ne'), Complex.cpow_one,
    div_mul_cancel₀ _ (by exact_mod_cast hx.ne')]

private lemma abel_error_integral {z : ℂ} (hz : z.re ≤ 1 / 2) {B a b : ℝ} (hb : 0 ≤ B)
    (ha : 1 ≤ a) (E : ℝ → ℂ) (hE : ∀ x : ℝ, 0 ≤ x → ‖E x‖ ≤ B) :
    ‖∫ t in Set.Ioc a b, deriv (cpower z) t * E t‖ ≤
      ‖z - 1‖ * B * (2 * a ^ (-(1 / 2) : ℝ)) := by
  have ha' : 0 < a := by linarith
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e, Complex.one_re] at hz; linarith)
  have hint := integrableOn_Ioi_rpow_of_lt (show (-3 / 2 : ℝ) < -1 by norm_num) ha'
  have hsub : Set.Ioc a b ⊆ Set.Ioi a := fun _ h => h.1
  calc
    _ ≤ ∫ t in Set.Ioc a b, ‖z - 1‖ * B * t ^ (-3 / 2 : ℝ) := by
      refine norm_integral_le_of_norm_le ((hint.mono_set hsub).const_mul _) ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      have ht' := ha'.trans ht.1
      rw [show deriv (cpower z) t = _ from (hasDerivAt_ofReal_cpow_const ht'.ne' hz').deriv,
        norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', mul_right_comm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hE _ ht'.le) (norm_nonneg _))
        (Real.rpow_le_rpow_of_exponent_le (ha.trans ht.1.le) (by simp; linarith))
        (by positivity) (by positivity)
    _ ≤ ‖z - 1‖ * B * ∫ t in Set.Ioi a, t ^ (-3 / 2 : ℝ) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub)
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        (Real.rpow_nonneg (ha'.trans ht).le _)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ha',
        show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]
      ring

-- Compare a sharp Dirichlet sum with its continuous main term. The remainder is
-- uniform in the upper limit, which may be much larger than the lower limit.
private lemma abel_window {z m : ℂ} (hz : 0 < z.re) (hz' : z.re ≤ 1 / 2)
    {x y B : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hB : 0 ≤ B) {F : ℕ → ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → ‖(∑ n ∈ Icc 0 ⌊t⌋₊, F n) - t * m‖ ≤ B) :
    ‖(∑ n ∈ window x y, cpower z n * F n) - mainTerm z x y * m‖ ≤
      (2 + 2 * ‖z - 1‖) * B * (exp x) ^ (-(1 / 2) : ℝ) := by
  let f := cpower z
  let A (t : ℝ) := ∑ n ∈ Icc 0 ⌊t⌋₊, F n
  let E (t : ℝ) := A t - t * m
  let a := exp x
  let b := exp y
  have ha := exp_pos x
  have hb := exp_pos y
  have hab : a ≤ b := exp_le_exp.mpr hxy
  have h1 : 1 ≤ a := one_le_exp hx
  have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e, Complex.one_re] at hz'; linarith)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f ((z - 1) * (t : ℂ) ^ (z - 1 - 1)) t :=
    hasDerivAt_ofReal_cpow_const ht.ne' hz0
  have hg : ContinuousOn (deriv f) (Set.Icc a b) := by
    apply ContinuousOn.congr (f := fun t : ℝ => (z - 1) * (t : ℂ) ^ (z - 1 - 1))
    · exact continuousOn_const.mul (fun t ht => (Complex.continuousAt_ofReal_cpow_const _ _
        (.inr (ha.trans_le ht.1).ne')).continuousWithinAt)
    · exact fun t ht => (hd t (ha.trans_le ht.1)).deriv
  have hi : IntegrableOn (deriv f) (Set.Icc a b) := hg.integrableOn_Icc
  have hmain := sum_mul_eq_sub_sub_integral_mul F ha.le hab
    (fun t ht => (hd t (ha.trans_le ht.1)).differentiableAt) hi
  have he : (∫ t in Set.Ioc a b, deriv f t * E t) =
      (∫ t in Set.Ioc a b, deriv f t * A t) - ((z - 1) * mainTerm z x y) * m := by
    have hm : IntegrableOn (fun t : ℝ => deriv f t * (t * m)) (Set.Ioc a b) :=
      (hg.mul (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).integrableOn_Icc
        |>.mono_set Set.Ioc_subset_Icc_self
    simp only [E, mul_sub]
    rw [integral_sub ((integrableOn_mul_sum_Icc F (m := 0) ha.le hi).mono_set
      Set.Ioc_subset_Icc_self) hm]
    congr 1
    rw [← power_integral hz hxy, ← integral_const_mul, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht' := ha.trans ht.1
    rw [(hd t ht').deriv, ← mul_assoc, mul_assoc (z - 1) _ (t : ℂ),
      show (t : ℂ) ^ (z - 1 - 1) * t = (t : ℂ) ^ (z - 1) from cpower_endpoint _ ht']
    rfl
  have hend (u : ℝ) (hu : a ≤ u) : ‖f u * E u‖ ≤ a ^ (-(1 / 2) : ℝ) * B := by
    change ‖(u : ℂ) ^ (z - 1) * E u‖ ≤ _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hu)]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (h1.trans hu) (by simp; linarith :
      (z - 1).re ≤ -(1 / 2))).trans (Real.rpow_le_rpow_of_nonpos ha hu (by norm_num)))
        (h _ (ha.trans_le hu).le) (norm_nonneg _) (by positivity)
  have he' : f b * b - f a * a = mainTerm z x y * z := by
    rw [show f = cpower z from rfl, cpower_endpoint z hb, cpower_endpoint z ha,
      mainTerm, div_mul_cancel₀ _ (by intro e; rw [e, Complex.zero_re] at hz; linarith)]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hb.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
      ← Complex.ofReal_log hb.le, ← Complex.ofReal_log ha.le, log_exp, log_exp]
  have herr : (∑ n ∈ window x y, cpower z n * F n) - mainTerm z x y * m =
      f b * E b - f a * E a - ∫ t in Set.Ioc a b, deriv f t * E t := by
    change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * F n) - _ = _
    rw [hmain, he]
    change f b * A b - f a * A a - (∫ t in Set.Ioc a b, deriv f t * A t) - _ = _
    unfold E
    linear_combination m * he'
  rw [herr]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    (hend b hab) (hend a le_rfl))) (abel_error_integral hz' hB h1 E h (b := b))).trans ?_)
  unfold a
  exact le_of_eq (by ring)

private lemma sharp_error {F : ℕ → ℂ} {m z : ℂ} {R x y : ℝ} (hR : 1 ≤ R)
    (h : ∀ t : ℝ, 0 ≤ t → ‖(∑ n ∈ Icc 0 ⌊t⌋₊, F n) - t * m‖ ≤ 3 * R ^ 4)
    (hz : 0 < z.re) (hz' : z.re ≤ 1 / 2) (hzn : ‖z‖ ≤ 4 * R)
    (hx : 24 * log R ≤ x) (hxy : x ≤ y) :
    ‖(∑ n ∈ window x y, cpower z n * F n) - mainTerm z x y * m‖ ≤ 64 / R ^ 4 := by
  have hr : 0 < R := by linarith
  have hlog := log_nonneg hR
  have h0 : 0 ≤ x := by linarith
  have h₁ : (2 + 2 * ‖z - 1‖) ≤ 12 * R := by
    linarith [norm_sub_le z 1, norm_one (α := ℂ)]
  have h₂ : (exp x) ^ (-(1 / 2) : ℝ) ≤ (R ^ 12)⁻¹ := by
    rw [Real.rpow_def_of_pos (exp_pos _), log_exp,
      show R ^ 12 = exp (↑(12 : ℕ) * log R) by rw [Real.exp_nat_mul, Real.exp_log hr],
      ← Real.exp_neg, Real.exp_le_exp]
    push_cast
    linarith
  refine (abel_window hz hz' h0 hxy (by positivity) h).trans ?_
  calc
    _ ≤ (12 * R) * (3 * R ^ 4) * (R ^ 12)⁻¹ := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [one_le_pow₀ hR (n := 3)]

private lemma length_control {T σ : ℝ} (ht : 2 ≤ T) (hσ : σ < 1)
    (hnear : depth T σ ≤ log T / 1000) :
    1 ≤ depth T σ ∧ 1000 ≤ log T ∧ log T ≤ log ⌈T⌉₊ ∧ log ⌈T⌉₊ ≤ 2 * log T := by
  have ht' : 0 < T := by linarith
  have hd : 1 ≤ depth T σ := le_add_of_nonneg_right
    (mul_nonneg (by linarith) (log_nonneg (by linarith)))
  have hr := Nat.le_ceil T
  have h := Real.log_le_log (ht'.trans_le hr)
    (show (⌈T⌉₊ : ℝ) ≤ T ^ 2 by nlinarith [Nat.ceil_lt_add_one ht'.le])
  rw [Real.log_pow] at h
  push_cast at h
  exact ⟨hd, by linarith, Real.log_le_log ht' hr, h⟩

-- A short interval in logarithmic coordinates bounds the mean of the sieve
-- coefficients. Using a positive auxiliary exponent avoids the pole at zero.
private lemma mean_lower {L : ℝ} (hl : 0 < L) :
    L ≤ ‖mainTerm (↑(1 / L : ℝ)) (24 * L) (25 * L)‖ := by
  have h (c : ℝ) : ((c * L : ℝ) : ℂ) * ↑(1 / L : ℝ) = c := by
    rw [← Complex.ofReal_mul, mul_one_div, mul_div_cancel_right₀ _ hl.ne']
  rw [mainTerm, h, h, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    le_div_iff₀ (by positivity), mul_one_div_cancel hl.ne']
  refine le_trans ?_ (abs_norm_sub_norm_le _ _ |>.trans' (le_abs_self _))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_re,
    show (25 : ℝ) = 24 + 1 by norm_num, exp_add]
  nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 24), Real.add_one_le_exp 1]

private lemma corr_trial {T σ : ℝ} (ht : 2 ≤ T) (hσ : σ < 1)
    (hnear : depth T σ ≤ log T / 1000) (a : Weight ⌈T⌉₊) (i j : Family T)
    {n : ℕ} (hn : 2 ≤ n) (hn' : (n : ℝ) ≤ exp (25 * log ⌈T⌉₊)) :
    ‖cpower (↑(1 / log ⌈T⌉₊ : ℝ)) n * corr a i j n‖ ≤
      exp (125 * depth T σ) * (mass (shift T σ) n * a.val n ^ 2) := by
  obtain ⟨hd, hl, hR, hR'⟩ := length_control ht hσ hnear
  let L := log ⌈T⌉₊
  have hL : 0 < L := by unfold L; linarith
  have hlog : 0 < log T := by linarith
  have h0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 ≤ log n := log_natCast_nonneg _
  have hln' := Real.log_le_log h0 hn'
  rw [log_exp] at hln'
  have h₁ : log n * (1 / L) ≤ 25 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hL]; exact hln'
  have h₂ : log n * (2 * depth T σ / log T) ≤ 100 * depth T σ := by
    rw [← mul_div_assoc, div_le_iff₀ hlog]
    have hj : log n ≤ 50 * log T := by linarith
    linarith [mul_le_mul_of_nonneg_right hj (show 0 ≤ depth T σ by linarith)]
  have hh : (n : ℝ) ^ (1 / L - 1) ≤ exp (125 * depth T σ) * mass (shift T σ) n := by
    rw [mass, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h0, ← exp_add, exp_le_exp]
    unfold shift
    linarith
  rw [corr, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    cpower, Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.sub_re, Complex.ofReal_re,
    Complex.one_re, ← mul_assoc (exp _) (mass _ _)]
  exact mul_le_mul hh (mul_le_of_le_one_right (sq_nonneg _) (pairChar_norm _ _ _))
    (by positivity) (mul_nonneg (exp_pos _).le (mass_nonneg _ _))

private lemma corr_mean {T σ : ℝ} (ht : 2 ≤ T) (hσ : σ < 1)
    (hnear : depth T σ ≤ log T / 1000) (a : Weight ⌈T⌉₊) (i j : Family T)
    (ha : ∀ N, ∑ n ∈ Icc 2 N, mass (shift T σ) n * a.val n ^ 2 ≤ 2 * exp (-2 * depth T σ))
    {m : ℂ} (h : ∀ x : ℝ, 0 ≤ x → ‖(∑ n ∈ Icc 0 ⌊x⌋₊, corr a i j n) - x * m‖ ≤
      3 * (⌈T⌉₊ : ℝ) ^ 4) :
    log ⌈T⌉₊ * ‖m‖ ≤ 66 * exp (125 * depth T σ) := by
  obtain ⟨hd, hl, hR, hR'⟩ := length_control ht hσ hnear
  let L := log ⌈T⌉₊
  let z : ℂ := ↑(1 / L : ℝ)
  have hL : 1000 ≤ L := hl.trans hR
  have hl0 : 0 < L := by linarith
  have h1 : 1 ≤ (⌈T⌉₊ : ℝ) := by linarith [Nat.le_ceil T]
  have hz : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he := sharp_error (z := z) h1 h (by exact div_pos one_pos hl0) (by simpa [z] using hz)
    (by unfold z; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
    le_rfl (show 24 * L ≤ 25 * L by linarith)
  let W := window (24 * L) (25 * L)
  have hsub : W ⊆ Icc 2 ⌊exp (25 * L)⌋₊ := by
    intro n hn
    have h2 : 1 ≤ ⌊exp (24 * L)⌋₊ := (Nat.one_le_floor_iff _).mpr (one_le_exp (by positivity))
    exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
  have huv : ‖∑ n ∈ W, cpower z n * corr a i j n‖ ≤ exp (125 * depth T σ) * 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ W, exp (125 * depth T σ) * (mass (shift T σ) n * a.val n ^ 2) := by
        refine sum_le_sum fun n hn => corr_trial ht hσ hnear a i j (mem_Icc.mp (hsub hn)).1 ?_
        exact (Nat.le_floor_iff (exp_pos _).le).mp (mem_Icc.mp (hsub hn)).2
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        refine (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
          mul_nonneg (mass_nonneg _ _) (sq_nonneg _))).trans ((ha _).trans ?_)
        exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))
  have hs : 64 / (⌈T⌉₊ : ℝ) ^ 4 ≤ 64 := div_le_self (by norm_num) (one_le_pow₀ h1)
  refine (mul_le_mul_of_nonneg_right (mean_lower hl0) (norm_nonneg m)).trans ?_
  rw [← norm_mul]
  rw [norm_sub_rev] at he
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (he.trans hs) huv).trans ?_)
  linarith [one_le_exp (by linarith : 0 ≤ 125 * depth T σ)]

-- Average translates of the sharp multiplicative interval, using a mesh fine enough
-- to keep the geometric progression away from any nonzero resonance.
private noncomputable def offset (L : ℝ) (M k : ℕ) := (k : ℝ) * (L / M)

private noncomputable def band (L : ℝ) (M k : ℕ) :=
  window (24 * L + offset L M k) (10000 * L + offset L M k)

private lemma offset_bounds {L : ℝ} (hl : 0 < L) {M k : ℕ} (hk : k ∈ range M) :
    0 ≤ offset L M k ∧ offset L M k ≤ L := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_range.mp hk))
  unfold offset
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hM, mul_comm L]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hk).le) hl.le

private lemma translated_main (z : ℂ) (L : ℝ) (M k : ℕ) :
    mainTerm z (24 * L + offset L M k) (10000 * L + offset L M k) =
      mainTerm z (24 * L) (10000 * L) * Complex.exp ((offset L M k : ℂ) * z) := by
  simp only [mainTerm, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

private lemma geometric_bound {L : ℝ} {M : ℕ} {z : ℂ} (hl : 0 < L) (hM : 0 < M)
    (hz : 0 < z.re) (hmesh : 2 * L * ‖z‖ ≤ M) :
    ‖∑ k ∈ range M, Complex.exp ((offset L M k : ℂ) * z)‖ * (L * ‖z‖) ≤
      4 * M * exp (L * z.re) := by
  let t := (L : ℂ) * z / (M : ℂ)
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMt : (M : ℂ) * t = (L : ℂ) * z := mul_div_cancel₀ _ hM'
  have hnt : (M : ℝ) * ‖t‖ = L * ‖z‖ := by
    have h := congrArg norm hMt
    simpa only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hl.le]
      using h
  have ht : ‖t‖ ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < M)
    linarith
  have hlow : ‖t‖ ≤ 2 * ‖Complex.exp t - 1‖ := by
    have h := Complex.norm_exp_sub_one_sub_id_le (show ‖t‖ ≤ 1 by linarith)
    rw [norm_sub_rev] at h
    nlinarith [norm_le_norm_sub_add t (Complex.exp t - 1), norm_nonneg t]
  let G := ∑ k ∈ range M, Complex.exp t ^ k
  have hg : ‖G‖ * ‖Complex.exp t - 1‖ ≤ 2 * exp (L * z.re) := by
    rw [← norm_mul, show G * (Complex.exp t - 1) = _ from geom_sum_mul _ _,
      ← Complex.exp_nat_mul, hMt]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.re_ofReal_mul, norm_one]
    linarith [Real.one_le_exp (mul_nonneg hl.le hz.le)]
  have hterm (k : ℕ) : Complex.exp ((offset L M k : ℂ) * z) = Complex.exp t ^ k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    unfold offset t
    push_cast
    ring
  simp_rw [hterm]
  rw [← hnt, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow (norm_nonneg G))
    (Nat.cast_nonneg M)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) M)]

private lemma endpoint_bound {L : ℝ} {z : ℂ} (hl : 0 < L) (hz : 0 < z.re) :
    ‖mainTerm z (24 * L) (10000 * L)‖ * ‖z‖ ≤ 2 * exp (10000 * (L * z.re)) := by
  have hn : z ≠ 0 := by intro e; rw [e, Complex.zero_re] at hz; exact hz.false
  rw [mainTerm, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    mul_assoc, mul_assoc, two_mul]
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (by gcongr; norm_num))

private lemma main_bound {L d : ℝ} {M k : ℕ} {z m : ℂ} (hl : 0 < L) (hM : 0 < M)
    (hz : 0 < z.re) (hmesh : 2 * L * ‖z‖ ≤ M) (hd : 1 ≤ d)
    (hre : L * z.re ≤ 8 * d) (hk : (k : ℝ) + 1 ≤ 2 * (L * ‖z‖))
    (hm : L * ‖m‖ ≤ 66 * exp (125 * d)) :
    ‖∑ r ∈ range M, mainTerm z (24 * L + offset L M r) (10000 * L + offset L M r) * m‖ ≤
      M * (exp (90000 * d) * profile k) := by
  simp_rw [translated_main]
  rw [← sum_mul, ← mul_sum, norm_mul, norm_mul]
  let G := ‖∑ r ∈ range M, Complex.exp ((offset L M r : ℂ) * z)‖
  let A := ‖mainTerm z (24 * L) (10000 * L)‖
  have hG : 0 ≤ G := norm_nonneg _
  have hA : 0 ≤ A := norm_nonneg _
  rw [profile, mul_one_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ A * G * ‖m‖ * (2 * (L * ‖z‖)) ^ 2 := by gcongr
    _ = 4 * (A * ‖z‖) * (G * (L * ‖z‖)) * (L * ‖m‖) := by ring
    _ ≤ 4 * (2 * exp (10000 * (L * z.re))) * (4 * M * exp (L * z.re)) *
        (66 * exp (125 * d)) := by
      have ha : A * ‖z‖ ≤ _ := endpoint_bound hl hz
      have hg : G * (L * ‖z‖) ≤ _ := geometric_bound hl hM hz hmesh
      gcongr
    _ = M * (2112 * exp (10000 * (L * z.re) + L * z.re + 125 * d)) := by
      rw [exp_add, exp_add]; ring
    _ ≤ _ := by
      have hh : 2112 ≤ exp (2112 * d) := by linarith [Real.add_one_le_exp (2112 * d)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
      rw [← exp_add, Real.exp_le_exp]
      linarith

private noncomputable def frequency {T : ℝ} (σ : ℝ) (i j : Event T) :=
  ((shift T σ : ℂ) + 1) - (i.2.1 + conj j.2.1)

private lemma frequency_bounds {T σ : ℝ} (ht : 2 ≤ T) (hσ : σ < 1)
    (hnear : depth T σ ≤ log T / 1000) {i j : Event T}
    (hi : i ∈ events T σ) (hj : j ∈ events T σ) :
    let z := frequency σ i j
    let L := log ⌈T⌉₊
    0 < z.re ∧ z.re ≤ 1 / 2 ∧ ‖z‖ ≤ 4 * (⌈T⌉₊ : ℝ) ∧ L * z.re ≤ 8 * depth T σ ∧
      (separation i j : ℝ) + 1 ≤ 2 * (L * ‖z‖) := by
  intro z L
  obtain ⟨hd, hl, hR, hR'⟩ := length_control ht hσ hnear
  have h0 : 0 < log T := by linarith
  obtain ⟨hi1, _, hi2, hi3, -⟩ := (event_mem hi).1
  obtain ⟨hj1, _, hj2, hj3, -⟩ := (event_mem hj).1
  have hre : z.re = shift T σ + 1 - (i.2.1.re + j.2.1.re) := by simp [z, frequency]
  have him : z.im = j.2.1.im - i.2.1.im := by simp [z, frequency]; ring
  have he : z.re * log T = 2 * depth T σ + (2 - (i.2.1.re + j.2.1.re)) * log T := by
    rw [hre, shift]
    field_simp; ring
  have hu : z.re * log T ≤ 4 * depth T σ := by
    have h := mul_le_mul_of_nonneg_right (add_le_add hi1 hj1) h0.le
    unfold depth at *
    linarith
  have hz : 1 ≤ z.re * log T := by
    linarith [mul_nonneg (show 0 ≤ 2 - (i.2.1.re + j.2.1.re) by linarith) h0.le]
  have hz' : 0 < z.re := pos_of_mul_pos_left (by linarith : 0 < z.re * log T) h0.le
  have hs : z.re ≤ 1 / 2 := le_of_mul_le_mul_right (by linarith) h0
  refine ⟨hz', hs, ?_, ?_, ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [him, abs_of_pos hz']
    linarith [abs_sub j.2.1.im i.2.1.im, Nat.le_ceil T]
  · change log ⌈T⌉₊ * z.re ≤ _
    linarith [mul_le_mul_of_nonneg_right hR' hz'.le]
  · have hsep : (separation i j : ℝ) ≤ |z.im| * log T := by
      rw [him]
      exact Nat.floor_le (mul_nonneg (abs_nonneg _) h0.le)
    change _ ≤ 2 * (log ⌈T⌉₊ * ‖z‖)
    linarith [mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) h0.le,
      mul_le_mul_of_nonneg_right (Complex.re_le_norm z) h0.le,
      mul_le_mul_of_nonneg_right hR (norm_nonneg z)]

private noncomputable def coverage (L : ℝ) (M n : ℕ) : ℝ :=
  (∑ k ∈ range M, if n ∈ band L M k then (1 : ℝ) else 0) / M

private lemma coverage_nonneg (L : ℝ) (M n : ℕ) : 0 ≤ coverage L M n := by
  unfold coverage; positivity

private noncomputable def smoothed {R : ℕ} (a : Weight R) (s L : ℝ) (M n : ℕ) : ℂ :=
  ((a.val n / √(mass s n) * √(coverage L M n) : ℝ) : ℂ)

private lemma smoothed_sq {R : ℕ} (a : Weight R) (s L : ℝ) (M n : ℕ) :
    smoothed a s L M n * conj (smoothed a s L M n) =
      (a.val n : ℂ) ^ 2 * (n : ℂ) ^ (s : ℂ) * (coverage L M n : ℂ) := by
  rw [smoothed, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, mul_pow, div_pow,
    Real.sq_sqrt (mass_nonneg s n), Real.sq_sqrt (coverage_nonneg L M n), mass,
    Real.rpow_neg (by positivity), div_inv_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]

private lemma smoothed_product {T σ : ℝ} (a : Weight ⌈T⌉₊) (L : ℝ) (M : ℕ) (i j : Event T)
    (n : ℕ) :
    let w := smoothed a (shift T σ) L M
    test w i n * conj (test w j n) =
      coverage L M n * (cpower (frequency σ i j) n * corr a i.1 j.1 n) := by
  intro w
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : coverage L M 0 = 0 := by simp [coverage, band, window]
    simp [test, w, smoothed, h0]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have harg : (n : ℂ).arg ≠ π := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  have hc : conj ((n : ℂ) ^ j.2.1) = (n : ℂ) ^ conj j.2.1 := by
    simpa using (Complex.cpow_conj (n : ℂ) j.2.1 harg).symm
  have hp : cpower (frequency σ i j) n = (n : ℂ) ^ (shift T σ : ℂ) /
      ((n : ℂ) ^ i.2.1 * (n : ℂ) ^ conj j.2.1) := by
    rw [cpower, Complex.ofReal_natCast, frequency,
      show (shift T σ : ℂ) + 1 - (i.2.1 + conj j.2.1) - 1 =
        (shift T σ : ℂ) - (i.2.1 + conj j.2.1) by ring,
      Complex.cpow_sub _ _ hn', Complex.cpow_add _ _ hn']
  rw [test, test, map_div₀, map_mul, hc, div_mul_div_comm, mul_mul_mul_comm (w n),
    show w n * conj (w n) = _ from smoothed_sq a (shift T σ) L M n, hp, corr, pairChar]
  simp only [div_eq_mul_inv]
  ring

private lemma smoothed_central {R : ℕ} (hR : 1 < (R : ℝ)) (a : Weight R) (s : ℝ)
    {M : ℕ} (hM : 0 < M) (n : ℕ) (hn : n ∈ Ioc (R ^ 32) (R ^ 10000)) :
    smoothed a s (log R) M n = (a.val n : ℂ) / √(mass s n) := by
  have hr := zero_lt_one.trans hR
  have hL := log_pos hR
  have hcover : coverage (log R) M n = 1 := by
    have hm (k : ℕ) (hk : k ∈ range M) : n ∈ band (log R) M k := by
      obtain ⟨hk1, hk2⟩ := offset_bounds hL hk
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
      refine mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr ?_,
        (Nat.le_floor_iff (exp_pos _).le).mpr ?_⟩
      · refine lt_of_le_of_lt ?_ (Nat.cast_lt.mpr hn1)
        rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hr, exp_le_exp]
        push_cast
        linarith
      · refine (Nat.cast_le.mpr hn2).trans ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hr, exp_le_exp]
        push_cast
        linarith
    rw [coverage, sum_congr rfl (g := fun _ => (1 : ℝ)) (fun k hk => ite_eq_left (hm k hk)),
      sum_const, card_range, nsmul_eq_mul, mul_one, div_self (by positivity)]
  rw [smoothed, hcover, Real.sqrt_one, mul_one, Complex.ofReal_div]

private lemma coverage_sum (L : ℝ) (M N : ℕ) (f : ℕ → ℂ)
    (hs : ∀ k ∈ range M, band L M k ⊆ range N) :
    ∑ n ∈ range N, (coverage L M n : ℂ) * f n =
      (∑ k ∈ range M, ∑ n ∈ band L M k, f n) / (M : ℂ) := by
  simp only [coverage, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs k hk)]

private lemma gram_sum {T σ : ℝ} (a : Weight ⌈T⌉₊) (L : ℝ) (M N : ℕ) (i j : Event T)
    (hs : ∀ k ∈ range M, band L M k ⊆ range N) :
    gram N (smoothed a (shift T σ) L M) i j =
      ‖∑ k ∈ range M, ∑ n ∈ band L M k, cpower (frequency σ i j) n * corr a i.1 j.1 n‖ / M := by
  unfold gram
  have he (n : ℕ) := smoothed_product (σ := σ) a L M i j n
  dsimp only at he
  simp_rw [he]
  rw [coverage_sum L M N _ hs, norm_div, Complex.norm_natCast]

-- A smooth extension of the short weight keeps correlations summable in the vertical spacing.
open scoped Classical in
private lemma smooth_gram : ∃ E : ℝ, 8 ≤ E ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, σ < 1 →
    depth T σ ≤ log T / 1000 → ∀ a : Weight ⌈T⌉₊,
    (∀ N, ∑ n ∈ Icc 2 N, mass (shift T σ) n * a.val n ^ 2 ≤ 2 * exp (-2 * depth T σ)) →
    ∃ (N : ℕ) (w : ℕ → ℂ), ⌈T⌉₊ ^ 10000 < N ∧
      (∀ n ∈ Ioc (⌈T⌉₊ ^ 32) (⌈T⌉₊ ^ 10000), w n = (a.val n : ℂ) / √(mass (shift T σ) n)) ∧
      (∀ i ∈ events T σ, ∀ j ∈ events T σ, gram N w i j ≤ exp (E * depth T σ) *
        ((if j.1 = i.1 then profile (separation i j) else 0) + 1 / T ^ 4)) := by
  refine ⟨90000, by norm_num, ?_⟩
  intro T ht σ hσ hnear a ha
  obtain ⟨hd, hl, hR, hR'⟩ := length_control ht hσ hnear
  let R := (⌈T⌉₊ : ℝ)
  let L := log R
  have hr : 1 < R := lt_of_lt_of_le (by linarith) (Nat.le_ceil T)
  have hr0 := zero_lt_one.trans hr
  have hL : 0 < L := log_pos hr
  let M := ⌈8 * L * R⌉₊
  let N := ⌊exp (10001 * L)⌋₊ + 1
  have hm : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hn : ⌈T⌉₊ ^ 10000 < N := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_floor_iff (exp_pos _).le, Nat.cast_pow, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hr0, Real.exp_le_exp]
    change L * ↑(10000 : ℕ) ≤ 10001 * L
    push_cast
    linarith
  refine ⟨N, smoothed a (shift T σ) L M, hn, smoothed_central hr a _ hm, ?_⟩
  intro i hi j hj
  have hsub (k : ℕ) (hk : k ∈ range M) : band L M k ⊆ range N := by
    intro n hn'
    have hle := (offset_bounds hL hk).2
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Ioc.mp hn').2.trans (Nat.floor_mono
      (exp_le_exp.mpr (show 10000 * L + offset L M k ≤ 10001 * L by linarith)))))
  rw [gram_sum a L M N i j hsub, div_le_iff₀' (Nat.cast_pos.mpr hm)]
  obtain ⟨m, hm0, hdis⟩ := corr_error a i.1 j.1
  obtain ⟨hz, hz', hzn, hre, hk⟩ := frequency_bounds ht hσ hnear hi hj
  let z := frequency σ i j
  have hmesh : 2 * L * ‖z‖ ≤ M := by
    refine le_trans ?_ (Nat.le_ceil _)
    calc
      _ ≤ 2 * L * (4 * R) := mul_le_mul_of_nonneg_left hzn (by positivity)
      _ = _ := by ring
  let U (k : ℕ) := ∑ n ∈ band L M k, cpower z n * corr a i.1 j.1 n
  let V (k : ℕ) := mainTerm z (24 * L + offset L M k) (10000 * L + offset L M k) * m
  let C := exp (90000 * depth T σ)
  have hu : ‖(∑ k ∈ range M, U k) - ∑ k ∈ range M, V k‖ ≤ M * (C * (1 / T ^ 4)) := by
    rw [← sum_sub_distrib]
    have hC : 64 ≤ C := by unfold C; linarith [Real.add_one_le_exp (90000 * depth T σ)]
    have h64 : 64 / R ^ 4 ≤ C * (1 / T ^ 4) := by
      rw [mul_one_div]
      have ht' : 0 < T := by linarith
      have hTR : T ≤ R := Nat.le_ceil _
      gcongr
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ range M, C * (1 / T ^ 4) := by
        refine sum_le_sum fun k hkm => ?_
        have h1 := (offset_bounds hL hkm).1
        exact (sharp_error hr.le hdis hz hz' hzn (le_add_of_nonneg_right h1)
          (show 24 * L + offset L M k ≤ 10000 * L + offset L M k by linarith)).trans h64
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]
  have hv : ‖∑ k ∈ range M, V k‖ ≤
      M * (C * if j.1 = i.1 then profile (separation i j) else 0) := by
    split
    · exact main_bound hL hm hz hmesh hd hre hk (corr_mean ht hσ hnear a _ _ ha hdis)
    · rename_i hne
      simp [V, hm0 hne]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hu hv).trans ?_)
  unfold C
  exact le_of_eq (by ring)

private noncomputable def signal {S : ℕ} (s : ℝ) (L U : ℕ) (b : Weight S) (n : ℕ) : ℂ :=
  if n ∈ Ioc L U then ((-2 * √(mass s n) * b.val n : ℝ) : ℂ) else 0

private lemma signal_energy {S L U N : ℕ} {s : ℝ} (b : Weight S) (hl : 1 ≤ L)
    (hb : ∑ n ∈ Icc 2 U, mass s n * b.val n ^ 2 ≤ 2) :
    ∑ n ∈ range N, ‖signal s L U b n‖ ^ 2 ≤ 8 := by
  have hm : 0 ≤ ∑ n ∈ Icc 2 U, mass s n * b.val n ^ 2 :=
    sum_nonneg fun _ _ => mul_nonneg (mass_nonneg _ _) (sq_nonneg _)
  calc
    _ = 4 * ∑ n ∈ (range N).filter (fun n => n ∈ Ioc L U), mass s n * b.val n ^ 2 := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold signal
      split
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
          Real.sq_sqrt (mass_nonneg _ _)]
        ring
      · simp
    _ ≤ 4 * ∑ n ∈ Icc 2 U, mass s n * b.val n ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ =>
        mul_nonneg (mass_nonneg _ _) (sq_nonneg _)
      intro n hn
      obtain ⟨h1, h2⟩ := mem_Ioc.mp (mem_filter.mp hn).2
      exact mem_Icc.mpr ⟨by omega, h2⟩
    _ ≤ _ := by linarith

private lemma signal_detects {T : ℝ} {R S L U N : ℕ} {s : ℝ} (a : Weight R) (b : Weight S)
    (i : Event T) (hl : 1 ≤ L) (hlu : L ≤ U) (hn : U < N) (w : ℕ → ℂ)
    (hw : ∀ n ∈ Ioc L U, w n = (a.val n : ℂ) / √(mass s n))
    (h₁ : ‖∑ n ∈ Icc 1 U, probe a b i n‖ ≤ 1 / 4)
    (h₂ : ‖∑ n ∈ Icc 2 L, probe a b i n‖ ≤ 1 / 4) :
    1 ≤ (∑ n ∈ range N, signal s L U b n * test w i n).re := by
  have he : Icc 1 U = insert 1 (Icc 2 L ∪ Ioc L U) := by
    ext n; simp only [mem_Icc, mem_insert, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 2 L) (Ioc L U) := by
    rw [Finset.disjoint_left]; intro n h h'; exact (mem_Ioc.mp h').1.not_ge (mem_Icc.mp h).2
  have hone : probe a b i 1 = 1 := by simp [probe, Weight.val_one]
  rw [he, sum_insert (by simp [show ¬L < 1 by omega]), hone, sum_union hd] at h₁
  have hz : (∑ n ∈ range N, signal s L U b n * test w i n) =
      -2 * ∑ n ∈ Ioc L U, probe a b i n := by
    have hsub : Ioc L U ⊆ range N := fun n h => mem_range.mpr ((mem_Ioc.mp h).2.trans_lt hn)
    rw [← sum_subset hsub (by intro n _ h; simp [signal, h]), mul_sum]
    refine sum_congr rfl fun n h => ?_
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp h).1)
    have hp : (√(mass s n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hn0 _)).ne'
    rw [signal, ite_eq_left h, test, hw n h, probe]
    push_cast
    rw [div_eq_mul_inv _ ((n : ℂ) ^ i.2.1), div_eq_mul_inv _ ((n : ℂ) ^ i.2.1)]
    field_simp
  have h₃ := (Complex.re_le_norm _).trans h₁
  have h₄ := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h₂)
  rw [hz]
  norm_num [Complex.mul_re] at h₃ h₄ ⊢
  linarith

-- A common Dirichlet polynomial detects all the zeros. For distinct characters we
-- need cancellation, and for equal characters we need decay in the height difference.
open scoped Classical in
private lemma edge_detector : ∃ E : ℝ, 0 < E ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, σ < 1 →
    depth T σ ≤ log T / 1000 → ∃ (N : ℕ) (a w : ℕ → ℂ),
      (∑ n ∈ range N, ‖a n‖ ^ 2 ≤ exp (E * depth T σ)) ∧
      (∀ i ∈ events T σ, 1 ≤ (∑ n ∈ range N, a n * test w i n).re) ∧
      (∀ i ∈ events T σ, ∀ j ∈ events T σ, gram N w i j ≤ exp (E * depth T σ) *
        ((if j.1 = i.1 then profile (separation i j) else 0) + 1 / T ^ 4)) := by
  obtain ⟨E, hE, hg⟩ := smooth_gram
  refine ⟨E, by linarith, fun T ht σ hσ hnear => ?_⟩
  have hd : 1 ≤ depth T σ := le_add_of_nonneg_right
    (mul_nonneg (by linarith) (log_nonneg (by linarith)))
  have hr : 1 ≤ ⌈T⌉₊ := Nat.one_le_cast.mp (by linarith [Nat.le_ceil T] : (1 : ℝ) ≤ ⌈T⌉₊)
  have hshort := weight_choice ht hσ 1 le_rfl
  rw [show ⌈T⌉₊ ^ 1 = ⌈T⌉₊ from pow_one _, Nat.cast_one, mul_one] at hshort
  obtain ⟨a, ha⟩ := hshort
  obtain ⟨b, hb⟩ := weight_choice ht hσ 1000 (by norm_num)
  rw [show (-2 : ℝ) * ↑(1000 : ℕ) = -2000 by norm_num] at hb
  obtain ⟨N, w, hN, hw, hg'⟩ := hg T ht σ hσ hnear a ha
  refine ⟨N, signal (shift T σ) (⌈T⌉₊ ^ 32) (⌈T⌉₊ ^ 10000) b, w, ?_, ?_, hg'⟩
  · have hle : exp (-2000 * depth T σ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hb' : ∑ n ∈ Icc 2 (⌈T⌉₊ ^ 10000), mass (shift T σ) n * b.val n ^ 2 ≤ 2 :=
      (hb _).trans (by linarith)
    refine (signal_energy b (Nat.one_le_pow 32 _ hr) hb').trans ?_
    nlinarith [Real.add_one_le_exp (E * depth T σ)]
  · intro i hi
    refine signal_detects a b i (Nat.one_le_pow 32 _ hr) ?_ hN w hw
      (probe_truncation ht hσ hnear a b hi) (short_probe ht hσ hi a b ha hb)
    generalize hk : (10000 : ℕ) = k
    exact Nat.pow_le_pow_right hr (by omega)

private lemma totalZeros_edge : ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, σ < 1 →
    depth T σ ≤ log T / 1000 → totalZeros T σ ≤ B * exp (B * depth T σ) := by
  classical
  obtain ⟨A, hA, ha⟩ := totalZeros_crude
  obtain ⟨H, hH, ho⟩ := local_occupancy
  obtain ⟨E, hE, hdet⟩ := edge_detector
  let B := 2 * E + 1 + (2 * H + A)
  refine ⟨B, by unfold B; positivity, fun T hT σ hσ hnear => ?_⟩
  let d := depth T σ
  have ht : 0 < T := by linarith
  have hd : 0 ≤ d := by
    unfold d depth
    have := Real.log_nonneg (show 1 ≤ T by linarith)
    have := sub_nonneg.mpr hσ.le
    positivity
  obtain ⟨N, a, w, he, hs, hg⟩ := hdet T hT σ hσ hnear
  have hrow (i : Event T) (hi : i ∈ events T σ) :
      ∑ j ∈ events T σ, gram N w i j ≤ exp (E * d) * (2 * (H * d) + A) := by
    refine (sum_le_sum (hg i hi)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, events_card]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine add_le_add (profile_bound _ _ (by positivity) (ho T hT σ hσ hnear i hi)) ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    exact ha T hT σ
  rw [← events_card]
  refine (detection_bound _ N a (test w) (exp_pos _).le (by positivity) he hs hrow).trans ?_
  calc
    _ ≤ exp (E * d) * (exp (E * d) * ((2 * H + A) * exp d)) := by
      have h₁ := Real.add_one_le_exp d
      have h₂ := Real.one_le_exp hd
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left h₁ hH.le, mul_le_mul_of_nonneg_left h₂ hA.le]
    _ = (2 * H + A) * exp ((2 * E + 1) * d) := by
      rw [show (2 * E + 1) * d = E * d + E * d + d by ring, exp_add, exp_add]
      ring
    _ ≤ _ := by
      change _ ≤ B * exp (B * d)
      have h₁ : 2 * H + A ≤ B := by unfold B; linarith
      have h₂ : 2 * E + 1 ≤ B := by unfold B; linarith
      gcongr

end Internal

open Internal

/-- **Log-free zero-density estimate for prime moduli.** There is an absolute constant `C > 0`
such that for every real `T ≥ 2` and every real `σ`, the total number of zeros `s` of `L(s, χ)`
with `0 < re s < 1`, `σ ≤ re s` and `|im s| ≤ T`, counted with multiplicity over all nonprincipal
complex Dirichlet characters `χ` modulo primes `r ≤ T`, is at most `C T ^ (C (1 - σ))`. -/
theorem logFreeZeroDensityPrime :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ,
      ((∑ r ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime, zeroCount r σ T : ℕ) : ℝ) ≤
        C * T ^ (C * (1 - σ)) := by
  obtain ⟨A, hA, ha⟩ := totalZeros_crude
  obtain ⟨B, hB, hb⟩ := totalZeros_edge
  let D := max 4000 B
  let C := D + (A + B) * exp D
  have hd : 4000 ≤ D := le_max_left _ _
  have hc : D ≤ C := le_add_of_nonneg_right (by positivity)
  have hc' : 0 < C := by linarith
  refine ⟨C, hc', fun T hT σ => ?_⟩
  change totalZeros T σ ≤ _
  have hT' : 0 < T := by linarith
  by_cases hσ : 1 ≤ σ
  · rw [totalZeros_vanish _ _ hσ]; positivity
  have hlog := log_nonneg (show 1 ≤ T by linarith)
  have hy : 0 ≤ (1 - σ) * log T := mul_nonneg (by linarith) hlog
  have hp : 0 ≤ depth T σ := by unfold depth; linarith
  calc
    _ ≤ (A + B) * exp (D * depth T σ) := by
      by_cases h : depth T σ ≤ log T / 1000
      · refine (hb T hT σ (lt_of_not_ge hσ) h).trans ?_
        have hdb : B ≤ D := le_max_right _ _
        gcongr; linarith
      · refine (ha T hT σ).trans ?_
        have he : T ^ 4 ≤ exp (D * depth T σ) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hT', exp_le_exp]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hd hp]
        exact mul_le_mul (by linarith) he (by positivity) (by positivity)
    _ = (A + B) * exp D * exp (D * ((1 - σ) * log T)) := by
      rw [depth, mul_add, mul_one, Real.exp_add, mul_assoc]
    _ ≤ C * T ^ (C * (1 - σ)) := by
      rw [Real.rpow_def_of_pos hT', mul_comm (log T), mul_assoc C]
      exact mul_le_mul (le_add_of_nonneg_left (by linarith))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hy)) (by positivity) hc'.le

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
