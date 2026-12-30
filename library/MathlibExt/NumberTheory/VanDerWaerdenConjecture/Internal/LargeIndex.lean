/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.IndexFibres
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Van der Waerden's conjecture: trace-zero polynomials of large index

In degrees four and five, the number of trace-zero polynomials in Hunter's box for discriminant
`Y` whose index at each prime `ℓ > n` of a set is at least an exponent `v ℓ ≥ 2`, where the prime
powers `ℓ ^ v ℓ` multiply to about `Y`, is `O(Y ^ ((n + 2) / 4 - 1 / 2 + 1 / 1000))`.

M. Bhargava, "Galois groups of random integer polynomials and van der Waerden's Conjecture",
Annals of Mathematics 201 (2025), no. 2.

This proof uses ideas from the works above and makes no claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf

section FourFive

open scoped NNReal IntermediateField
/-- Monic trace-zero integer polynomials of degree `n` with Hunter's coefficient bounds, with
constant `c`, for a discriminant of size `Y`. -/
def hunterBox (n : ℕ) (c Y : ℝ) : Set ℤ[X] :=
  {q | q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
    ∀ i < n, |(q.coeff i : ℝ)| ≤ c * Y ^ (((n : ℝ) - i) / (2 * n - 2))}

/-- The `q ∈ hunterBox n c Y` for which some finite set of primes `ℓ > n` admits exponents
`2 ≤ v ℓ ≤ idx q ℓ` with product `P = ∏ ℓ, ℓ ^ v ℓ` over that set satisfying `Y ≤ C₀ * P` and
`P ≤ Y`. -/
def indexed (n : ℕ) (c C₀ Y : ℝ) : Set ℤ[X] :=
  {q ∈ hunterBox n c Y | ∃ s : Finset ℕ, ∃ v : ℕ → ℕ,
    (∀ ℓ ∈ s, ℓ.Prime ∧ n < ℓ ∧ 2 ≤ v ℓ ∧ v ℓ ≤ idx q ℓ) ∧
    Y ≤ C₀ * ∏ ℓ ∈ s, (ℓ : ℝ) ^ v ℓ ∧ ∏ ℓ ∈ s, (ℓ : ℝ) ^ v ℓ ≤ Y}

/-- For fixed `A ≥ 1` and every `ε > 0`, `A ^ ω(k) = O(k ^ ε)` for positive integers `k`. -/
private lemma pow_card_primeFactors_le (A : ℕ) (hA : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≠ 0 → (A : ℝ) ^ k.primeFactors.card ≤ C * (k : ℝ) ^ ε := by
  classical
  set P₀ : ℕ := ⌈(A : ℝ) ^ (1 / ε)⌉₊
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  refine ⟨(A : ℝ) ^ (P₀ + 1), by positivity, fun k hk ↦ ?_⟩
  set S := k.primeFactors
  have hsplit : (A : ℝ) ^ S.card =
      (∏ _p ∈ S.filter (· ≤ P₀), (A : ℝ)) * ∏ _p ∈ S.filter (fun p ↦ ¬ p ≤ P₀), (A : ℝ) := by
    rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_const]
  have hsmall : ∏ _p ∈ S.filter (· ≤ P₀), (A : ℝ) ≤ (A : ℝ) ^ (P₀ + 1) := by
    rw [Finset.prod_const]
    apply pow_le_pow_right₀ (by exact_mod_cast hA)
    calc (S.filter (· ≤ P₀)).card ≤ (Finset.range (P₀ + 1)).card :=
          Finset.card_le_card (fun p hp ↦ Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hp).2; omega))
      _ = P₀ + 1 := Finset.card_range _
  have hlarge : ∏ _p ∈ S.filter (fun p ↦ ¬ p ≤ P₀), (A : ℝ) ≤
      ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ P₀), (p : ℝ) ^ ε := by
    apply Finset.prod_le_prod₀ (fun _ _ ↦ hA0.le)
    intro p hp
    have hp' : P₀ < p := by have := (Finset.mem_filter.mp hp).2; omega
    have h1 : (A : ℝ) ^ (1 / ε) ≤ P₀ := Nat.le_ceil _
    have h2 : (A : ℝ) ^ (1 / ε) ≤ p := h1.trans (by exact_mod_cast hp'.le)
    calc (A : ℝ) = ((A : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul hA0.le, one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h2 hε.le
  have hprod : ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ P₀), (p : ℝ) ^ ε ≤ (k : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hε.le
    have hdvd : ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ P₀), p ∣ k :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd k)
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd
    calc ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ P₀), (p : ℝ)
        = ((∏ p ∈ S.filter (fun p ↦ ¬ p ≤ P₀), p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (k : ℝ) := by exact_mod_cast h3
  calc (A : ℝ) ^ S.card = _ := hsplit
    _ ≤ (A : ℝ) ^ (P₀ + 1) * ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ P₀), (p : ℝ) ^ ε :=
        mul_le_mul hsmall hlarge (Finset.prod_nonneg fun _ _ ↦ hA0.le) (by positivity)
    _ ≤ (A : ℝ) ^ (P₀ + 1) * (k : ℝ) ^ ε := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- A squarefull number is a square times a cube. -/
private lemma squarefull_eq {k : ℕ} (hk : k ≠ 0)
    (hsq : ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p) :
    ∃ a b : ℕ, k = a ^ 2 * b ^ 3 := by
  classical
  let x : ℕ → ℕ := fun p ↦
    if Even (k.factorization p) then k.factorization p / 2 else (k.factorization p - 3) / 2
  let y : ℕ → ℕ := fun p ↦ if Even (k.factorization p) then 0 else 1
  refine ⟨∏ p ∈ k.primeFactors, p ^ x p, ∏ p ∈ k.primeFactors, p ^ y p, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hk]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have h2 := hsq p hp
  simp only [x, y]
  split_ifs with he
  · obtain ⟨m, hm⟩ := he; omega
  · rw [Nat.not_even_iff_odd] at he; obtain ⟨m, hm⟩ := he; omega

/-- For `Y ≥ 1`, there are at most `C Y ^ (1 / 2 + 1 / 3000)` squarefull numbers up to `Y`. -/
private lemma squarefull_card : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
    (((Finset.Icc 1 ⌊Y⌋₊).filter fun k ↦ ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p).card : ℝ) ≤
      C * Y ^ ((1 : ℝ) / 2 + 1 / 3000) := by
  refine ⟨3001, fun Y hY ↦ ?_⟩
  set Sq := (Finset.Icc 1 ⌊Y⌋₊).filter fun k ↦ ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p
  have hrep : ∀ k ∈ Sq, ∃ ab : ℕ × ℕ, k = ab.1 ^ 2 * ab.2 ^ 3 := by
    intro k hk
    obtain ⟨hk1, hsq⟩ := Finset.mem_filter.mp hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk1).1; omega
    obtain ⟨a, b, h⟩ := squarefull_eq hk0 hsq
    exact ⟨(a, b), h⟩
  choose! rep hrep' using hrep
  set N₃ := ⌊Y⌋₊
  set sY := Real.sqrt Y
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 N₃).sigma (fun b ↦ Finset.Icc 1 ⌊sY / b⌋₊)
    |>.map ⟨fun x ↦ (x.2, x.1), fun x y h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)⟩
  have hmem : ∀ k ∈ Sq, rep k ∈ P := by
    intro k hk
    obtain ⟨hk1, -⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1', hkY⟩ := Finset.mem_Icc.mp hk1
    have he := hrep' k hk
    set a := (rep k).1
    set b := (rep k).2
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h] at he; simp at he; omega
      · exact h
    have hb : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h] at he; simp at he; omega
      · exact h
    have hkY' : (k : ℝ) ≤ Y := (Nat.cast_le.mpr hkY).trans (Nat.floor_le (by linarith))
    have habY : (a : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ Y := by
      have : ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ≤ Y := he ▸ hkY'
      exact_mod_cast this
    rw [Finset.mem_map]
    refine ⟨⟨b, a⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    refine ⟨⟨hb, ?_⟩, ⟨ha, ?_⟩⟩
    · apply Nat.le_floor
      have hb2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1
      have hb3 : (b : ℝ) ≤ (b : ℝ) ^ 3 := by
        calc (b : ℝ) = b * 1 := by ring
          _ ≤ b * b ^ 2 := by gcongr
          _ = b ^ 3 := by ring
      have ha2 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := one_le_pow₀ ha1
      have hb3' : (b : ℝ) ^ 3 ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
        have : (0 : ℝ) ≤ (b : ℝ) ^ 3 := by positivity
        nlinarith
      linarith
    · apply Nat.le_floor
      rw [le_div_iff₀ (by linarith)]
      have h1 : ((a : ℝ) * b) ^ 2 ≤ Y := by nlinarith
      have h2 : (a : ℝ) * b ≤ sY := Real.le_sqrt_of_sq_le h1
      linarith
  have hinj : Set.InjOn rep (Sq : Set ℕ) := by
    intro k hk k' hk' he
    rw [hrep' k hk, hrep' k' hk', he]
  have hcard1 : Sq.card ≤ P.card := by
    have := Finset.card_le_card_of_injOn rep (fun k hk ↦ hmem k hk) hinj
    exact this
  have hcardP : (P.card : ℝ) ≤ ∑ b ∈ Finset.Icc 1 N₃, sY / b := by
    rw [Finset.card_map, Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hharm : ∑ b ∈ Finset.Icc 1 N₃, sY / (b : ℝ) ≤ sY * (1 + Real.log N₃) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have h := harmonic_le_one_add_log N₃
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [div_eq_mul_inv] using h
  have hlog : Real.log N₃ ≤ 3000 * Y ^ ((1 : ℝ) / 3000) := by
    have hN : (N₃ : ℝ) ≤ Y := Nat.floor_le (by linarith)
    rcases Nat.eq_zero_or_pos N₃ with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    have h1 :=
      Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ N₃) (by norm_num : (0 : ℝ) < 1 / 3000)
    have h2 : (N₃ : ℝ) ^ ((1 : ℝ) / 3000) ≤ Y ^ ((1 : ℝ) / 3000) :=
      Real.rpow_le_rpow (by positivity) hN (by norm_num)
    have h3 : (N₃ : ℝ) ^ ((1 : ℝ) / 3000) / (1 / 3000) = 3000 * (N₃ : ℝ) ^ ((1 : ℝ) / 3000) := by
      ring
    linarith
  have hY0 : 0 ≤ Y := by linarith
  have hsY : sY = Y ^ ((1 : ℝ) / 2) := by rw [show sY = Real.sqrt Y from rfl, Real.sqrt_eq_rpow]
  have hY1 : 1 ≤ Y ^ ((1 : ℝ) / 3000) := Real.one_le_rpow hY (by norm_num)
  calc (Sq.card : ℝ) ≤ P.card := by exact_mod_cast hcard1
    _ ≤ sY * (1 + Real.log N₃) := hcardP.trans hharm
    _ ≤ sY * (3001 * Y ^ ((1 : ℝ) / 3000)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        linarith
    _ = 3001 * Y ^ ((1 : ℝ) / 2 + 1 / 3000) := by
        rw [hsY, Real.rpow_add (by linarith)]; ring

/-- If `ℓ` is prime and `0 < m < ℓ`, then `m` is nonzero in `ZMod ℓ`. -/
private lemma zmod_natCast_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ} (hm : 0 < m) (hml : m < ℓ) :
    (m : ZMod ℓ) ≠ 0 :=
  fun h ↦ Nat.not_dvd_of_pos_of_lt hm hml ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ m).mp h)

/-- For `n ≥ 1` and prime `ℓ > n`, over `ZMod ℓ` the index of a monic polynomial of degree `n` is
at most `n - 1`. -/
private lemma gi_le_pred {n ℓ : ℕ} [Fact ℓ.Prime] (hℓ : n < ℓ) (hn : 1 ≤ n) {f : (ZMod ℓ)[X]}
    (hf : f.Monic) (hfd : f.natDegree = n) : gi f ≤ n - 1 := by
  have h₁ : f.coeff n = 1 := hfd ▸ hf.coeff_natDegree
  have hc' : (derivative f).coeff (n - 1) = n := by
    rw [coeff_derivative, ← Nat.cast_succ, Nat.sub_add_cancel hn,
      show (n - 1).succ = n by omega, h₁, one_mul]
  have hnp : (n : ZMod ℓ) ≠ 0 := zmod_natCast_ne_zero (by omega) hℓ
  have hne : derivative f ≠ 0 := by intro he; rw [he, coeff_zero] at hc'; exact hnp hc'.symm
  have hle := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f (derivative f)) hne
  have hder := natDegree_derivative_le f
  change (EuclideanDomain.gcd f (derivative f)).natDegree ≤ n - 1
  omega

/-- For `n = 4` or `5` and prime `ℓ > n`, each `idxFibre ℓ n w t` with `w ≥ 2` has at most six
elements. -/
private lemma fibre_bound {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5) {ℓ : ℕ} [hl : Fact ℓ.Prime]
    (hℓ : n < ℓ)
    {w : ℕ} (hw : 2 ≤ w) (t : ℕ → ZMod ℓ) :
    (idxFibre ℓ n w t).Finite ∧ (idxFibre ℓ n w t).ncard ≤ 6 := by
  classical
  rcases lt_or_ge (n - 1) w with hbig | hsmall
  · have he : idxFibre ℓ n w t = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hf, hd, -, -⟩, hi⟩
      have := gi_le_pred hℓ (by omega) hf hd
      simp only [Set.mem_ofPred_eq] at hi
      omega
    rw [he]
    exact ⟨Set.finite_empty, by simp⟩
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    exact_mod_cast zmod_natCast_ne_zero (m := 2) (by norm_num) (by omega)
  rcases (show w = 2 ∨ w = n - 1 ∨ (w = 3 ∧ n = 5) by omega) with hw2 | hwn | ⟨hw3, hn⟩
  · subst hw2
    have hsub : idxFibre ℓ n 2 t ⊆ singular n (ZMod ℓ) ∩ topFibre (ZMod ℓ) n 2 t := by
      rintro f ⟨hft, hi⟩
      exact ⟨singular_of_gcd h2 hft.1 hft.2.1 hi, hft⟩
    rcases (show n = 4 ∨ n = 5 by omega) with hn' | hn'
    · subst hn'
      have h3 : (3 : ZMod ℓ) ≠ 0 := by
        exact_mod_cast zmod_natCast_ne_zero (m := 3) (by norm_num) (by omega)
      obtain ⟨hf, hc⟩ := singular_fibre_four h2 h3 t
      exact ⟨hf.subset hsub, (Set.ncard_le_ncard hsub hf).trans (hc.trans (by norm_num))⟩
    · subst hn'
      have h5 : (5 : ZMod ℓ) ≠ 0 := by
        exact_mod_cast zmod_natCast_ne_zero (m := 5) (by norm_num) (by omega)
      obtain ⟨hf, hc⟩ := singular_fibre_five h2 h5 t
      exact ⟨hf.subset hsub, (Set.ncard_le_ncard hsub hf).trans hc⟩
  · subst hwn
    obtain ⟨hf, hc⟩ := fibre_extreme (by omega : 3 ≤ n) hℓ t
    exact ⟨hf, hc.trans (by norm_num)⟩
  · subst hw3; subst hn
    obtain ⟨hf, hc⟩ := fibre_three_five hℓ t
    exact ⟨hf, hc.trans (by norm_num)⟩

/-- The factorization of a product of prime powers. -/
lemma factorization_prod_pow {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime) (v : ℕ → ℕ) (p : ℕ) :
    (∏ ℓ ∈ s, ℓ ^ v ℓ).factorization p = if p ∈ s then v p else 0 := by
  classical
  have h := Nat.factorization_prod_pow_eq_self (f := Finsupp.indicator s (fun x _ ↦ v x))
    (fun q hq ↦ hs _ (Finsupp.support_indicator_subset _ _ hq))
  rw [Finsupp.prod_indicator_index v (by simp)] at h
  simp [h, Finsupp.indicator_apply]

/-- If `w p ≤ m` for all `p ∈ s`, the product of the first `m` coefficient moduli equals
`∏ p ∈ s, p ^ w p`. -/
private lemma prod_moduli {s : Finset ℕ} (w : ℕ → ℕ) {m : ℕ} (hw : ∀ p ∈ s, w p ≤ m) :
    ∏ i ∈ Finset.range m, ∏ p ∈ s.filter (fun p ↦ i < w p), (p : ℝ) =
      ∏ p ∈ s, (p : ℝ) ^ w p := by
  classical
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [← Finset.prod_filter]
  have : (Finset.range m).filter (fun i ↦ i < w p) = Finset.range (w p) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; have := hw p hp; omega
  rw [this, Finset.prod_const, Finset.card_range]

/-- For `n = 4` or `5`, squarefull `1 ≤ k ≤ Y`, `c ≥ 1` and `i < n - 1`, the coefficient modulus
at `i` is at most its Hunter box bound. -/
private lemma modulus_le_box {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5) {k : ℕ} (hk : k ≠ 0)
    (hsq : ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p) {Y c : ℝ} (hY : (k : ℝ) ≤ Y)
    (hc : 1 ≤ c) {i : ℕ} (hi : i < n - 1) :
    ∏ p ∈ k.primeFactors.filter (fun p ↦ i < k.factorization p), (p : ℝ) ≤
      c * Y ^ (((n : ℝ) - i) / (2 * n - 2)) := by
  classical
  set sf := k.primeFactors.filter (fun p ↦ i < k.factorization p)
  set e : ℕ := max 2 (i + 1) with he
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hY1 : 1 ≤ Y := hk1.trans hY
  have hnat : (∏ p ∈ sf, p) ^ e ≤ k := by
    rw [← Finset.prod_pow]
    calc ∏ p ∈ sf, p ^ e ≤ ∏ p ∈ sf, p ^ k.factorization p := by
          apply Finset.prod_le_prod
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp1).pos
          have := hsq p hp1
          omega
      _ ≤ k := by
          apply Nat.le_of_dvd (Nat.pos_of_ne_zero hk)
          refine (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans ?_
          rw [← Nat.prod_primeFactors_pow_factorization hk]
  set D := ∏ p ∈ sf, (p : ℝ)
  have hD0 : 0 ≤ D := Finset.prod_nonneg fun p _ ↦ by positivity
  have hDe : D ^ e ≤ (k : ℝ) := by
    have : ((∏ p ∈ sf, p : ℕ) : ℝ) ^ e ≤ (k : ℝ) := by exact_mod_cast hnat
    simpa [D] using this
  have he0 : e ≠ 0 := by omega
  have h1 : D ≤ (k : ℝ) ^ ((e : ℝ)⁻¹) := by
    calc D = (D ^ e) ^ ((e : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hD0 he0).symm
      _ ≤ (k : ℝ) ^ ((e : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hDe (by positivity)
  have h2 : (k : ℝ) ^ ((e : ℝ)⁻¹) ≤ Y ^ ((e : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hY (by positivity)
  have hexp : ((e : ℝ)⁻¹) ≤ ((n : ℝ) - i) / (2 * n - 2) := by
    rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
    · interval_cases i <;> norm_num [he]
    · interval_cases i <;> norm_num [he]
  have h3 : Y ^ ((e : ℝ)⁻¹) ≤ Y ^ (((n : ℝ) - i) / (2 * n - 2)) :=
    Real.rpow_le_rpow_of_exponent_le hY1 hexp
  have h4 : Y ^ (((n : ℝ) - i) / (2 * n - 2)) ≤ c * Y ^ (((n : ℝ) - i) / (2 * n - 2)) :=
    le_mul_of_one_le_left (by positivity) hc
  linarith

/-- The product of the box sizes. -/
private lemma prod_box {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5) (c : ℝ) {Y : ℝ} (hY : 0 < Y) :
    ∏ i ∈ Finset.range (n - 1), c * Y ^ (((n : ℝ) - i) / (2 * n - 2)) =
      c ^ (n - 1) * Y ^ (((n : ℝ) + 2) / 4) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    rw [← Real.rpow_add hY, ← Real.rpow_add hY]
    norm_num
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    rw [← Real.rpow_add hY, ← Real.rpow_add hY, ← Real.rpow_add hY]
    norm_num

/-- The count of polynomials with a large index, for degrees four and five. -/
theorem indexed_count (n : ℕ) (hn4 : 4 ≤ n) (hn5 : n ≤ 5) (c C₀ : ℝ) :
    ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → (indexed n c C₀ Y).Finite ∧
      ((indexed n c C₀ Y).ncard : ℝ) ≤ C * Y ^ (((n : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) := by
  set c' := max c 1 with hc'
  set C₀' := max C₀ 1 with hC₀'
  have hc'1 : 1 ≤ c' := le_max_right _ _
  have hC₀'1 : 1 ≤ C₀' := le_max_right _ _
  obtain ⟨C₄, hC₄⟩ := squarefull_card
  obtain ⟨C₅, hC₅pos, hC₅⟩ :=
    pow_card_primeFactors_le 1296 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3000)
  refine ⟨max C₄ 0 * C₅ * 81 * C₀' * c' ^ (n - 1), fun Y hY ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  let B : ℕ → ℝ := fun i ↦ c' * Y ^ (((n : ℝ) - i) / (2 * n - 2))
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ by positivity
  let Kset :=
    ((Finset.Icc 1 ⌊Y⌋₊).filter fun k ↦ ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p).filter
    (fun k : ℕ ↦ Y ≤ C₀' * (k : ℝ) ∧ ∀ p ∈ k.primeFactors, n < p)
  let Q : ℕ → Set ℤ[X] := fun k ↦ {q | q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
      (∀ i < n - 1, |(q.coeff i : ℝ)| ≤ B i) ∧ ∀ ℓ ∈ k.primeFactors, k.factorization ℓ ≤ idx q ℓ}
  -- every polynomial of `indexed` lies in some `Q k`
  have hcover : indexed n c C₀ Y ⊆ ⋃ k ∈ Kset, Q k := by
    rintro q ⟨⟨hm, hd, h0, hbox⟩, s, v, hsv, hlow, hup⟩
    set k := ∏ ℓ ∈ s, ℓ ^ v ℓ with hkdef
    have hsp : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ ↦ (hsv ℓ hℓ).1
    have hkf : ∀ p, k.factorization p = if p ∈ s then v p else 0 := factorization_prod_pow hsp v
    have hk0 : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ pow_ne_zero _ (hsp ℓ hℓ).ne_zero
    have hkR : (k : ℝ) = ∏ ℓ ∈ s, (ℓ : ℝ) ^ v ℓ := by rw [hkdef]; push_cast; rfl
    have hpf : ∀ p, p ∈ k.primeFactors ↔ p ∈ s := by
      intro p
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hkf]
      split_ifs with h
      · simp only [h, iff_true]; have := (hsv p h).2.2.1; omega
      · simp [h]
    refine Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr hk0, Nat.le_floor (by rw [hkR]; exact hup)⟩, ?_⟩, ?_, ?_⟩
      · intro p hp
        have hps := (hpf p).mp hp
        rw [hkf, ite_eq_left hps]; exact (hsv p hps).2.2.1
      · rw [hkR]
        exact hlow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun _ _ ↦ by positivity))
      · intro p hp; exact (hsv p ((hpf p).mp hp)).2.1
    · refine ⟨hm, hd, h0, fun i hi ↦ ?_, fun ℓ hℓ ↦ ?_⟩
      · exact (hbox i (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hℓs := (hpf ℓ).mp hℓ
        rw [hkf, ite_eq_left hℓs]; exact (hsv ℓ hℓs).2.2.2
  -- the count for one `k`
  have hQ : ∀ k ∈ Kset, (Q k).Finite ∧ ((Q k).ncard : ℝ) ≤
      C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' * (∏ i ∈ Finset.range (n - 1), B i) / Y := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    obtain ⟨hkI, hsq⟩ := Finset.mem_filter.mp hk'.1
    obtain ⟨hYk, hbig⟩ := hk'.2
    obtain ⟨hk1, hkY'⟩ := Finset.mem_Icc.mp hkI
    have hk0 : k ≠ 0 := by omega
    have hkY : (k : ℝ) ≤ Y := (Nat.cast_le.mpr hkY').trans (Nat.floor_le hY0.le)
    have hsp : ∀ ℓ ∈ k.primeFactors, ℓ.Prime := fun ℓ hℓ ↦ Nat.prime_of_mem_primeFactors hℓ
    obtain ⟨hfin, hcount⟩ := box_index_count B hB0 k.primeFactors hsp k.factorization 6
      (fun ℓ hℓ t ↦ @fibre_bound n hn4 hn5 ℓ ⟨hsp ℓ hℓ⟩ (hbig ℓ hℓ) _ (hsq ℓ hℓ) t)
    refine ⟨hfin, ?_⟩
    have hRHS : 0 ≤ C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' * (∏ i ∈ Finset.range (n - 1),
      B i) / Y := by
      have := Finset.prod_nonneg (s := Finset.range (n - 1)) fun i _ ↦ hB0 i
      positivity
    by_cases hlarge : ∃ p ∈ k.primeFactors, n - 1 < k.factorization p
    · obtain ⟨p, hp, hpn⟩ := hlarge
      have he : Q k = ∅ := by
        ext q
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hm, hd, -, -, hidx⟩
        have h1 := hidx p hp
        have : Fact p.Prime := ⟨hsp p hp⟩
        rw [idx_eq] at h1
        have h2 : gi (reduce q p) ≤ n - 1 := gi_le_pred (hbig p hp) (by omega) (hm.map _)
          ((hm.natDegree_map _).trans hd)
        have h3 : localIndex q p = gi (reduce q p) := rfl
        omega
      rw [he, Set.ncard_empty, Nat.cast_zero]
      exact hRHS
    push Not at hlarge
    set sf : ℕ → Finset ℕ := fun i ↦ k.primeFactors.filter (fun p ↦ i < k.factorization p)
      with hsf
    have hDB : ∀ i < n - 1, ∏ p ∈ sf i, (p : ℝ) ≤ B i := fun i hi ↦
      modulus_le_box hn4 hn5 hk0 hsq hkY hc'1 hi
    have hD0 : ∀ i, 0 < ∏ p ∈ sf i, (p : ℝ) := fun i ↦ Finset.prod_pos fun p hp ↦ by
      exact_mod_cast (hsp p (Finset.mem_filter.mp hp).1).pos
    have hprodD : ∏ i ∈ Finset.range (n - 1), ∏ p ∈ sf i, (p : ℝ) = (k : ℝ) := by
      rw [prod_moduli k.factorization hlarge]
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hk0]
      push_cast
      rfl
    have hfac : ∀ i ∈ Finset.range (n - 1),
        ((6 : ℕ) : ℝ) ^ (sf i).card * (2 * B i / (∏ p ∈ sf i, (p : ℝ)) + 1) ≤
        (6 : ℝ) ^ k.primeFactors.card * (3 * B i / ∏ p ∈ sf i, (p : ℝ)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hDi := hD0 i
      have hBD := hDB i hi'
      generalize ∏ p ∈ sf i, (p : ℝ) = D at hDi hBD ⊢
      have h6' : ((6 : ℕ) : ℝ) ^ (sf i).card ≤ (6 : ℝ) ^ k.primeFactors.card := by
        rw [Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
      have h1 : 1 ≤ B i / D := by rw [le_div_iff₀ hDi]; linarith
      have key : 2 * B i / D + 1 ≤ 3 * B i / D := by
        rw [div_add_one hDi.ne', div_le_div_iff_of_pos_right hDi]; linarith
      exact mul_le_mul h6' key (by positivity) (by positivity)
    have hP0 : 0 ≤ ∏ i ∈ Finset.range (n - 1), B i := Finset.prod_nonneg fun i _ ↦ hB0 i
    have h6 : (6 : ℝ) ^ (k.primeFactors.card * (n - 1)) ≤ C₅ * Y ^ ((1 : ℝ) / 3000) := by
      calc (6 : ℝ) ^ (k.primeFactors.card * (n - 1)) ≤ (6 : ℝ) ^ (k.primeFactors.card * 4) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
        _ = ((1296 : ℕ) : ℝ) ^ k.primeFactors.card := by rw [pow_mul']; norm_num
        _ ≤ C₅ * (k : ℝ) ^ ((1 : ℝ) / 3000) := hC₅ k hk0
        _ ≤ C₅ * Y ^ ((1 : ℝ) / 3000) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hkY (by norm_num)) hC₅pos.le
    have h3 : (3 : ℝ) ^ (n - 1) ≤ 81 := by
      calc (3 : ℝ) ^ (n - 1) ≤ 3 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 81 := by norm_num
    have hk' : 1 / (k : ℝ) ≤ C₀' / Y := by
      rw [div_le_div_iff₀ (by positivity) hY0]; linarith
    calc ((Q k).ncard : ℝ) ≤ ∏ i ∈ Finset.range (n - 1),
          ((6 : ℕ) : ℝ) ^ (sf i).card * (2 * B i / ∏ p ∈ sf i, (p : ℝ) + 1) := hcount
      _ ≤ ∏ i ∈ Finset.range (n - 1),
          (6 : ℝ) ^ k.primeFactors.card * (3 * B i / ∏ p ∈ sf i, (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by positivity) hfac
      _ = (6 : ℝ) ^ (k.primeFactors.card * (n - 1)) * 3 ^ (n - 1) *
          (∏ i ∈ Finset.range (n - 1), B i) * (1 / k) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
          simp_rw [mul_div_assoc]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Finset.prod_div_distrib,
            hprodD]
          ring
      _ ≤ (C₅ * Y ^ ((1 : ℝ) / 3000)) * 81 * (∏ i ∈ Finset.range (n - 1), B i) * (C₀' / Y) := by
          apply mul_le_mul _ hk' (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ hP0
          exact mul_le_mul h6 h3 (by positivity) (by positivity)
      _ = C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' * (∏ i ∈ Finset.range (n - 1), B i) / Y := by
          ring
  -- the sum over `k`
  have hUfin : (⋃ k ∈ Kset, Q k).Finite :=
    Set.Finite.biUnion Kset.finite_toSet fun k hk ↦ (hQ k hk).1
  refine ⟨hUfin.subset hcover, ?_⟩
  have hcard := (Set.ncard_le_ncard hcover hUfin).trans (Kset.set_ncard_biUnion_le Q)
  have hKcard : (Kset.card : ℝ) ≤ max C₄ 0 * Y ^ ((1 : ℝ) / 2 + 1 / 3000) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ((hC₄ Y hY).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hP0 : 0 ≤ ∏ i ∈ Finset.range (n - 1), B i := Finset.prod_nonneg fun i _ ↦ hB0 i
  have hbox : ∏ i ∈ Finset.range (n - 1), B i = c' ^ (n - 1) * Y ^ (((n : ℝ) + 2) / 4) :=
    prod_box hn4 hn5 c' hY0
  calc ((indexed n c C₀ Y).ncard : ℝ) ≤ ∑ k ∈ Kset, ((Q k).ncard : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _k ∈ Kset, C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' * (∏ i ∈ Finset.range (n - 1), B i) / Y :=
        Finset.sum_le_sum fun k hk ↦ (hQ k hk).2
    _ = Kset.card * (C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' *
          (∏ i ∈ Finset.range (n - 1), B i) / Y) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (max C₄ 0 * Y ^ ((1 : ℝ) / 2 + 1 / 3000)) * (C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' *
          (∏ i ∈ Finset.range (n - 1), B i) / Y) :=
        mul_le_mul_of_nonneg_right hKcard (by positivity)
    _ = max C₄ 0 * C₅ * 81 * C₀' * c' ^ (n - 1) * (Y ^ ((1 : ℝ) / 2 + 1 / 3000) *
          Y ^ ((1 : ℝ) / 3000) * Y ^ (((n : ℝ) + 2) / 4) * Y ^ (-1 : ℝ)) := by
        rw [hbox, Real.rpow_neg_one]; field_simp
    _ ≤ max C₄ 0 * C₅ * 81 * C₀' * c' ^ (n - 1) * Y ^ (((n : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.rpow_add hY0, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
        exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)

end FourFive

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
