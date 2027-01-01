/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PolynomialQuadraticReciprocity
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Extension
import MathlibExt.NumberTheory.HasseDavenport
import Mathlib.Tactic

/-! # Split and inert polynomial primes for a ternary quadratic function field

The elementary Euler-product coefficient and minimal-polynomial fiber arguments below are
adapted from the ATLAS Hasse–Davenport module. The quadratic-character norm comparison is
adapted from the ATLAS polynomial quadratic reciprocity module. The character and the degree
counts here are specific to this quadratic extension.
-/

namespace MetaMathlibExt
namespace TernaryPrimeCounts
open Polynomial IntermediateField Module
open scoped IntermediateField
section EulerProduct

open Finset UniqueFactorizationMonoid

variable {F R : Type*} [Field F] [Finite F]

private lemma finite_monics (F : Type*) [Field F] [Finite F] (n : ℕ) :
    {p : F[X] | p.Monic ∧ p.natDegree = n}.Finite :=
  Finite.of_equiv (Fin n → F)
    (((monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv).symm)

-- Monic polynomials of natural degree `n` over a finite field.
private noncomputable def monics (F : Type*) [Field F] [Finite F] (n : ℕ) : Finset F[X] :=
  (finite_monics F n).toFinset

@[simp] private lemma mem_monics {n : ℕ} {p : F[X]} :
    p ∈ monics F n ↔ p.Monic ∧ p.natDegree = n :=
  Set.Finite.mem_toFinset _

-- Sum of the weights of monic polynomials of degree `n`.
private noncomputable def monicSum [CommSemiring R] (W : F[X] → R) (n : ℕ) : R :=
  ∑ p ∈ monics F n, W p

-- Prime-power coefficient, grouped by the degrees of the monic irreducibles.
private noncomputable def primePowerSum [CommSemiring R] (W : F[X] → R) (n : ℕ) : R := by
  classical
  exact ∑ d ∈ n.divisors, ∑ p ∈ (monics F d).filter Irreducible, (d : R) * W p ^ (n / d)

private noncomputable def primes (F : Type*) [Field F] [Finite F] (n : ℕ) : Finset F[X] := by
  classical
  exact (range (n + 1)).biUnion fun d ↦ (monics F d).filter Irreducible

private lemma mem_primes {n : ℕ} {p : F[X]} :
    p ∈ primes F n ↔ Irreducible p ∧ p.Monic ∧ p.natDegree ≤ n := by
  classical
  simp only [primes, mem_biUnion, mem_range, mem_filter, mem_monics]
  constructor
  · rintro ⟨d, hd, ⟨hm, rfl⟩, hp⟩
    exact ⟨hp, hm, by omega⟩
  · rintro ⟨hp, hm, hd⟩
    exact ⟨_, by omega, ⟨hm, rfl⟩, hp⟩

open Classical in
private lemma primePowerSum_eq_sum_primes [CommSemiring R] (W : F[X] → R) {k n : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) :
    primePowerSum W k = ∑ p ∈ primes F n, if p.natDegree ∣ k then
      (p.natDegree : R) * W p ^ (k / p.natDegree) else 0 := by
  classical
  rw [primePowerSum, ← sum_filter]
  have hmem (d : ℕ) : d ∣ k ↔ d ∈ k.divisors := by simp [hk.ne']
  simp_rw [hmem]
  rw [← sum_fiberwise_eq_sum_filter]
  apply sum_congr rfl
  intro d hd
  have hdn : d ≤ n := (Nat.le_of_dvd hk (Nat.mem_divisors.mp hd).1).trans hkn
  have hs : (monics F d).filter Irreducible = (primes F n).filter (fun p ↦ p.natDegree = d) := by
    ext p
    simp only [mem_filter, mem_primes, mem_monics]
    grind
  rw [hs]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

omit [Finite F] in
private lemma weight_pow [CommSemiring R] {W : F[X] → R} (h1 : W 1 = 1)
    (hmul : ∀ {p q}, p.Monic → q.Monic → W (p * q) = W p * W q)
    {p : F[X]} (hp : p.Monic) (e : ℕ) : W (p ^ e) = W p ^ e := by
  induction e with
  | zero => simpa using h1
  | succ e ih => rw [pow_succ, pow_succ (W p), hmul (hp.pow e) hp, ih]

open Classical in
private lemma mul_monicSum_eq_sum_multiples [CommSemiring R] (W : F[X] → R)
    (hmul : ∀ {p q}, p.Monic → q.Monic → W (p * q) = W p * W q)
    {u : F[X]} (hu : u.Monic) {n : ℕ} (hun : u.natDegree ≤ n) :
    W u * monicSum W (n - u.natDegree) = ∑ f ∈ monics F n, if u ∣ f then W f else 0 := by
  classical
  rw [monicSum, mul_sum, ← sum_filter]
  apply sum_bij (fun g _ ↦ u * g)
  · intro g hg
    obtain ⟨hm, hd⟩ := mem_monics.mp hg
    exact mem_filter.mpr ⟨mem_monics.mpr ⟨hu.mul hm, by rw [hu.natDegree_mul hm, hd]; omega⟩,
      dvd_mul_right ..⟩
  · intro a ha b hb hab
    exact mul_left_cancel₀ hu.ne_zero hab
  · intro f hf
    obtain ⟨hf, g, rfl⟩ := mem_filter.mp hf
    obtain ⟨hm, hd⟩ := mem_monics.mp hf
    have hg := hu.of_mul_monic_left hm
    rw [hu.natDegree_mul hg] at hd
    exact ⟨g, mem_monics.mpr ⟨hg, by omega⟩, rfl⟩
  · intro g hg
    exact (hmul hu (mem_monics.mp hg).1).symm

open Classical in
omit [Finite F] in
private lemma pow_dvd_iff_le_count [DecidableEq F[X]] {f p : F[X]} (hf : f ≠ 0)
    (hi : Irreducible p) (hm : p.Monic) (e : ℕ) :
    p ^ e ∣ f ↔ e ≤ (normalizedFactors f).count p := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hf,
    hm.normalize_eq_self]
  exact_mod_cast Iff.rfl

open Classical in
private lemma natDegree_sum {f : F[X]} (hf : f.Monic) [DecidableEq F[X]] :
    (∑ p ∈ primes F f.natDegree, (normalizedFactors f).count p * p.natDegree) = f.natDegree := by
  classical
  have hsub : (normalizedFactors f).toFinset ⊆ primes F f.natDegree := by
    intro p hp
    obtain ⟨hi, hm, hd⟩ :=
      (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_toFinset.mp hp)
    exact mem_primes.mpr ⟨hi, hm, Polynomial.natDegree_le_of_dvd hd hf.ne_zero⟩
  calc
    _ = ∑ p ∈ (normalizedFactors f).toFinset, (normalizedFactors f).count p * p.natDegree := by
      symm
      apply sum_subset hsub
      intro p _ hp
      rw [Multiset.count_eq_zero.mpr (fun hm ↦ hp (Multiset.mem_toFinset.mpr hm)), zero_mul]
    _ = ((normalizedFactors f).map natDegree).sum := by
      simpa [nsmul_eq_mul] using (sum_multiset_map_count (normalizedFactors f) natDegree).symm
    _ = _ := by
      rw [← natDegree_multiset_prod _ (zero_notMem_normalizedFactors _),
        prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

private lemma sum_multiples {M : Type*} [AddCommMonoid M] {c d n : ℕ}
    (hd : 0 < d) (hcn : c * d ≤ n) (x : M) :
    (∑ k ∈ Icc 1 n, if d ∣ k ∧ k / d ≤ c then x else 0) = c • x := by
  classical
  rw [← sum_filter, sum_const]
  have hs : (Icc 1 n).filter (fun k ↦ d ∣ k ∧ k / d ≤ c) = (Icc 1 c).image (· * d) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hk, _⟩, hdk, hkc⟩
      have he := Nat.div_mul_cancel hdk
      refine ⟨k / d, ⟨?_, hkc⟩, he⟩
      exact Nat.div_pos (Nat.le_of_dvd hk hdk) hd
    · rintro ⟨e, ⟨he, hec⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos he hd, (Nat.mul_le_mul_right d hec).trans hcn⟩,
        dvd_mul_left .., by simpa [hd] using hec⟩
  rw [hs, card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd h)]
  simp

open Classical in
private lemma coeff_term [CommSemiring R] (W : F[X] → R) (h1 : W 1 = 1)
    (hmul : ∀ {p q}, p.Monic → q.Monic → W (p * q) = W p * W q)
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    primePowerSum W k * monicSum W (n - k) = ∑ p ∈ primes F n, ∑ f ∈ monics F n,
      if p.natDegree ∣ k ∧ p ^ (k / p.natDegree) ∣ f then (p.natDegree : R) * W f else 0 := by
  classical
  rw [primePowerSum_eq_sum_primes W hk hkn, sum_mul]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi, hm, _⟩ := mem_primes.mp hp
  by_cases hd : p.natDegree ∣ k
  · have he : (p ^ (k / p.natDegree)).natDegree = k :=
      (hm.natDegree_pow _).trans (Nat.div_mul_cancel hd)
    simp only [hd, ite_true, true_and]
    rw [mul_assoc, ← weight_pow h1 hmul hm]
    have h := mul_monicSum_eq_sum_multiples W hmul (hm.pow (k / p.natDegree)) (he ▸ hkn)
    rw [he] at h
    rw [h, mul_sum]
    exact sum_congr rfl (fun f _ ↦ by split_ifs <;> simp)
  · simp [hd]

-- The degree-weighted sum is the convolution of the prime-power and monic coefficients.
private lemma coeff_identity [CommSemiring R] (W : F[X] → R) (h1 : W 1 = 1)
    (hmul : ∀ {p q}, p.Monic → q.Monic → W (p * q) = W p * W q) (n : ℕ) :
    (n : R) * monicSum W n = ∑ k ∈ Icc 1 n, primePowerSum W k * monicSum W (n - k) := by
  classical
  symm
  calc
    _ = ∑ k ∈ Icc 1 n, ∑ p ∈ primes F n, ∑ f ∈ monics F n,
          if p.natDegree ∣ k ∧ p ^ (k / p.natDegree) ∣ f then (p.natDegree : R) * W f else 0 :=
      sum_congr rfl fun k hk ↦ coeff_term W h1 hmul (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    _ = ∑ f ∈ monics F n, ∑ p ∈ primes F n, ∑ k ∈ Icc 1 n,
          if p.natDegree ∣ k ∧ p ^ (k / p.natDegree) ∣ f then (p.natDegree : R) * W f else 0 := by
      rw [sum_comm]
      apply Eq.trans _ sum_comm
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ f ∈ monics F n, (n : R) * W f := by
      apply sum_congr rfl
      intro f hf
      obtain ⟨hfm, rfl⟩ := mem_monics.mp hf
      have aux (p : F[X]) (hp : p ∈ primes F f.natDegree) := by
        obtain ⟨hi, hm, _⟩ := mem_primes.mp hp
        have hpow :=
          (pow_dvd_iff_le_count hfm.ne_zero hi hm ((normalizedFactors f).count p)).mpr le_rfl
        have hdeg := Polynomial.natDegree_le_of_dvd hpow hfm.ne_zero
        rw [hm.natDegree_pow] at hdeg
        exact sum_multiples hi.natDegree_pos hdeg ((p.natDegree : R) * W f)
      calc
        _ = ∑ p ∈ primes F f.natDegree,
            (normalizedFactors f).count p • ((p.natDegree : R) * W f) := by
          apply sum_congr rfl
          intro p hp
          obtain ⟨hi, hm, _⟩ := mem_primes.mp hp
          simpa only [pow_dvd_iff_le_count hfm.ne_zero hi hm] using aux p hp
        _ = _ := by
          simp only [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← sum_mul, ← Nat.cast_sum,
            natDegree_sum hfm]
    _ = _ := (mul_sum ..).symm

private lemma monicSum_zero [CommSemiring R] (W : F[X] → R) : monicSum W 0 = W 1 := by
  classical
  have h : monics F 0 = {1} := by
    ext p
    rw [mem_monics, mem_singleton]
    exact ⟨fun ⟨hm, hd⟩ ↦ hm.natDegree_eq_zero.mp hd, by rintro rfl; simp⟩
  simp [monicSum, h]

-- The lower coefficients of a monic polynomial of degree n are free coordinates.
private lemma monicSum_eq_sum_coeffs {F : Type*} [Field F] [Fintype F] [CommSemiring R]
    (W : F[X] → R) (n : ℕ) :
    monicSum W n = ∑ v : Fin n → F, W (X ^ n + ((degreeLTEquiv F n).symm v).val) := by
  classical
  let e : monics F n ≃ (Fin n → F) :=
    ((Equiv.subtypeEquivRight (fun _ ↦ mem_monics)).trans (monicEquivDegreeLT n)).trans
      (degreeLTEquiv F n).toEquiv
  rw [monicSum, ← Finset.sum_coe_sort]
  symm
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

end EulerProduct

section Fibers

-- Reindex the prime-power coefficient by the fibers of the minimal-polynomial map
-- (Conrad, equation (3.1), p. 3).
variable (F E : Type*) [Field F] [Field E] [Fintype E] [Algebra F E]

open Classical in
private lemma card_filter_minpoly_eq_natDegree {p : F[X]} (hm : p.Monic) (hi : Irreducible p)
    (hd : p.natDegree ∣ Module.finrank F E) :
    (Finset.univ.filter fun x : E ↦ minpoly F x = p).card = p.natDegree := by
  classical
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  rw [← Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card] at hdiv
  have hsplit : (p.map (algebraMap F E)).Splits :=
    (FiniteField.isSplittingField_sub E F).splits.of_dvd
      (map_ne_zero (f := algebraMap F E) (X_pow_sub_X_ne_zero (R := F) (n := Fintype.card E)
        Fintype.one_lt_card)) (map_dvd (algebraMap F E) hdiv)
  have hfiber : (Finset.univ.filter fun x : E ↦ minpoly F x = p) = (p.rootSet E).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      mem_rootSet_of_ne hi.ne_zero]
    exact eq_comm.trans (minpoly.eq_iff_aeval_eq_zero hi hm)
  rw [hfiber, Set.toFinset_card]
  exact card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hsplit

open Classical in
private lemma sum_divisors_irreducible_pow_eq_sum_minpoly [Finite F] {R : Type*} [Semiring R]
    (W : F[X] → R) :
    (∑ d ∈ (Module.finrank F E).divisors,
      ∑ p ∈ (monics F d).filter Irreducible, (d : R) * W p ^ (Module.finrank F E / d)) =
      ∑ x : E, W (minpoly F x) ^ (Module.finrank F E / (minpoly F x).natDegree) := by
  classical
  let n := Module.finrank F E
  let m : E → F[X] := minpoly F
  let w (p : F[X]) := W p ^ (n / p.natDegree)
  have hint (x : E) : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hdeg (x : E) : (m x).natDegree ∈ n.divisors := by
    apply Nat.mem_divisors.mpr
    exact ⟨Polynomial.Irreducible.natDegree_dvd_finrank (minpoly.irreducible (hint x))
      (Normal.splits inferInstance x), Module.finrank_pos.ne'⟩
  calc
    _ = ∑ d ∈ n.divisors, ∑ x : E with (m x).natDegree = d, w (m x) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      calc
        _ = ∑ p ∈ (monics F d).filter Irreducible, ∑ x : E with m x = p, w p := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hp
          obtain ⟨hm, hpd⟩ := mem_monics.mp hp
          have hc := card_filter_minpoly_eq_natDegree F E hm hi
            (hpd ▸ (Nat.mem_divisors.mp hd).1)
          simp only [Finset.sum_const, nsmul_eq_mul, m, hc, w, hpd, n]
        _ = ∑ x : E with m x ∈ (monics F d).filter Irreducible, w (m x) :=
          Finset.sum_fiberwise_eq_sum_filter' _ _ m w
        _ = _ := by
          simp only [Finset.mem_filter, mem_monics, m, minpoly.monic (hint _), true_and,
            minpoly.irreducible (hint _), and_true]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun x _ ↦ hdeg x) (fun x ↦ w (m x))

end Fibers
private lemma quadraticChar_norm (K : Type*) {L : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L] (hK : ringChar K ≠ 2) (a : L) :
    quadraticChar K (Algebra.norm K a) = quadraticChar L a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Algebra.norm_zero, quadraticChar_zero, quadraticChar_zero]
  have hL : ringChar L ≠ 2 := (Algebra.ringChar_eq K L) ▸ hK
  have hd : Fintype.card K - 1 ∣ Fintype.card L - 1 := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_units] using
      Subgroup.card_dvd_of_injective (Units.map (algebraMap K L).toMonoidHom)
        (Units.map_injective (algebraMap K L).injective)
  let d := (Fintype.card L - 1) / (Fintype.card K - 1)
  have hexp : d * (Fintype.card K / 2) = Fintype.card L / 2 := by
    have h : d * (2 * (Fintype.card K / 2)) = 2 * (Fintype.card L / 2) := by
      rw [Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hK),
        Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hL)]
      exact Nat.div_mul_cancel hd
    rw [Nat.mul_left_comm] at h
    omega
  have heuler : Algebra.norm K a ^ (Fintype.card K / 2) = 1 ↔ a ^ (Fintype.card L / 2) = 1 := by
    rw [← (algebraMap K L).injective.eq_iff, map_pow, map_one,
      FiniteField.algebraMap_norm_eq_pow, ← pow_mul]
    simp only [Nat.card_eq_fintype_card]
    change a ^ (d * (Fintype.card K / 2)) = 1 ↔ _
    rw [hexp]
  rw [quadraticChar_eq_pow_of_char_ne_two hK (Algebra.norm_ne_zero_iff.mpr ha),
    quadraticChar_eq_pow_of_char_ne_two hL ha]
  simp only [heuler]
variable {F E R : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [CommRing R]

private lemma div_degree_minpoly (x : E) :
    finrank F E / (minpoly F x).natDegree = finrank F⟮x⟯ E := by
  rw [← adjoin.finrank (.of_finite F x), ← finrank_mul_finrank F F⟮x⟯ E,
    Nat.mul_div_cancel_left _ finrank_pos]
private lemma norm_sub_eq_pow_minpoly_eval (x : E) (a : F) :
    Algebra.norm F (algebraMap F E a - x) =
      (minpoly F x).eval a ^ (finrank F E / (minpoly F x).natDegree) := by
  classical
  let B := adjoin.powerBasis (IsIntegral.of_finite F x)
  let y := AdjoinSimple.gen F x
  have h₁ : Algebra.norm F (algebraMap F _ a - y) = (minpoly F x).eval a := by
    rw [← minpoly_gen F x, ← adjoin.powerBasis_gen (IsIntegral.of_finite F x),
      ← charpoly_leftMulMatrix B, Matrix.eval_charpoly, Algebra.norm_eq_matrix_det B.basis]
    simp [B, y,Matrix.algebraMap_eq_diagonal];rfl
  have h₂ : algebraMap F⟮x⟯ E (algebraMap F _ a - y) = algebraMap F E a - x := by simp [y]
  rw [div_degree_minpoly, ← h₂, ← Algebra.norm_norm (S := F⟮x⟯), Algebra.norm_algebraMap,
    map_pow, h₁]


open Finset
private abbrev F₃ :=
  ZMod 3

private abbrev Pol :=
  F₃[X]

private def ch (a : F₃) : ℤ :=
  if a = 0 then 0 else if a = 1 then 1 else -1

private lemma cm (a b : F₃) : ch (a * b) = ch a * ch b :=
  (by decide : ∀ a b : ZMod 3, ch (a * b) = ch a * ch b) a b

private lemma ch_eq (a : F₃) : quadraticChar F₃ a = ch a := by
  fin_cases a <;>
    first
    | exact quadraticChar_zero
    | exact map_one _
    | exact (quadraticChar_neg_one_iff_not_isSquare.mpr (by decide : ¬IsSquare (2 : ZMod 3)))

private noncomputable def weight (f : Pol) : ℤ :=
  (-1) ^ f.natDegree * ch (f.eval 0 * f.eval 1 * f.eval (-1))

private lemma wm {f g : Pol} (F : f.Monic) (G : g.Monic) :
    weight (f * g) = weight f * weight g := by
  rw [weight, F.natDegree_mul G, pow_add];
  simp only [eval_mul];
  rw [show
      (eval 0 f * eval 0 g) * (eval 1 f * eval 1 g) * (eval (-1) f * eval (-1) g) =
        (eval 0 f * eval 1 f * eval (-1) f) * (eval 0 g * eval 1 g * eval (-1) g)
      by ring,
    cm];
  dsimp [weight]; ring

private lemma vals (p : Pol) : weight p = 0 ∨ weight p = 1 ∨ weight p = -1 := by
  have A :
    ch (p.eval 0 * p.eval 1 * p.eval (-1)) = 0 ∨
      ch (p.eval 0 * p.eval 1 * p.eval (-1)) = 1 ∨
        ch (p.eval 0 * p.eval 1 * p.eval (-1)) = -1 :=
    by unfold ch; split_ifs <;> simp
  rcases neg_one_pow_eq_or ℤ p.natDegree with H | H <;> rcases A with A | A | A <;>
    simp [weight, H, A]

private noncomputable abbrev flip (f : Pol) :=
  f + C (f.eval 0) * (1 - X ^ 2)

private lemma flipDeg {n : ℕ} {f : Pol} (H : f.Monic) (D : f.natDegree = n + 3) :
    (flip f).Monic ∧ (flip f).natDegree = n + 3 := by
  have L : (C (f.eval 0) * (1 - X ^ 2)).natDegree < f.natDegree := by
    rw [D];
    apply lt_of_le_of_lt (natDegree_mul_le ..); rw [natDegree_C, zero_add];
    apply lt_of_le_of_lt (natDegree_sub_le ..); simp
  exact
    ⟨H.add_of_left (degree_lt_degree L), (natDegree_add_eq_left_of_natDegree_lt L).trans D⟩

private lemma flip0 (f : Pol) : (flip f).eval 0 = -f.eval 0 := by
  simpa [flip] using (show f.eval 0 + f.eval 0 = -f.eval 0 from
    (by decide : ∀ t : F₃, t + t = -t) _)

private lemma invflip (f : Pol) : flip (flip f) = f := by
  rw [flip, flip0]; dsimp [flip];
  rw [map_neg]; ring

private lemma negFlip {n : ℕ} {f : Pol} (H : f.Monic) (D : f.natDegree = n + 3) :
    weight (flip f) = -weight f := by
  have E := (flipDeg H D).2; have L : (flip f).eval 1 = f.eval 1 := by simp [flip]
  have T : (flip f).eval (-1) = f.eval (-1) := by simp [flip]
  have V : ∀ a b c : F₃, ch (-a * b * c) = -ch (a * b * c) := by decide
  rw [weight, E, flip0, L, T, V, weight, D]; ring

private lemma vanish (n : ℕ) : monicSum weight (n + 3) = 0 := by
  classical
  let M := monics F₃ (n + 3);
  let f (x : M) : M :=
    ⟨flip x.val, mem_monics.mpr (flipDeg (mem_monics.mp x.prop).1 (mem_monics.mp x.prop).2)⟩
  let e : M ≃ M :=
    ⟨f, f, fun x ↦ Subtype.ext (invflip x.val), fun x ↦ Subtype.ext (invflip x.val)⟩
  have V := e.sum_comp (fun x : M ↦ weight x.val);
  have N (x : M) : weight (e x).val = -weight x.val :=
    negFlip (mem_monics.mp x.prop).1 (mem_monics.mp x.prop).2
  simp_rw [N] at V; rw [sum_neg_distrib] at V; rw [monicSum, ← Finset.sum_coe_sort];
  change ∑ x : M, weight x.val = 0; omega

private lemma small (n : ℕ) :
    monicSum weight n =
      ∑ v : Fin n → F₃,
        (-1 : ℤ) ^ n *
          ch
            ((0 ^ n + ∑ i, v i * 0 ^ (i : ℕ)) * (1 ^ n + ∑ i, v i * 1 ^ (i : ℕ)) *
              ((-1) ^ n + ∑ i, v i * (-1) ^ (i : ℕ))) := by
  rw [monicSum_eq_sum_coeffs]; apply sum_congr rfl; intro v _;
  let f := ((degreeLTEquiv F₃ n).symm v).val; have Y := ((degreeLTEquiv F₃ n).symm v).prop;
  have M := (monicEquivDegreeLT n).symm ((degreeLTEquiv F₃ n).symm v);
  have D : (X ^ n + f).natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact mem_degreeLT.mp Y),
      natDegree_X_pow]
  have E (t : F₃) : f.eval t = ∑ i, v i * t ^ (i : ℕ) := by
    have H := eval_eq_sum_degreeLTEquiv Y t; simpa [f] using H
  change weight (X ^ n + f) = _; simp only [weight, D, eval_add, eval_pow, eval_X, E]

private lemma signed (n : ℕ) (N : 0 < n) :
    primePowerSum weight n = if Even n then -2 * (-3 : ℤ) ^ (n / 2) else 0 := by
  have W : weight 1 = 1 := by simp [weight, ch]
  have T := coeff_identity weight W wm
  have A : monicSum weight 0 = 1 := (monicSum_zero _).trans W;
  have B : monicSum weight 1 = 0 := by rw [small]; decide +kernel
  have C : monicSum weight 2 = 3 := by rw [small]; decide +kernel
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 1 => have H := T 1; simpa [A, B] using H.symm
    | 2 =>
      have H := T 2; rw [show Icc 1 2 = ({ 1, 2 } : Finset ℕ) by decide] at H;
      simp [A, B, C] at H; simpa using H.symm
    | n + 3 =>
      have Z : ∑ k ∈ Icc 1 n, primePowerSum weight k * monicSum weight (n + 3 - k) = 0 := by
        apply sum_eq_zero; intro i I;
        rw [show n + 3 - i = (n - i) + 3 by have := (mem_Icc.mp I).2; omega, vanish, mul_zero]
      have H := T (n + 3);
      rw [vanish, Int.mul_zero, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
        sum_Icc_succ_top (by omega), Z] at H;
      have h0 : n + 3 - (n + 3) = 0 := by omega
      have h1 : n + 3 - (n + 2) = 1 := by omega
      have h2 : n + 3 - (n + 1) = 2 := by omega
      simp only [h0, h1, h2, A, B, C, mul_zero, mul_one, zero_add, add_zero] at H
      rw [ih (n + 1) (by omega) (by omega)] at H;
      have E : Even (n + 3) ↔ Even (n + 1) := by simp only [Nat.even_iff]; omega
      rw [show (n + 3) / 2 = (n + 1) / 2 + 1 by omega, pow_succ];
      by_cases even : Even (n + 1) <;> simp only [E, even, ite_true, ite_false] at H ⊢ <;>
          rw [show n + 2 + 1 = n + 3 by omega] at H <;>
        omega

private lemma actualWeight {f : Pol} (F : f.Monic) (I : Irreducible f) :
    (weight f = 1 ↔
        AdjoinRoot.mk f (X ^ 3 - X) ≠ 0 ∧ IsSquare (AdjoinRoot.mk f (X ^ 3 - X))) ∧
      (weight f = -1 ↔ ¬IsSquare (AdjoinRoot.mk f (X ^ 3 - X))) := by
  classical
  let _ : Fact (Irreducible f) := ⟨I⟩; let E := AdjoinRoot f;
  let _ : FiniteDimensional F₃ E :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis I.ne_zero).basis;
  let _ : Fintype E :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasis I.ne_zero).basis.equivFun.toEquiv.symm;
  let x : E := AdjoinRoot.root f
  have V : minpoly F₃ x = f :=
    (minpoly.eq_of_irreducible_of_monic I (AdjoinRoot.aeval_eq f |>.trans AdjoinRoot.mk_self)
        F).symm
  have D : finrank F₃ E = f.natDegree := finrank_quotient_span_eq_natDegree (f := f)
  have N (a : F₃) : Algebra.norm F₃ (algebraMap F₃ E a - x) = f.eval a := by
    rw [norm_sub_eq_pow_minpoly_eval, V, D, Nat.div_self I.natDegree_pos, pow_one]
  have G :
    (algebraMap F₃ E 0 - x) * (algebraMap F₃ E 1 - x) * (algebraMap F₃ E (-1) - x) =
      -(x ^ 3 - x) :=
    by simp; ring
  have H := congrArg (Algebra.norm F₃) G; simp only [map_mul, N] at H;
  rw [show -(x ^ 3 - x) = algebraMap F₃ E (-1) * (x ^ 3 - x) by simp, map_mul,
    Algebra.norm_algebraMap, D] at H
  have W :
    Algebra.norm F₃ (x ^ 3 - x) = (-1) ^ f.natDegree * (f.eval 0 * f.eval 1 * f.eval (-1)) :=
    by rw [H, ← mul_assoc, ← pow_add]; simp [← two_mul, pow_mul]
  have Q := quadraticChar_norm F₃ (L := E) (by rw [ringChar.eq F₃ 3]; decide) (x ^ 3 - x);
  rw [W, map_mul, map_pow, ch_eq, ch_eq] at Q
  have V : weight f = quadraticChar E (AdjoinRoot.mk f (X ^ 3 - X)) := by
    rw [map_sub, map_pow, AdjoinRoot.mk_X]; exact Q
  rw [V]; constructor
  · by_cases Z : (AdjoinRoot.mk f (X ^ 3 - X)) = 0
    · simp [Z]
    · simp only [Z, ne_eq, not_false_eq_true, true_and];
      exact quadraticChar_one_iff_isSquare Z
  · exact quadraticChar_neg_one_iff_not_isSquare

private noncomputable def irr (n : ℕ) : Finset Pol := by
  classical exact (monics F₃ n).filter Irreducible

private noncomputable def count (d : ℕ) (sign : ℤ) :=
  ((irr d).filter fun f ↦ weight f = sign).card

private lemma groupBy (d q : ℕ) (Q : 0 < q) :
    ∑ f ∈ irr d, (weight f) ^ q =
      (count d 1 : ℤ) + (if Even q then 1 else -1) * (count d (-1) : ℤ) := by
  classical
  have W (f : Pol) :
    weight f ^ q =
      (if weight f = 1 then 1 else 0) +
        (if Even q then 1 else (-1 : ℤ)) * (if weight f = -1 then 1 else 0) :=
    by rcases vals f with H | H | H <;> simp [H, Q.ne', neg_one_pow_eq_ite]
  simp_rw [W]; rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole]; rfl

private lemma splitRec (n : ℕ) (N : 0 < n) :
    ∑ d ∈ n.divisors,
        (d : ℤ) * ((count d 1 : ℤ) + (if Even (n / d) then 1 else -1) * (count d (-1) : ℤ)) =
      if Even n then -2 * (-3) ^ (n / 2) else 0 :=
  by
  rw [← signed n N]; symm; apply sum_congr rfl; intro d D; rw [← mul_sum]; congr 1;
  exact
    groupBy d _
      (Nat.div_pos (Nat.le_of_dvd N (Nat.mem_divisors.mp D).1) (Nat.pos_of_mem_divisors D))

private lemma allRec (n : ℕ) (N : 0 < n) : ∑ d ∈ n.divisors, d * (irr d).card = 3 ^ n := by
  classical let E := GaloisField 3 n; let _ : Fintype E := Fintype.ofFinite _;
  have H := sum_divisors_irreducible_pow_eq_sum_minpoly F₃ E (fun _ ↦ (1 : ℕ));
  rw [GaloisField.finrank _ N.ne'] at H;
  simp only [one_pow, mul_one, sum_const, card_univ, nsmul_eq_mul] at H;
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ N.ne'] at H;
  simpa [irr, mul_comm] using H

private lemma zeroRam {d : ℕ} {f : Pol} (F : f ∈ irr d) : weight f = 0 ↔ d = 1 := by
  classical
  obtain ⟨Fmem, I⟩ := mem_filter.mp F; obtain ⟨Mon, D⟩ := mem_monics.mp Fmem
  have Z : weight f = 0 ↔ f.eval 0 * f.eval 1 * f.eval (-1) = 0 := by
    rw [weight, mul_eq_zero, or_iff_right (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0))];
    exact (by decide : ∀ a : F₃, ch a = 0 ↔ a = 0) _
  rw [Z, mul_eq_zero, mul_eq_zero];
  have J (a : F₃) (H : f.eval a = 0) : d = 1 := by
    obtain ⟨v, V⟩ := dvd_iff_isRoot.mpr (show f.IsRoot a from H);
    have M := (monic_X_sub_C a).of_mul_monic_left (V ▸ Mon);
    have W := (I.isUnit_or_isUnit V).resolve_left (irreducible_X_sub_C a).not_isUnit;
    rw [M.eq_one_of_isUnit W, mul_one] at V; rw [← D, V, natDegree_X_sub_C]
  constructor
  · rintro ((H | H) | H) <;> exact J _ H
  · intro Eq; have L := Mon.eq_X_add_C (D.trans Eq);
    have T : ∀ a : F₃, a = 0 ∨ a = 1 ∨ a = -1 := by decide
    rcases T (f.coeff 0) with H | H | H <;> rw [L] <;> simp [H]

private lemma oneI : (irr 1).card = 3 := by simpa using allRec 1 (by decide)

private lemma partition (d : ℕ) :
    (irr d).card = count d 1 + count d (-1) + (if d = 1 then 3 else 0) := by
  classical
    calc
    _ =
        ∑ f ∈ irr d,
          ((if weight f = 1 then 1 else 0) + (if weight f = -1 then 1 else 0) +
            (if weight f = 0 then 1 else 0)) :=
      by
      rw [card_eq_sum_ones (irr d)]; apply sum_congr rfl; intro f _;
      rcases vals f with W | W | W <;> simp [W]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_boole, sum_boole,
        sum_congr rfl (g := fun _ ↦ if d = 1 then 1 else 0)
          (by intro f F; simp only [zeroRam F]),
        sum_const, nsmul_eq_mul];
      by_cases D : d = 1 <;> simp [D, oneI, count]

private lemma numeric :
    (count 2 1, count 2 (-1)) = (3, 0) ∧
      (count 3 1, count 3 (-1)) = (4, 4) ∧
        (count 4 1, count 4 (-1)) = (6, 12) ∧
          (count 5 1, count 5 (-1)) = (24, 24) ∧
            (count 6 1, count 6 (-1)) = (60, 56) ∧ (count 7 1, count 7 (-1)) = (156, 156) := by
  have H (n : ℕ) (N : 0 < n) := allRec n N; have S := splitRec
  have D1 : (1 : ℕ).divisors = ({ 1 } : Finset ℕ) := by decide +kernel
  have H1 := H 1 (by decide); have S1 := S 1 (by decide); rw [D1] at H1 S1;
  norm_num [partition, Finset.sum_insert, Nat.even_iff] at H1 S1
  have D2 : (2 : ℕ).divisors = ({ 1, 2 } : Finset ℕ) := by decide +kernel
  have H2 := H 2 (by decide); have S2 := S 2 (by decide); rw [D2] at H2 S2;
  norm_num [partition, Finset.sum_insert, Nat.even_iff] at H2 S2
  have D3 : (3 : ℕ).divisors = ({ 1, 3 } : Finset ℕ) := by decide +kernel
  have H3 := H 3 (by decide); have S3 := S 3 (by decide); rw [D3] at H3 S3;
  norm_num [partition, Finset.sum_insert, Nat.even_iff] at H3 S3
  have D4 : (4 : ℕ).divisors = ({ 1, 2, 4 } : Finset ℕ) := by decide +kernel
  have H4 := H 4 (by decide); have S4 := S 4 (by decide); rw [D4] at H4 S4;
  norm_num [partition, Finset.sum_insert, Nat.even_iff] at H4 S4
  have D5 : (5 : ℕ).divisors = ({ 1, 5 } : Finset ℕ) := by decide +kernel
  have H5 := H 5 (by decide); have S5 := S 5 (by decide); rw [D5] at H5 S5;
  norm_num [partition, Finset.sum_insert, Nat.even_iff] at H5 S5
  have D6 : (6 : ℕ).divisors = ({ 1, 2, 3, 6 } : Finset ℕ) := by decide +kernel
  have H6 := H 6 (by decide); have S6 := S 6 (by decide); rw [D6] at H6 S6;
  norm_num [partition, Finset.sum_insert, Nat.even_iff] at H6 S6
  have D7 : (7 : ℕ).divisors = ({ 1, 7 } : Finset ℕ) := by decide +kernel
  have H7 := H 7 (by decide); have S7 := S 7 (by decide); rw [D7] at H7 S7;
  norm_num [partition, Finset.sum_insert, Nat.even_iff] at H7 S7
  exact
    ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega),
      Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega),
      Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

private lemma finiteSum (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra F₃ E] :
    ∑ x : E, quadraticChar E (x ^ 3 - x) = primePowerSum weight (finrank F₃ E) := by
  classical
  rw [primePowerSum, sum_divisors_irreducible_pow_eq_sum_minpoly]; apply sum_congr rfl;
  intro x _; let f := minpoly F₃ x; let d := f.natDegree; let n := finrank F₃ E;
  let j := n / d
  have D : d * j = n :=
    Nat.mul_div_cancel'
      (Polynomial.Irreducible.natDegree_dvd_finrank
        (minpoly.irreducible (IsIntegral.of_finite F₃ x)) (Normal.splits inferInstance x))
  have N (a : F₃) : Algebra.norm F₃ (algebraMap F₃ E a - x) = (f.eval a) ^ j :=
    norm_sub_eq_pow_minpoly_eval x a
  have G :
    (algebraMap F₃ E 0 - x) * (algebraMap F₃ E 1 - x) * (algebraMap F₃ E (-1) - x) =
      -(x ^ 3 - x) :=
    by simp; ring
  have H := congrArg (Algebra.norm F₃) G; simp only [map_mul, N] at H;
  rw [show -(x ^ 3 - x) = algebraMap F₃ E (-1) * (x ^ 3 - x) by simp, map_mul,
    Algebra.norm_algebraMap] at H
  have W :
    Algebra.norm F₃ (x ^ 3 - x) = ((-1) ^ d * (f.eval 0 * f.eval 1 * f.eval (-1))) ^ j := by
    rw [mul_pow, ← pow_mul, D, mul_pow, mul_pow, H, ← mul_assoc, ← pow_add];
    change _ = (-1 : F₃) ^ (n + n) * _; rw [← two_mul, pow_mul]; norm_num
  rw [← quadraticChar_norm F₃ (by rw [ringChar.eq F₃ 3]; decide), W, map_pow, map_mul,
    map_pow, ch_eq, ch_eq];
  rfl

end TernaryPrimeCounts
open TernaryPrimeCounts Polynomial Module
/-- **Split and inert polynomial primes for the ternary quadratic field.**

For the extension defined by $y^2=T^3-T$ over the rational function field $\mathbb{F}_3(T)$ over the
field of order three, let $P_d$ and $M_d$ count the finite monic degree-$d$ primes with nonzero
square and nonsquare residue, respectively. The three linear primes ramify. In the degree-$n$
extension of $\mathbb{F}_3$, $n>0$, the quadratic character sum is zero for odd $n$, and
$-2(-3)^{n/2}$ for even $n$. The same sum equals the sum over $d$ dividing $n$ of $d(P_d+M_d)$ if
$n/d$ is even and $d(P_d-M_d)$ if it is odd. Together with the count of all primes this gives the
two counts separately.

Source: Keith Conrad, [Quadratic Reciprocity in Odd Characteristic](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QRcharp.pdf#page=7),
Example 4.2, pp. 7–8 (residue criterion). The degree counts are derived here. -/
public theorem ternary_quadratic_prime_degree_counts :
    let plus (d : ℕ) :=
      Set.ncard
        {f : (ZMod 3)[X] |
          f.Monic ∧
            f.natDegree = d ∧
              Irreducible f ∧
                AdjoinRoot.mk f (X ^ 3 - X) ≠ 0 ∧ IsSquare (AdjoinRoot.mk f (X ^ 3 - X))}
    let minus (d : ℕ) :=
      Set.ncard
        {f : (ZMod 3)[X] |
          f.Monic ∧ f.natDegree = d ∧ Irreducible f ∧ ¬IsSquare (AdjoinRoot.mk f (X ^ 3 - X))}
    (∀ n : ℕ,
        0 < n →
          (∑ d ∈ n.divisors,
              (d : ℤ) * ((plus d : ℤ) + (if Even (n / d) then 1 else -1) * (minus d : ℤ))) =
            if Even n then -2 * (-3) ^ (n / 2) else 0) ∧
      (∀ n : ℕ,
          0 < n →
            (∑ d ∈ n.divisors, d * (plus d + minus d + (if d = 1 then 3 else 0))) = 3 ^ n) ∧
        (plus 2, minus 2) = (3, 0) ∧
          (plus 3, minus 3) = (4, 4) ∧
            (plus 4, minus 4) = (6, 12) ∧
              (plus 5, minus 5) = (24, 24) ∧
                (plus 6, minus 6) = (60, 56) ∧ (plus 7, minus 7) = (156, 156) := by
  classical
  intro plus minus
  have P (d : ℕ) : plus d = count d 1 := by
    unfold plus count; rw [← Set.ncard_coe_finset]; congr 1; ext f;
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, irr, mem_monics];
    constructor
    · rintro ⟨M, D, I, W⟩; exact ⟨⟨⟨M, D⟩, I⟩, (actualWeight M I).1.mpr W⟩
    · rintro ⟨⟨⟨M, D⟩, I⟩, W⟩; exact ⟨M, D, I, (actualWeight M I).1.mp W⟩
  have M (d : ℕ) : minus d = count d (-1) := by
    unfold minus count; rw [← Set.ncard_coe_finset]; congr 1; ext f;
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, irr, mem_monics];
    constructor
    · rintro ⟨M, D, I, W⟩; exact ⟨⟨⟨M, D⟩, I⟩, (actualWeight M I).2.mpr W⟩
    · rintro ⟨⟨⟨M, D⟩, I⟩, W⟩; exact ⟨M, D, I, (actualWeight M I).2.mp W⟩
  simp_rw [P, M];
  exact ⟨splitRec, fun n N ↦ by simpa only [partition] using allRec n N, numeric⟩

/-- **The quadratic character sum over ternary extension fields.**

Over the field with $3^n$ elements, summing the quadratic characters of $x^3-x$ gives zero
for odd $n$ and $-2(-3)^{n/2}$ for even $n$. -/
public theorem ternary_cubic_minus_linear_character_sum (E : Type*) [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 3) E] :
    let n := Module.finrank (ZMod 3) E;
    ∑ x : E, quadraticChar E (x ^ 3 - x) = if Even n then -2 * (-3 : ℤ) ^ (n / 2) else 0 :=
  (finiteSum E).trans (signed _ Module.finrank_pos)

end MetaMathlibExt
