/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.LinearCombination

/-!
# Lifting Gauss and Jacobi sums along finite field extensions

If at least one character is nontrivial, the negative of its Gauss or Jacobi sum over a finite
field, raised to the extension degree, gives the negative of the sum for the lifted characters.

Both proofs use a multiplicative weight on monic polynomials. The sum of its values in degree
$n$ vanishes for $n \ge 2$, since two coefficients vary independently. Counting powers of monic
irreducibles in each factorization gives the coefficient identity for the logarithmic derivative
of the weighted Euler product, without dividing in the coefficient ring. Grouping elements of the
extension by their minimal polynomials turns the prime-power coefficient into the lifted sum.

## References

* Keith Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf),
  §3, Theorem 3.1 and equation (3.1), pp. 3–4; §4, equation (4.1) and the final display, p. 5
  (author-hosted PDF consulted 10 December 2026; complex-valued characters).
-/

open Polynomial IntermediateField Module
open scoped IntermediateField

namespace MulChar

variable {F R : Type*} [Field F] [CommMonoidWithZero R]

/-- **Norm lift of a multiplicative character.** For a finite-degree extension of fields $E/F$ and a
multiplicative character $\chi$ of $F$ with values in a commutative monoid with zero, its norm
lift sends $x\in E$ to $\chi(N_{E/F}(x))$. See Conrad, §3, Theorem 3.1, p. 3, for the
finite-field, complex-valued case.

Source: Keith Conrad, *L-functions for Gauss and Jacobi sums*, §3, Theorem 3.1, p. 3
([author’s PDF](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf)). -/
@[expose, simps] public noncomputable def normLift (E : Type*) [Field E] [Algebra F E]
    [FiniteDimensional F E] (χ : MulChar F R) : MulChar E R where
  toFun x := χ (Algebra.norm F x)
  map_one' := by simp
  map_mul' x y := by simp
  map_nonunit' x hx := by
    have : x = 0 := by simpa [isUnit_iff_ne_zero] using hx
    simp [this]

end MulChar

namespace HasseDavenport

section EulerProduct

open Finset UniqueFactorizationMonoid

variable {F R : Type*} [Field F] [Finite F]

private theorem finite_monics (F : Type*) [Field F] [Finite F] (n : ℕ) :
    {p : F[X] | p.Monic ∧ p.natDegree = n}.Finite :=
  Finite.of_equiv (Fin n → F)
    (((monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv).symm)

-- Monic polynomials of natural degree `n` over a finite field.
private noncomputable def monics (F : Type*) [Field F] [Finite F] (n : ℕ) : Finset F[X] :=
  (finite_monics F n).toFinset

@[simp] private theorem mem_monics {n : ℕ} {p : F[X]} :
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

private theorem mem_primes {n : ℕ} {p : F[X]} :
    p ∈ primes F n ↔ Irreducible p ∧ p.Monic ∧ p.natDegree ≤ n := by
  classical
  simp only [primes, mem_biUnion, mem_range, mem_filter, mem_monics]
  constructor
  · rintro ⟨d, hd, ⟨hm, rfl⟩, hp⟩
    exact ⟨hp, hm, by omega⟩
  · rintro ⟨hp, hm, hd⟩
    exact ⟨_, by omega, ⟨hm, rfl⟩, hp⟩

open Classical in
private theorem primePowerSum_eq_sum_primes [CommSemiring R] (W : F[X] → R) {k n : ℕ}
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
private theorem weight_pow [CommSemiring R] {W : F[X] → R} (h1 : W 1 = 1)
    (hmul : ∀ {p q}, p.Monic → q.Monic → W (p * q) = W p * W q)
    {p : F[X]} (hp : p.Monic) (e : ℕ) : W (p ^ e) = W p ^ e := by
  induction e with
  | zero => simpa using h1
  | succ e ih => rw [pow_succ, pow_succ (W p), hmul (hp.pow e) hp, ih]

open Classical in
private theorem mul_monicSum_eq_sum_multiples [CommSemiring R] (W : F[X] → R)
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
private theorem pow_dvd_iff_le_count [DecidableEq F[X]] {f p : F[X]} (hf : f ≠ 0)
    (hi : Irreducible p) (hm : p.Monic) (e : ℕ) :
    p ^ e ∣ f ↔ e ≤ (normalizedFactors f).count p := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hf,
    hm.normalize_eq_self]
  exact_mod_cast Iff.rfl

open Classical in
private theorem natDegree_sum {f : F[X]} (hf : f.Monic) [DecidableEq F[X]] :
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

private theorem sum_multiples {M : Type*} [AddCommMonoid M] {c d n : ℕ}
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
private theorem coeff_term [CommSemiring R] (W : F[X] → R) (h1 : W 1 = 1)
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
private theorem coeff_identity [CommSemiring R] (W : F[X] → R) (h1 : W 1 = 1)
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

private theorem monicSum_zero [CommSemiring R] (W : F[X] → R) : monicSum W 0 = W 1 := by
  classical
  have h : monics F 0 = {1} := by
    ext p
    rw [mem_monics, mem_singleton]
    exact ⟨fun ⟨hm, hd⟩ ↦ hm.natDegree_eq_zero.mp hd, by rintro rfl; simp⟩
  simp [monicSum, h]

-- The lower coefficients of a monic polynomial of degree n are free coordinates.
private theorem monicSum_eq_sum_coeffs {F : Type*} [Field F] [Fintype F] [CommSemiring R]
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
private theorem card_filter_minpoly_eq_natDegree {p : F[X]} (hm : p.Monic) (hi : Irreducible p)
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
private theorem sum_divisors_irreducible_pow_eq_sum_minpoly [Finite F] {R : Type*} [Semiring R]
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

section Coefficients

variable {R : Type*} [CommRing R]

-- Coefficients in T L' = L B: only A(0) and A(1) survive if L is linear.
private lemma signed_power_of_linear (A B : ℕ → R) (a : R) (h₀ : A 0 = 1) (h₁ : A 1 = a)
    (h₂ : ∀ i, A (i + 2) = 0)
    (h : ∀ n : ℕ, (n : R) * A n = ∑ k ∈ Finset.Icc 1 n, B k * A (n - k)) {n : ℕ}
    (hn : 0 < n) : -B n = (-a) ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction n with
  | zero => simpa [h₀, h₁] using congrArg Neg.neg (h 1).symm
  | succ n ih =>
    have hz : (∑ k ∈ Finset.Icc 1 n, B k * A (n + 2 - k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := (Finset.mem_Icc.mp hk).2
      rw [show n + 2 - k = (n - k) + 2 by omega, h₂, mul_zero]
    have h' := h (n + 2)
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), hz] at h'
    simp [h₀, h₁, h₂] at h'
    rw [pow_succ, ← ih]
    linear_combination h'

end Coefficients

private theorem lift_sum_of_linear {F E R : Type*} [Field F] [Field E] [Finite F] [Fintype E]
    [Algebra F E] [CommRing R] (W : F[X] → R) (a : R) (hW : W 1 = 1)
    (hmul : ∀ {p q}, p.Monic → q.Monic → W (p * q) = W p * W q)
    (h₁ : monicSum W 1 = a) (h₂ : ∀ n, monicSum W (n + 2) = 0) :
    -(∑ x : E, W (minpoly F x) ^ (finrank F E / (minpoly F x).natDegree)) =
      (-a) ^ finrank F E := by
  rw [← sum_divisors_irreducible_pow_eq_sum_minpoly F E W]
  exact signed_power_of_linear _ _ a ((monicSum_zero W).trans hW) h₁ h₂
    (coeff_identity W hW hmul) finrank_pos

namespace GaussWeight

variable {F R : Type*} [Field F] [CommRing R]
variable (χ : MulChar F R) (ψ : AddChar F R)

private noncomputable def monicWeight (p : F[X]) : R :=
  χ ((-1) ^ p.natDegree * p.coeff 0) * ψ (-p.nextCoeff)

@[simp] private theorem monicWeight_one : monicWeight χ ψ 1 = 1 := by
  simp [monicWeight, Polynomial.nextCoeff]

private theorem monicWeight_mul {p q : F[X]} (hp : p.Monic) (hq : q.Monic) :
    monicWeight χ ψ (p * q) = monicWeight χ ψ p * monicWeight χ ψ q := by
  simp only [monicWeight, hp.natDegree_mul hq, hp.nextCoeff_mul hq, mul_coeff_zero,
    pow_add, map_mul, neg_add_rev, AddChar.map_add_eq_mul]
  ac_rfl

variable [Fintype F]

private theorem weightSum_succ (d : ℕ) :
    monicSum (monicWeight χ ψ) (d + 1) = ∑ f : Fin (d + 1) → F,
      χ ((-1) ^ (d + 1) * f 0) * ψ (-f (Fin.last d)) := by
  classical
  rw [monicSum_eq_sum_coeffs]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let q := (degreeLTEquiv F (d + 1)).symm v
  have hd := ((monicEquivDegreeLT (d + 1)).symm q).2.2
  change (X ^ (d + 1) + q.val).natDegree = d + 1 at hd
  have hc (i : Fin (d + 1)) : q.val.coeff i = v i :=
    congrFun ((degreeLTEquiv F _).apply_symm_apply v) i
  have h₀ : q.val.coeff 0 = v 0 := hc 0
  have h₁ : q.val.coeff d = v (Fin.last d) := hc (Fin.last d)
  change monicWeight χ ψ (X ^ (d + 1) + q.val) = _
  simp [monicWeight, Polynomial.nextCoeff, hd, coeff_X_pow, h₀, h₁]

private theorem weightSum_one : monicSum (monicWeight χ ψ) 1 = gaussSum χ ψ := by
  classical
  rw [weightSum_succ χ ψ 0, gaussSum]
  exact Fintype.sum_equiv ((Equiv.funUnique (Fin 1) F).trans (Equiv.neg F)) _ _
    (fun f ↦ by simp)

-- Split off the last and then the first entry. All remaining coefficients are free.
omit [Field F] in
private theorem sum_endpoints (n : ℕ) (u v : F → R) :
    (∑ f : Fin (n + 2) → F, u (f 0) * v (f (Fin.last (n + 1)))) =
      ∑ _ : Fin n → F, (∑ a, u a) * (∑ b, v b) := by
  classical
  let e : F × (F × (Fin n → F)) ≃ (Fin (n + 2) → F) :=
    ((Equiv.refl F).prodCongr (Fin.consEquiv fun _ : Fin (n + 1) ↦ F)).trans
      (Fin.snocEquiv fun _ : Fin (n + 2) ↦ F)
  calc
    _ = ∑ t : F × (F × (Fin n → F)), u t.2.1 * v t.1 := by
      symm
      apply Fintype.sum_equiv e
      intro t
      simp [e, Fin.snocEquiv_apply, Fin.consEquiv_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro t _
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

omit [Fintype F] in
private theorem weightSum_add_two [Finite F] [IsDomain R] (h : χ ≠ 1 ∨ ψ ≠ 1) (n : ℕ) :
    monicSum (monicWeight χ ψ) (n + 2) = 0 := by
  classical
  let := Fintype.ofFinite F
  rw [weightSum_succ χ ψ (n + 1),
    sum_endpoints n (fun a ↦ χ ((-1) ^ (n + 2) * a)) (fun b ↦ ψ (-b))]
  rcases h with hχ | hψ
  · simp_rw [map_mul, ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one hχ]
    simp
  · have hneg : (∑ b, ψ (-b)) = 0 :=
      (Equiv.sum_comp (Equiv.neg F) ψ).trans (AddChar.sum_eq_zero_of_ne_one hψ)
    simp [hneg]

end GaussWeight

variable {F E R : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [CommRing R]

private theorem div_degree_minpoly (x : E) :
    finrank F E / (minpoly F x).natDegree = finrank F⟮x⟯ E := by
  rw [← adjoin.finrank (.of_finite F x), ← finrank_mul_finrank F F⟮x⟯ E,
    Nat.mul_div_cancel_left _ finrank_pos]

private theorem norm_eq_pow_minpoly (x : E) :
    Algebra.norm F x = ((-1) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0) ^
      (finrank F E / (minpoly F x).natDegree) := by
  rw [div_degree_minpoly, Algebra.norm_eq_norm_adjoin]
  congr 1
  let B := adjoin.powerBasis (IsIntegral.of_finite F x)
  simpa [B, adjoin.powerBasis_gen, minpoly_gen, ← B.natDegree_minpoly] using
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B

private theorem gaussWeight_minpoly_pow (χ : MulChar F R) (ψ : AddChar F R) (x : E) :
    (χ ((-1) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0) * ψ (-(minpoly F x).nextCoeff)) ^
      (finrank F E / (minpoly F x).natDegree) = χ (Algebra.norm F x) * ψ (Algebra.trace F E x) := by
  rw [mul_pow, norm_eq_pow_minpoly, map_pow, trace_eq_finrank_mul_minpoly_nextCoeff,
    div_degree_minpoly, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

private theorem norm_sub_eq_pow_minpoly_eval (a : F) (x : E) :
    Algebra.norm F (algebraMap F E a - x) =
      (minpoly F x).eval a ^ (finrank F E / (minpoly F x).natDegree) := by
  classical
  let B := adjoin.powerBasis (IsIntegral.of_finite F x)
  let y := AdjoinSimple.gen F x
  have h₁ : Algebra.norm F (algebraMap F F⟮x⟯ a - y) = (minpoly F x).eval a := by
    rw [← minpoly_gen F x, ← adjoin.powerBasis_gen (IsIntegral.of_finite F x),
      ← charpoly_leftMulMatrix B, Matrix.eval_charpoly, Algebra.norm_eq_matrix_det B.basis]
    simp [B, y, Matrix.algebraMap_eq_diagonal]
    rfl
  have h₂ : algebraMap F⟮x⟯ E (algebraMap F F⟮x⟯ a - y) =
      algebraMap F E a - x := by simp [y]
  rw [div_degree_minpoly, ← h₂, ← Algebra.norm_norm (S := F⟮x⟯), Algebra.norm_algebraMap,
    map_pow, h₁]

/-- Let a multiplicative weight on functions from a finite field to itself be
evaluated on monic polynomials via their values on the field. For each positive
degree, the corresponding coefficient of the logarithmic derivative is the sum
of the weights of `t ↦ norm (t - x)` over elements `x` of an extension of that
degree. The recurrence below includes the factor of the formal variable in
front of the logarithmic derivative, and holds over any commutative semiring. -/
public theorem monic_sum_recurrence {F R : Type*} [Field F] [Finite F] [CommSemiring R]
    (W : (F → F) →* R) (s : ℕ → Finset F[X])
    (hs : ∀ n p, p ∈ s n ↔ p.Monic ∧ p.natDegree = n) :
    ∃ B : ℕ → R,
      (∀ n : ℕ, (n : R) * (∑ p ∈ s n, W (fun t => p.eval t)) =
        ∑ k ∈ Finset.Icc 1 n, B k * ∑ p ∈ s (n - k), W (fun t => p.eval t)) ∧
      ∀ (E : Type*) [Field E] [Fintype E] [Algebra F E],
        B (finrank F E) = ∑ x : E, W (fun t => Algebra.norm F (algebraMap F E t - x)) := by
  let w (p : F[X]) := W (fun t => p.eval t)
  have h : s = monics F := by
    funext n
    ext p
    exact (hs n p).trans mem_monics.symm
  subst s
  refine ⟨primePowerSum w, fun n => coeff_identity w ?_ ?_ n, ?_⟩
  · simpa only [w, eval_one] using! W.map_one
  · intro p q _ _
    simp only [w, eval_mul]
    exact W.map_mul (fun t => p.eval t) (fun t => q.eval t)
  intro E _ _ _
  refine (sum_divisors_irreducible_pow_eq_sum_minpoly F E w).trans ?_
  apply Finset.sum_congr rfl
  intro x _
  unfold w
  rw [← map_pow]
  exact congrArg W (funext fun t => (norm_sub_eq_pow_minpoly_eval t x).symm)

end HasseDavenport

open HasseDavenport in
/-- **Hasse–Davenport lifting relation for Gauss sums.** Let $E/F$ be an extension of finite
fields of degree $n$, and let $\chi$ and $\psi$ be multiplicative and additive characters of
$F$ with values in an integral domain, with $\chi(0)=0$. If at least one of them is nontrivial,
then $-G(\chi\circ N_{E/F},\psi\circ\operatorname{Tr}_{E/F})=(-G(\chi,\psi))^n$, where
$G(\chi,\psi)=\sum_x\chi(x)\psi(x)$.

## Remarks

Conrad, §3, Theorem 3.1, pp. 3–4, states this identity for complex-valued characters. The
integral-domain version is derived here.

Source: Keith Conrad, *L-functions for Gauss and Jacobi sums*, §3, Theorem 3.1, pp. 3–4
([author’s PDF](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf)). -/
public theorem gaussSum_hasseDavenport {F R : Type*} (E : Type*) [Field F] [Field E]
    [Fintype F] [Fintype E] [Algebra F E] [CommRing R] [IsDomain R]
    (χ : MulChar F R) (ψ : AddChar F R) (h : χ ≠ 1 ∨ ψ ≠ 1) :
    -gaussSum (χ.normLift E) (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom) =
      (-gaussSum χ ψ) ^ finrank F E := by
  let W := GaussWeight.monicWeight χ ψ
  have hl := lift_sum_of_linear (E := E) W (gaussSum χ ψ) (GaussWeight.monicWeight_one χ ψ)
    (GaussWeight.monicWeight_mul χ ψ) (GaussWeight.weightSum_one χ ψ)
    (GaussWeight.weightSum_add_two χ ψ h)
  simpa only [W, GaussWeight.monicWeight, gaussWeight_minpoly_pow, gaussSum, MulChar.normLift_apply,
    AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe] using hl

namespace HasseDavenport.JacobiWeight

open Finset

private lemma sum_tail {F R : Type*} [Fintype F] [AddCommMonoid R] {n : ℕ}
    (f : (Fin (n + 1) → F) → R) : ∑ v, f v = ∑ t : Fin n → F, ∑ a : F, f (Fin.cons a t) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ F)).sum_comp f, Fintype.sum_prod_type, sum_comm]
  rfl

variable {F R : Type*} [Field F] [CommRing R] (χ₁ χ₂ : MulChar F R)

private def jacobiWeight (p : F[X]) : R := χ₁ ((-1) ^ p.natDegree * p.coeff 0) * χ₂ (p.eval 1)

@[simp] private lemma jacobiWeight_one : jacobiWeight χ₁ χ₂ (1 : F[X]) = 1 := by simp [jacobiWeight]

private lemma jacobiWeight_mul {p q : F[X]} (hp : p.Monic) (hq : q.Monic) :
    jacobiWeight χ₁ χ₂ (p * q) = jacobiWeight χ₁ χ₂ p * jacobiWeight χ₁ χ₂ q := by
  simp only [jacobiWeight, hp.natDegree_mul hq, pow_add, mul_coeff_zero, eval_mul, map_mul]
  ac_rfl

variable [Fintype F]

private lemma sum_weight_coeffs (n : ℕ) : monicSum (jacobiWeight χ₁ χ₂) (n + 1) =
    ∑ v : Fin (n + 1) → F, χ₁ ((-1) ^ (n + 1) * v 0) * χ₂ (1 + ∑ i, v i) := by
  classical
  rw [monicSum_eq_sum_coeffs]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let D := degreeLTEquiv F (n + 1)
  let q := D.symm v
  have hd := ((monicEquivDegreeLT (n + 1)).symm q).2.2
  change (X ^ (n + 1) + q.val).natDegree = n + 1 at hd
  have hc : q.val.coeff 0 = v 0 := congrFun (D.apply_symm_apply v) 0
  have hv : q.val.eval 1 = ∑ i, v i := by
    rw [eval_eq_sum_degreeLTEquiv q.2]
    simp [q, D]
  change jacobiWeight χ₁ χ₂ (X ^ (n + 1) + q.val) = _
  simp [jacobiWeight, hd, coeff_X_pow, hc, hv]

private lemma sum_jacobiWeight_one : monicSum (jacobiWeight χ₁ χ₂) 1 = jacobiSum χ₁ χ₂ := by
  classical
  rw [sum_weight_coeffs χ₁ χ₂ 0, sum_tail]
  simpa [Fin.sum_cons, jacobiSum, sub_eq_add_neg] using
    Equiv.sum_comp (Equiv.neg F) (fun x : F ↦ χ₁ x * χ₂ (1 - x))

omit [Fintype F] in
private lemma sum_jacobiWeight_add_two [Finite F] [IsDomain R] (h : χ₁ ≠ 1 ∨ χ₂ ≠ 1) (k : ℕ) :
    monicSum (jacobiWeight χ₁ χ₂) (k + 2) = 0 := by
  classical
  let := Fintype.ofFinite F
  rw [sum_weight_coeffs χ₁ χ₂ (k + 1), sum_tail, sum_tail]
  apply sum_eq_zero
  intro t _
  simp only [Fin.cons_zero, Fin.sum_cons]
  rw [sum_comm]
  -- With the constant coefficient and the tail fixed, the linear coefficient translates p(1).
  have shift (a : F) : (∑ b : F, χ₂ (1 + (a + (b + ∑ i, t i)))) = ∑ b : F, χ₂ b := by
    simpa [add_assoc, add_comm, add_left_comm] using
      Equiv.sum_comp (Equiv.addLeft (1 + a + ∑ i, t i)) χ₂
  simp_rw [← mul_sum, shift, map_mul]
  rw [← sum_mul, ← mul_sum]
  rcases h with h | h <;> simp [MulChar.sum_eq_zero_of_ne_one h]

end HasseDavenport.JacobiWeight

open HasseDavenport JacobiWeight in
/-- **Hasse–Davenport lifting relation for Jacobi sums.** Let $E/F$ be an extension of finite
fields of degree $n$. Let $\chi_1,\chi_2$ be multiplicative characters of $F$ with values in an
integral domain, extended by zero at zero. If at least one is nontrivial, then
$-J(\chi_1\circ N_{E/F},\chi_2\circ N_{E/F})=(-J(\chi_1,\chi_2))^n$, where
$J(\chi_1,\chi_2)=\sum_x\chi_1(x)\chi_2(1-x)$.

## Remarks

Conrad, §4, final display on p. 5, states this identity for complex-valued characters. The
integral-domain version is derived here.

Source: Keith Conrad, *L-functions for Gauss and Jacobi sums*, §4, final display on p. 5
([author’s PDF](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf)). -/
public theorem jacobiSum_hasseDavenport {F R : Type*} (E : Type*) [Field F] [Field E]
    [Fintype F] [Fintype E] [Algebra F E] [CommRing R] [IsDomain R]
    (χ₁ χ₂ : MulChar F R) (h : χ₁ ≠ 1 ∨ χ₂ ≠ 1) :
    -jacobiSum (χ₁.normLift E) (χ₂.normLift E) = (-jacobiSum χ₁ χ₂) ^ finrank F E := by
  have hl := lift_sum_of_linear (E := E) (jacobiWeight χ₁ χ₂) (jacobiSum χ₁ χ₂)
    (jacobiWeight_one χ₁ χ₂) (jacobiWeight_mul χ₁ χ₂) (sum_jacobiWeight_one χ₁ χ₂)
    (sum_jacobiWeight_add_two χ₁ χ₂ h)
  have he (x : E) : jacobiWeight χ₁ χ₂ (minpoly F x) ^ (finrank F E / (minpoly F x).natDegree) =
      χ₁ (Algebra.norm F x) * χ₂ (Algebra.norm F (1 - x)) := by
    have hnorm := norm_sub_eq_pow_minpoly_eval (1 : F) x
    rw [map_one] at hnorm
    rw [jacobiWeight, mul_pow, norm_eq_pow_minpoly, hnorm, map_pow, map_pow]
  simpa only [he, jacobiSum, MulChar.normLift_apply] using hl
