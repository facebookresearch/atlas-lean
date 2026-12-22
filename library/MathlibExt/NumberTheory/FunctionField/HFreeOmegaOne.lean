/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.Multiplicity
import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The moments and variance of the number of simple prime factors of power-free polynomials

For a monic polynomial `f` over a finite field with `q` elements, `ω₁ f` counts the monic
irreducible `P` that divide `f` exactly once. The proof works with real power series in the degree.

* Every monic polynomial is uniquely an `h`-th power times an `h`-free one, so the generating
  series of the `h`-free ones is `G = (1 - q X ^ h) / (1 - q X)`.
* Those with `P` of multiplicity one have the series `c (X ^ deg P) * G`, where
  `c = X / (1 + X + ⋯ + X ^ (h - 1))`; a second prime contributes a second such factor. Hence the
  sums of `ω₁` and `ω₁ ^ 2` over degree `n` are the coefficients of `X ^ n` in `L * G` and in
  `(L ^ 2 - M + L) * G`, where `L` and `M` are the sums of `c (X ^ deg P)` and of
  `c (X ^ deg P) ^ 2` over all primes `P`.
* The averages over degree `n` are therefore partial sums of `L` and of `L ^ 2 - M + L` at
  `X = 1 / q`, up to a fixed multiple of their last `h` terms.
* Gauss's formula `∑ d ∣ m, d * π d = q ^ m` for the number `π d` of primes of degree `d` gives `L`
  the coefficients `1 / m`, up to absolutely summable errors, at `X = 1 / q`. Their partial sums
  give `log n` and the constants, and the identity
  `(∑ i ≤ n, 1 / i) ^ 2 - ∑ i + j ≤ n, 1 / (i * j) = ∑ i ≤ n, 1 / i ^ 2` gives `π ^ 2 / 6`.
-/

open Filter Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

attribute [local instance] Classical.propDecidable

namespace HFreeOmegaOne

variable {F : Type*} [Field F] [Fintype F] {h n d : ℕ} {P f : F[X]}

/-- The monic irreducible polynomials of degree `d`. -/
private noncomputable def primes (F : Type*) [Field F] [Fintype F] (d : ℕ) : Finset F[X] :=
  (fixedDegreeMonic F d).filter (· ∈ monicIrreducible F)

private theorem mem_primes : P ∈ primes F d ↔ P ∈ monicIrreducible F ∧ P.natDegree = d := by
  rw [primes, Finset.mem_filter, mem_fixedDegreeMonic]
  exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨e.1.1, e.2⟩, e.1⟩⟩

private theorem primes_zero : primes F 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hP =>
    (mem_primes.mp hP).1.2.natDegree_pos.ne' (mem_primes.mp hP).2

private theorem card_primes_le (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    ((primes F d).card : ℝ) ≤ (Fintype.card F : ℝ) ^ d := by
  have e := Finset.card_filter_le (fixedDegreeMonic F d) (· ∈ monicIrreducible F)
  rw [card_fixedDegreeMonic] at e
  exact_mod_cast e

omit [Fintype F] in
private theorem mem_monic (hP : P ∈ normalizedFactors f) : P ∈ monicIrreducible F := by
  have e := prime_of_normalized_factor P hP
  exact ⟨normalize_normalized_factor P hP ▸ monic_normalize e.ne_zero, e.irreducible⟩

/-- **Gauss's formula** `∑ d ∣ n, d * π d = q ^ n`: the polynomial `X ^ q ^ n - X` is the product
of the monic irreducible polynomials whose degree divides `n`. -/
private theorem sum_degree_primes (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d * (primes F d).card = Fintype.card F ^ n := by
  have hq : 1 < Fintype.card F ^ n := Nat.one_lt_pow hn Fintype.one_lt_card
  set g : F[X] := X ^ Fintype.card F ^ n - X with hg
  have hdeg : g.natDegree = Fintype.card F ^ n := natDegree_X_pow_sub_X hq
  have hm : g.Monic := by
    rw [hg]
    exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  obtain ⟨p, hp⟩ := CharP.exists F
  have hs : Squarefree g := (galois_poly_separable p _ (dvd_pow
    ((CharP.cast_eq_zero_iff F p _).mp (Nat.cast_card_eq_zero F)) hn)).squarefree
  have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have hfac : (normalizedFactors g).toFinset = n.divisors.biUnion (primes F) := by
    ext P
    rw [Multiset.mem_toFinset, Finset.mem_biUnion]
    constructor
    · intro hP
      have hP' := mem_monic hP
      refine ⟨P.natDegree, Nat.mem_divisors.mpr ⟨?_, hn⟩, mem_primes.mpr ⟨hP', rfl⟩⟩
      rw [hP'.2.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card]
      exact dvd_of_mem_normalizedFactors hP
    · rintro ⟨d, hd, hQ⟩
      obtain ⟨hP, rfl⟩ := mem_primes.mp hQ
      have hdvd := hP.2.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (Nat.dvd_of_mem_divisors hd)
      rw [Nat.card_eq_fintype_card] at hdvd
      exact (mem_normalizedFactors_iff' hm.ne_zero).mpr ⟨hP.2, hP.1.normalize_eq_self, hdvd⟩
  calc
    _ = ∑ d ∈ n.divisors, ∑ P ∈ primes F d, P.natDegree := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_congr rfl fun P hP => (mem_primes.mp hP).2, Finset.sum_const, smul_eq_mul,
        mul_comm]
    _ = ∑ P ∈ (normalizedFactors g).toFinset, P.natDegree := by
      rw [hfac, Finset.sum_biUnion]
      intro d _ e _ hde
      exact Finset.disjoint_left.mpr fun P hP hQ =>
        hde ((mem_primes.mp hP).2.symm.trans (mem_primes.mp hQ).2)
    _ = g.natDegree := by
      conv_rhs => rw [← hm.normalize_eq_self, ← prod_normalizedFactors_eq hm.ne_zero]
      rw [natDegree_multiset_prod_of_monic _ fun P hP => (mem_monic hP).1, Finset.sum,
        Multiset.toFinset_val, hnd.dedup]
    _ = _ := hdeg

omit [Fintype F] in
private theorem pow_dvd_iff (hP : P ∈ monicIrreducible F) (hf : f ≠ 0) (j : ℕ) :
    P ^ j ∣ f ↔ j ≤ (normalizedFactors f).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP.2 hf,
    hP.1.normalize_eq_self, Nat.cast_le]

omit [Fintype F] in
private theorem mem_hFree_iff : f ∈ hFree F h ↔
    f.Monic ∧ ∀ P ∈ monicIrreducible F, (normalizedFactors f).count P < h := by
  refine and_congr_right fun hf => forall₂_congr fun P hP => ?_
  rw [pow_dvd_iff hP hf.ne_zero, not_le]

omit [Fintype F] in
private theorem count_pow_mul (hP : P ∈ monicIrreducible F) (hf : f ≠ 0) (k : ℕ) (Q : F[X]) :
    (normalizedFactors (P ^ k * f)).count Q =
      (if P = Q then k else 0) + (normalizedFactors f).count Q := by
  rw [normalizedFactors_mul (hP.1.pow k).ne_zero hf, hP.2.normalizedFactors_pow,
    hP.1.normalize_eq_self, Multiset.count_add, Multiset.count_replicate]

/-- The generating series, by degree, of the `h`-free monic polynomials with the property `R`. -/
private noncomputable def gen (F : Type*) [Field F] [Fintype F] (h : ℕ) (R : F[X] → Prop) :
    PowerSeries ℝ :=
  PowerSeries.mk fun n => (((fixedDegreeMonic F n).filter fun f => f ∈ hFree F h ∧ R f).card : ℝ)

/-- Dividing by `P ^ k` matches the polynomials with `P` of multiplicity `k < h` and those without
the factor `P`. -/
private theorem gen_count (hP : P ∈ monicIrreducible F) {k : ℕ} (hk : k < h) {R : F[X] → Prop}
    (hR : ∀ f : F[X], f.Monic → (R (P ^ k * f) ↔ R f)) :
    gen F h (fun f => R f ∧ (normalizedFactors f).count P = k) = PowerSeries.X ^
      (k * P.natDegree) * gen F h (fun f => R f ∧ (normalizedFactors f).count P = 0) := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul', gen, gen, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have key (f : F[X]) (hf : f.Monic) (hc : (normalizedFactors f).count P = k) :
      ∃ g : F[X], g.Monic ∧ P ^ k * g = f := by
    obtain ⟨g, rfl⟩ := (pow_dvd_iff hP hf.ne_zero k).mpr hc.ge
    exact ⟨g, (hP.1.pow k).of_mul_monic_left hf, rfl⟩
  split_ifs with hn
  · congr 1
    symm
    refine Finset.card_bij (fun f _ => P ^ k * f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, mem_fixedDegreeMonic, mem_hFree_iff] at hf ⊢
      obtain ⟨⟨hm, hd⟩, ⟨-, hc⟩, hr, h0⟩ := hf
      have hm' := (hP.1.pow k).mul hm
      refine ⟨⟨hm', ?_⟩, ⟨hm', fun Q hQ => ?_⟩, (hR f hm).mpr hr, ?_⟩
      · rw [(hP.1.pow k).natDegree_mul hm, natDegree_pow, hd]
        omega
      · rw [count_pow_mul hP hm.ne_zero]
        split_ifs with e
        · subst e
          omega
        · simpa using hc Q hQ
      · simp [count_pow_mul hP hm.ne_zero, h0]
    · exact fun _ _ _ _ e => mul_left_cancel₀ (hP.1.pow k).ne_zero e
    · intro f hf
      simp only [Finset.mem_filter, mem_fixedDegreeMonic, mem_hFree_iff] at hf
      obtain ⟨⟨hm, hd⟩, ⟨-, hc⟩, hr, h0⟩ := hf
      obtain ⟨g, hg, rfl⟩ := key f hm h0
      rw [(hP.1.pow k).natDegree_mul hg, natDegree_pow] at hd
      simp only [count_pow_mul hP hg.ne_zero] at hc h0
      refine ⟨g, ?_, rfl⟩
      simp only [Finset.mem_filter, mem_fixedDegreeMonic, mem_hFree_iff]
      exact ⟨⟨hg, by omega⟩, ⟨hg, fun Q hQ => (Nat.le_add_left _ _).trans_lt (hc Q hQ)⟩,
        (hR g hg).mp hr, by simpa using h0⟩
  · rw [Finset.card_eq_zero.mpr, Nat.cast_zero]
    refine Finset.eq_empty_of_forall_notMem fun f hf => hn ?_
    simp only [Finset.mem_filter, mem_fixedDegreeMonic] at hf
    obtain ⟨⟨hm, rfl⟩, -, -, hc⟩ := hf
    obtain ⟨g, hg, rfl⟩ := key f hm hc
    rw [(hP.1.pow k).natDegree_mul hg, natDegree_pow]
    exact Nat.le_add_right _ _

private theorem gen_partition (hP : P ∈ monicIrreducible F) (R : F[X] → Prop) :
    gen F h R = ∑ k ∈ Finset.range h,
      gen F h (fun f => R f ∧ (normalizedFactors f).count P = k) := by
  ext n
  simp only [gen, PowerSeries.coeff_mk, map_sum]
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => (normalizedFactors f).count P)
    (t := Finset.range h) fun f hf => Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((mem_hFree_iff.mp (Finset.mem_filter.mp hf).2.1).2 P hP))]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext f
  simp only [Finset.mem_filter, and_assoc]

/-- The coefficients of `X / (1 + X + ⋯ + X ^ (h - 1)) = (X - X ^ 2) / (1 - X ^ h)`. -/
private def coeffOne (h j : ℕ) : ℝ :=
  if j % h = 1 then 1 else if j % h = 2 % h ∧ j ≠ 0 then -1 else 0

private theorem abs_coeffOne_le (h j : ℕ) : |coeffOne h j| ≤ 1 := by
  unfold coeffOne
  split_ifs <;> simp

/-- The series `X / (1 + X + ⋯ + X ^ (h - 1))`. -/
private noncomputable def localOne (h : ℕ) : PowerSeries ℝ := PowerSeries.mk (coeffOne h)

private theorem localOne_mul (hh : 2 ≤ h) :
    localOne h * ∑ k ∈ Finset.range h, PowerSeries.X ^ k = PowerSeries.X := by
  have hX : (1 - PowerSeries.X : PowerSeries ℝ) ≠ 0 := fun e => by
    simpa using congrArg PowerSeries.constantCoeff e
  refine mul_left_cancel₀ hX ?_
  rw [mul_left_comm, mul_neg_geom_sum]
  ext n
  rw [mul_sub, mul_one, sub_mul, one_mul, ← pow_two, map_sub, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, localOne, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  rcases lt_or_ge n h with hn | hn
  · rw [ite_eq_right (by omega), coeffOne, Nat.mod_eq_of_lt hn]
    rcases eq_or_lt_of_le hh with rfl | h2
    · interval_cases n <;> norm_num
    · rw [Nat.mod_eq_of_lt h2]
      split_ifs <;> simp_all
  · rw [ite_eq_left hn, coeffOne, coeffOne, ← Nat.mod_eq_sub_mod hn]
    rcases eq_or_lt_of_le hn with rfl | hn
    · rcases eq_or_lt_of_le hh with rfl | h2
      · norm_num
      · rw [Nat.mod_self, Nat.mod_eq_of_lt h2]
        have h1 : h ≠ 1 := by omega
        simp [h2.ne', h1]
    · have e0 : n ≠ 0 := by omega
      have e1 : n ≠ 1 := by omega
      have e2 : n ≠ 2 := by omega
      have e3 : n - h ≠ 0 := by omega
      simp only [ne_eq, e0, e1, e2, e3, not_false_eq_true, and_true, sub_self, ite_false]

/-- Substitute `X ^ d` for `X`; degree `0` does not occur for a prime and gives `0`. -/
private noncomputable def dilate (d : ℕ) (c : PowerSeries ℝ) : PowerSeries ℝ :=
  if hd : d = 0 then 0 else PowerSeries.expand d hd c

private theorem dilate_mul (d : ℕ) (a b : PowerSeries ℝ) :
    dilate d (a * b) = dilate d a * dilate d b := by
  unfold dilate
  split_ifs <;> simp

/-- Asking for multiplicity one at `P` multiplies the generating series by `localOne h`, dilated to
the degree of `P`. -/
private theorem gen_one (hh : 2 ≤ h) (hP : P ∈ monicIrreducible F) {R : F[X] → Prop}
    (hR : ∀ (k : ℕ) (f : F[X]), f.Monic → (R (P ^ k * f) ↔ R f)) :
    gen F h (fun f => R f ∧ (normalizedFactors f).count P = 1) =
      dilate P.natDegree (localOne h) * gen F h R := by
  have hd := hP.2.natDegree_pos.ne'
  rw [gen_partition hP R, Finset.sum_congr rfl fun k hk =>
    gen_count hP (Finset.mem_range.mp hk) (hR k), ← Finset.sum_mul, ← mul_assoc,
    gen_count hP (by omega) (hR 1), one_mul, dilate, dite_eq_right hd]
  congr 1
  have e := congrArg (PowerSeries.expand P.natDegree hd) (localOne_mul hh)
  simpa only [map_mul, map_sum, map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm] using e.symm

omit [Fintype F] in
/-- Take out an `h`-th power of maximal degree. -/
private theorem exists_split (hh : 0 < h) (hf : f.Monic) :
    ∃ a b : F[X], a.Monic ∧ b ∈ hFree F h ∧ a ^ h * b = f := by
  let s : Set ℕ := {d | ∃ a : F[X], a.Monic ∧ a ^ h ∣ f ∧ a.natDegree = d}
  have hb : BddAbove s := ⟨f.natDegree, by
    rintro _ ⟨a, ha, hd, rfl⟩
    have e := natDegree_le_of_dvd hd hf.ne_zero
    rw [natDegree_pow] at e
    exact (Nat.le_mul_of_pos_left _ hh).trans e⟩
  obtain ⟨a, ha, ⟨b, rfl⟩, hd⟩ := Nat.sSup_mem (s := s) ⟨0, 1, monic_one, by simp, by simp⟩ hb
  have hm := (ha.pow h).of_mul_monic_left hf
  refine ⟨a, b, ha, ⟨hm, fun P hP ⟨c, hc⟩ => ?_⟩, rfl⟩
  have e := le_csSup hb (show (a * P).natDegree ∈ s from
    ⟨a * P, ha.mul hP.1, ⟨c, by rw [hc, mul_pow, mul_assoc]⟩, rfl⟩)
  rw [← hd, ha.natDegree_mul hP.1] at e
  have := hP.2.natDegree_pos
  omega

omit [Fintype F] in
private theorem split_unique {a b g : F[X]} (ha : a.Monic) (hb : b.Monic)
    (hf : f ∈ hFree F h) (hg : g ∈ hFree F h) (e : a ^ h * f = b ^ h * g) : a = b ∧ f = g := by
  have hab : normalizedFactors a = normalizedFactors b := by
    refine Multiset.ext.mpr fun P => ?_
    by_cases hP : P ∈ monicIrreducible F
    · have e' := congrArg (fun r => (normalizedFactors r).count P) e
      simp only [normalizedFactors_mul (ha.pow h).ne_zero hf.1.ne_zero,
        normalizedFactors_mul (hb.pow h).ne_zero hg.1.ne_zero, normalizedFactors_pow,
        Multiset.count_add, Multiset.count_nsmul] at e'
      have h1 := (mem_hFree_iff.mp hf).2 P hP
      have h2 := (mem_hFree_iff.mp hg).2 P hP
      have h3 := congrArg (· / h) e'
      simpa [Nat.mul_add_div (Nat.zero_lt_of_lt h1), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
        using h3
    · rw [Multiset.count_eq_zero_of_notMem fun e => hP (mem_monic e),
        Multiset.count_eq_zero_of_notMem fun e => hP (mem_monic e)]
  have := congrArg Multiset.prod hab
  rw [prod_normalizedFactors_eq ha.ne_zero, prod_normalizedFactors_eq hb.ne_zero,
    ha.normalize_eq_self, hb.normalize_eq_self] at this
  subst this
  exact ⟨rfl, mul_left_cancel₀ (ha.pow h).ne_zero e⟩

/-- The geometric series `1 / (1 - q X)`, which counts all monic polynomials. -/
private noncomputable def geom (F : Type*) [Fintype F] : PowerSeries ℝ :=
  PowerSeries.mk fun n => (Fintype.card F : ℝ) ^ n

private theorem gen_mul_expand (F : Type*) [Field F] [Fintype F] (hh : 0 < h) :
    gen F h (fun _ => True) * PowerSeries.expand h hh.ne' (geom F) = geom F := by
  ext n
  let E (j : ℕ) : Finset F[X] := if h ∣ j then fixedDegreeMonic F (j / h) else ∅
  let S (i : ℕ) : Finset F[X] := (fixedDegreeMonic F i).filter fun f => f ∈ hFree F h ∧ True
  have hE (j : ℕ) : (PowerSeries.coeff j) (PowerSeries.expand h hh.ne' (geom F)) =
      ((E j).card : ℝ) := by
    rw [PowerSeries.coeff_expand, geom]
    split_ifs with hj
    · simp [E, hj, card_fixedDegreeMonic]
    · simp [E, hj]
  have hcard : ((Finset.antidiagonal n).sigma fun p => S p.1 ×ˢ E p.2).card =
      (fixedDegreeMonic F n).card := by
    refine Finset.card_bij (fun x _ => x.2.2 ^ h * x.2.1) ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, b, a⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, S, E,
        Finset.mem_filter, mem_fixedDegreeMonic] at hx
      obtain ⟨rfl, ⟨⟨hb, rfl⟩, -⟩, ha⟩ := hx
      split_ifs at ha with hj
      · obtain ⟨ha, hd⟩ := mem_fixedDegreeMonic.mp ha
        refine mem_fixedDegreeMonic.mpr ⟨(ha.pow h).mul hb, ?_⟩
        rw [(ha.pow h).natDegree_mul hb, natDegree_pow, hd, Nat.mul_div_cancel' hj, add_comm]
      · simp at ha
    · rintro ⟨⟨i, j⟩, b, a⟩ hx ⟨⟨i', j'⟩, b', a'⟩ hx' e
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, S, E,
        Finset.mem_filter, mem_fixedDegreeMonic] at hx hx'
      obtain ⟨hn, ⟨⟨hb, rfl⟩, hb', -⟩, ha⟩ := hx
      obtain ⟨hn', ⟨⟨hc, rfl⟩, hc', -⟩, ha'⟩ := hx'
      split_ifs at ha with hj
      · split_ifs at ha' with hj'
        · obtain ⟨rfl, rfl⟩ := split_unique (mem_fixedDegreeMonic.mp ha).1
            (mem_fixedDegreeMonic.mp ha').1 hb' hc' e
          obtain rfl : j = j' := by omega
          rfl
        · simp at ha'
      · simp at ha
    · intro f hf
      obtain ⟨hm, rfl⟩ := mem_fixedDegreeMonic.mp hf
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_split hh hm
      refine ⟨⟨(b.natDegree, h * a.natDegree), b, a⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, S, E,
        Finset.mem_filter, mem_fixedDegreeMonic, dvd_mul_right, ite_true,
        Nat.mul_div_cancel_left _ hh, and_true]
      exact ⟨by rw [(ha.pow h).natDegree_mul hb.1, natDegree_pow, add_comm], ⟨hb.1, hb⟩, ha⟩
  rw [PowerSeries.coeff_mul, geom, PowerSeries.coeff_mk, ← geom]
  simp only [hE, gen, PowerSeries.coeff_mk]
  rw [← Nat.cast_pow, ← card_fixedDegreeMonic F n, ← hcard, Finset.card_sigma]
  push_cast
  exact Finset.sum_congr rfl fun p _ => by rw [Finset.card_product, Nat.cast_mul]

/-- The `h`-free monic polynomials have the generating series `(1 - q X ^ h) / (1 - q X)`. -/
private theorem gen_true (F : Type*) [Field F] [Fintype F] (hh : 0 < h) :
    gen F h (fun _ => True) =
      geom F - PowerSeries.C (Fintype.card F : ℝ) * PowerSeries.X ^ h * geom F := by
  have hg : geom F * (1 - PowerSeries.C (Fintype.card F : ℝ) * PowerSeries.X) = 1 := by
    ext n
    rw [mul_sub, mul_one, mul_left_comm, map_sub, PowerSeries.coeff_C_mul]
    rcases n with _ | n
    · simp [geom]
    · rw [PowerSeries.coeff_succ_mul_X]
      simp [geom, pow_succ, mul_comm, PowerSeries.coeff_one]
  have hg' := congrArg (PowerSeries.expand h hh.ne') hg
  rw [map_mul, map_sub, map_one, map_mul, PowerSeries.expand_X, PowerSeries.expand_C] at hg'
  calc
    _ = gen F h (fun _ => True) * (PowerSeries.expand h hh.ne' (geom F) *
        (1 - PowerSeries.C (Fintype.card F : ℝ) * PowerSeries.X ^ h)) := by rw [hg', mul_one]
    _ = _ := by rw [← mul_assoc, gen_mul_expand F hh]; ring

/-- The monic irreducible polynomials of degree at most `n`. -/
private noncomputable def primesUpTo (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  (Finset.range (n + 1)).biUnion (primes F)

private theorem mem_primesUpTo :
    P ∈ primesUpTo F n ↔ P ∈ monicIrreducible F ∧ P.natDegree ≤ n := by
  simp only [primesUpTo, Finset.mem_biUnion, Finset.mem_range, mem_primes, Nat.lt_succ_iff]
  exact ⟨fun ⟨d, hd, hP, e⟩ => ⟨hP, e ▸ hd⟩, fun e => ⟨_, e.2, e.1, rfl⟩⟩

/-- `ω₁ f` as a sum of indicators over the primes of degree at most `deg f`. -/
private theorem omegaMult_eq (hf : f.Monic) (hd : f.natDegree = n) : (omegaMult F 1 f : ℝ) =
    ∑ P ∈ primesUpTo F n, if (normalizedFactors f).count P = 1 then 1 else 0 := by
  rw [Finset.sum_boole, omegaMult, ite_eq_right hf.ne_zero]
  congr 2
  ext P
  simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_primesUpTo]
  refine ⟨fun ⟨hP, hc⟩ => ⟨⟨mem_monic hP, hd ▸ natDegree_le_of_dvd
    (dvd_of_mem_normalizedFactors hP) hf.ne_zero⟩, hc⟩, fun ⟨_, hc⟩ => ⟨?_, hc⟩⟩
  exact Multiset.count_pos.mp (by omega)

private theorem card_eq_coeff (R : F[X] → Prop) [DecidablePred R] (n : ℕ) :
    (∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), if R f then (1 : ℝ) else 0) =
      PowerSeries.coeff n (gen F h R) := by
  rw [Finset.sum_boole, gen, PowerSeries.coeff_mk]
  congr 2
  ext f
  simp only [Finset.mem_filter, and_assoc]

/-- The sum of `ω₁` over the `h`-free polynomials of degree `n`, one prime at a time. -/
private theorem sum_omega (hh : 2 ≤ h) (n : ℕ) :
    ∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), (omegaMult F 1 f : ℝ) =
      PowerSeries.coeff n ((∑ P ∈ primesUpTo F n, dilate P.natDegree (localOne h)) *
        gen F h fun _ => True) := by
  rw [Finset.sum_congr rfl fun f hf => omegaMult_eq
    (mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hf).1).1
    (mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hf).1).2, Finset.sum_comm, Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [card_eq_coeff, ← gen_one hh (mem_primesUpTo.mp hP).1 fun _ _ _ => Iff.rfl]
  simp only [true_and]

/-- Expand the square of `ω₁` over pairs of primes; the diagonal pairs give the last two sums. -/
private theorem sum_omega_sq (hh : 2 ≤ h) (n : ℕ) :
    ∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), (omegaMult F 1 f : ℝ) ^ 2 =
      PowerSeries.coeff n (((∑ P ∈ primesUpTo F n, dilate P.natDegree (localOne h)) ^ 2 -
        ∑ P ∈ primesUpTo F n, dilate P.natDegree (localOne h ^ 2) +
        ∑ P ∈ primesUpTo F n, dilate P.natDegree (localOne h)) * gen F h fun _ => True) := by
  let a (P : F[X]) := dilate P.natDegree (localOne h)
  have hpair (P : F[X]) (hP : P ∈ primesUpTo F n) (Q : F[X]) (hQ : Q ∈ primesUpTo F n) :
      (∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h),
        if (normalizedFactors f).count Q = 1 ∧ (normalizedFactors f).count P = 1 then (1 : ℝ)
          else 0) = PowerSeries.coeff n
        ((a P * a Q - (if P = Q then a P ^ 2 - a P else 0)) * gen F h fun _ => True) := by
    have hone (P : F[X]) (hP : P ∈ primesUpTo F n) :
        gen F h (fun f => (normalizedFactors f).count P = 1) = a P * gen F h fun _ => True := by
      rw [← gen_one hh (mem_primesUpTo.mp hP).1 fun _ _ _ => Iff.rfl]
      simp only [true_and]
    rw [card_eq_coeff]
    split_ifs with e
    · subst e
      simp only [and_self]
      rw [hone P hP]
      congr 2
      ring
    · rw [gen_one hh (mem_primesUpTo.mp hP).1 fun k f hf => by
        rw [count_pow_mul (mem_primesUpTo.mp hP).1 hf.ne_zero, ite_eq_right e, zero_add],
        hone Q hQ, sub_zero, mul_assoc]
  have hsum : (∑ P ∈ primesUpTo F n, a P) ^ 2 - ∑ P ∈ primesUpTo F n, a P ^ 2 +
      ∑ P ∈ primesUpTo F n, a P = ∑ P ∈ primesUpTo F n, ∑ Q ∈ primesUpTo F n,
        (a P * a Q - (if P = Q then a P ^ 2 - a P else 0)) := by
    rw [pow_two, Finset.sum_mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl fun P hP => ite_eq_left hP, Finset.sum_sub_distrib]
    ring
  have hsq (P : F[X]) : dilate P.natDegree (localOne h ^ 2) = a P ^ 2 := by
    rw [pow_two, dilate_mul, ← pow_two]
  simp only [hsq]
  rw [hsum, Finset.sum_mul, map_sum]
  rw [Finset.sum_congr rfl fun f hf => by rw [pow_two, omegaMult_eq
    (mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hf).1).1
    (mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hf).1).2, Finset.sum_mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Finset.sum_comm, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [← hpair P hP Q hQ]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp_all

/-- The coefficient of `X ^ m` is `∑ a_d c_j` over `d * j = m`, where `a_d` is the number of monic
irreducible polynomials of degree `d` and `c_j` the coefficient of `X ^ j` in `c`. -/
private noncomputable def conv (F : Type*) [Field F] [Fintype F] (c : PowerSeries ℝ) :
    PowerSeries ℝ :=
  PowerSeries.mk fun m => ∑ p ∈ m.divisorsAntidiagonal,
    ((primes F p.1).card : ℝ) * PowerSeries.coeff p.2 c

/-- Up to degree `n`, the sum of a dilated series over the primes is `conv F c`. -/
private theorem coeff_sum_dilate {c : PowerSeries ℝ} (h0 : PowerSeries.coeff 0 c = 0) {m : ℕ}
    (hmn : m ≤ n) : PowerSeries.coeff m (∑ P ∈ primesUpTo F n, dilate P.natDegree c) =
      PowerSeries.coeff m (conv F c) := by
  have hdis : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (primes F) :=
    fun d _ e _ hde => Finset.disjoint_left.mpr fun P hP hQ =>
      hde ((mem_primes.mp hP).2.symm.trans (mem_primes.mp hQ).2)
  rw [map_sum, primesUpTo, Finset.sum_biUnion hdis, conv, PowerSeries.coeff_mk,
    Nat.sum_divisorsAntidiagonal fun d j => ((primes F d).card : ℝ) * PowerSeries.coeff j c]
  have hterm (d : ℕ) : ∑ P ∈ primes F d, PowerSeries.coeff m (dilate P.natDegree c) =
      (primes F d).card * PowerSeries.coeff m (dilate d c) := by
    rw [Finset.sum_congr rfl fun P hP => by rw [(mem_primes.mp hP).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun d _ => hterm d]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun d hd => ?_) (fun d hd => ?_) fun d hd => ?_
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.divisor_le hd).trans hmn))
  · obtain ⟨-, hd⟩ := Finset.mem_sdiff.mp hd
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [primes_zero]
    rw [dilate, dite_eq_right hd0, PowerSeries.coeff_expand]
    split_ifs with hdm
    · obtain rfl : m = 0 := by_contra fun hm => hd (Nat.mem_divisors.mpr ⟨hdm, hm⟩)
      rw [Nat.zero_div, h0, mul_zero]
    · rw [mul_zero]
  · obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
    rw [dilate, dite_eq_right (ne_zero_of_dvd_ne_zero hm hdm), PowerSeries.coeff_expand,
      ite_eq_left hdm]

private theorem coeff_mul_congr {a b c e : PowerSeries ℝ}
    (hab : ∀ m ≤ n, PowerSeries.coeff m a = PowerSeries.coeff m b)
    (hce : ∀ m ≤ n, PowerSeries.coeff m c = PowerSeries.coeff m e) :
    ∀ m ≤ n, PowerSeries.coeff m (a * c) = PowerSeries.coeff m (b * e) := by
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  rw [hab _ (by omega), hce _ (by omega)]

private theorem coeff_zero_localOne (h : ℕ) : PowerSeries.coeff 0 (localOne h) = 0 := by
  rcases h with _ | h <;> simp [localOne, coeffOne]

private theorem moment_one (hh : 2 ≤ h) (n : ℕ) :
    ∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), (omegaMult F 1 f : ℝ) =
      PowerSeries.coeff n (conv F (localOne h) * gen F h fun _ => True) := by
  rw [sum_omega hh]
  exact coeff_mul_congr (fun m hm => coeff_sum_dilate (coeff_zero_localOne h) hm) (fun _ _ => rfl)
    n le_rfl

private theorem moment_two (hh : 2 ≤ h) (n : ℕ) :
    ∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), (omegaMult F 1 f : ℝ) ^ 2 =
      PowerSeries.coeff n ((conv F (localOne h) ^ 2 - conv F (localOne h ^ 2) +
        conv F (localOne h)) * gen F h fun _ => True) := by
  rw [sum_omega_sq hh]
  have h1 (m : ℕ) (hm : m ≤ n) := coeff_sum_dilate (F := F) (coeff_zero_localOne h) hm
  have h2 (m : ℕ) (hm : m ≤ n) := coeff_sum_dilate (F := F) (c := localOne h ^ 2) (by
    rw [pow_two, PowerSeries.coeff_mul]; simp [coeff_zero_localOne]) hm
  refine coeff_mul_congr (fun m hm => ?_) (fun _ _ => rfl) n le_rfl
  rw [map_add, map_sub, map_add, map_sub, h1 m hm, h2 m hm, pow_two (Finset.sum _ _),
    pow_two (conv F (localOne h)), coeff_mul_congr h1 h1 m hm]

/-- The partial sum up to degree `n` of the series `c` evaluated at `1 / q`. -/
private noncomputable def partialSum (F : Type*) [Fintype F] (c : PowerSeries ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m c * (Fintype.card F : ℝ)⁻¹ ^ m

private theorem coeff_mul_geom (c : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (c * geom F) = (Fintype.card F : ℝ) ^ n * partialSum F c n := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, partialSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [geom, PowerSeries.coeff_mk, pow_sub₀ _ hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    inv_pow]
  ring

/-- Averages over the `h`-free polynomials of degree `n` are partial sums at `1 / q`, up to a
fixed multiple of their last `h` terms. -/
private theorem average (hh : 2 ≤ h) (hn : h ≤ n) (c : PowerSeries ℝ) :
    PowerSeries.coeff n (c * gen F h fun _ => True) / PowerSeries.coeff n (gen F h fun _ => True) =
      partialSum F c n + (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) ^ h - Fintype.card F) *
        (partialSum F c n - partialSum F c (n - h)) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hd : (Fintype.card F : ℝ) < (Fintype.card F : ℝ) ^ h := by
    simpa using pow_lt_pow_right₀ hq (show 1 < h by omega)
  have key (c : PowerSeries ℝ) : PowerSeries.coeff n (c * gen F h fun _ => True) =
      (Fintype.card F : ℝ) ^ (n - h) * ((Fintype.card F : ℝ) ^ h * partialSum F c n -
        Fintype.card F * partialSum F c (n - h)) := by
    rw [gen_true F (by omega), show c * (geom F - PowerSeries.C (Fintype.card F : ℝ) *
      PowerSeries.X ^ h * geom F) = c * geom F - PowerSeries.C (Fintype.card F : ℝ) *
      (PowerSeries.X ^ h * (c * geom F)) by ring, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left hn, coeff_mul_geom, coeff_mul_geom]
    nth_rw 1 [show n = n - h + h by omega]
    rw [pow_add]
    ring
  have h1 (m : ℕ) : partialSum F 1 m = 1 := by
    rw [partialSum, Finset.sum_eq_single 0] <;> simp +contextual [PowerSeries.coeff_one]
  have e1 := key 1
  rw [one_mul, h1, h1] at e1
  rw [key c, e1]
  have h2 : (Fintype.card F : ℝ) ^ h - Fintype.card F ≠ 0 := (sub_pos.mpr hd).ne'
  have h3 : (Fintype.card F : ℝ) ^ (n - h) ≠ 0 := pow_ne_zero _ (by positivity)
  rw [mul_div_mul_left _ _ h3, mul_one, mul_one]
  field_simp
  ring

/-- Coefficients of at most linear growth that start at index two give a double series over the
prime degrees and the exponents that converges absolutely, even with a square weight. -/
private theorem summable_weighted (F : Type*) [Field F] [Fintype F] {c : ℕ → ℝ} (h0 : c 0 = 0)
    (h1 : c 1 = 0) (hc : ∀ j, |c j| ≤ j + 1) : Summable fun p : ℕ × ℕ =>
      ((primes F p.1).card : ℝ) * |c p.2| * (((p.1 * p.2 : ℕ) : ℝ) ^ 2 *
        (Fintype.card F : ℝ)⁻¹ ^ (p.1 * p.2)) := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have half : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hf := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 half
  have hg := ((summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 half).add hf).mul_left 4
  refine (hf.mul_of_nonneg hg (fun _ => by positivity) fun _ => by positivity).of_nonneg_of_le
    (fun _ => by positivity) fun ⟨d, j⟩ => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [primes_zero]
  rcases j with _ | _ | i
  · simp [h0]
  · simp [h1]
  have hx : (Fintype.card F : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hq
  have hx0 : 0 ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  have hle : d + i ≤ d * (i + 1) := by nlinarith
  have hpow : ((primes F d).card : ℝ) * (Fintype.card F : ℝ)⁻¹ ^ (d * (i + 1 + 1)) ≤
      (1 / 2) ^ (d + i) := by
    calc
      _ ≤ (Fintype.card F : ℝ) ^ d * (Fintype.card F : ℝ)⁻¹ ^ (d * (i + 1 + 1)) := by
        gcongr
        exact card_primes_le F d
      _ = (Fintype.card F : ℝ)⁻¹ ^ (d * (i + 1)) := by
        rw [mul_add d (i + 1) 1, mul_one, pow_add, mul_left_comm, ← mul_pow,
          mul_inv_cancel₀ (by positivity), one_pow, mul_one]
      _ ≤ (1 / 2) ^ (d * (i + 1)) := pow_le_pow_left₀ hx0 hx _
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  calc
    _ = |c (i + 1 + 1)| * ((d * (i + 1 + 1) : ℕ) : ℝ) ^ 2 * (((primes F d).card : ℝ) *
        (Fintype.card F : ℝ)⁻¹ ^ (d * (i + 1 + 1))) := by ring
    _ ≤ (((i + 1 + 1 : ℕ) : ℝ) + 1) * ((d * (i + 1 + 1) : ℕ) : ℝ) ^ 2 * (1 / 2) ^ (d + i) := by
      gcongr
      exact hc _
    _ = _ := by
      push_cast
      rw [pow_add, pow_add, pow_add]
      ring

private theorem tsum_fiber {c : ℕ → ℝ} (h0 : c 0 = 0) (g : ℕ → ℝ) (m : ℕ) :
    ∑' p : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {m}, ((primes F p.1.1).card : ℝ) * c p.1.2 *
      g (p.1.1 * p.1.2) = PowerSeries.coeff m (conv F (PowerSeries.mk c)) * g m := by
  simp only [conv, PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.divisorsAntidiagonal_zero, Finset.sum_empty, zero_mul]
    convert tsum_zero with p
    rcases Nat.mul_eq_zero.mp (show p.1.1 * p.1.2 = 0 from p.2) with e | e
    · simp [e, primes_zero]
    · simp [e, h0]
  · let f (p : ℕ × ℕ) : ℝ := (primes F p.1).card * c p.2 * g (p.1 * p.2)
    have hs : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {m} = (m.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      ext p
      simp [hm]
    refine (tsum_congr_set_coe f hs).trans ((Finset.tsum_subtype' _ f).trans ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by simp only [f, (Nat.mem_divisorsAntidiagonal.mp hp).1]

/-- The series `conv F c` at `1 / q` converges absolutely, even with a square weight. -/
private theorem summable_conv (F : Type*) [Field F] [Fintype F] {c : ℕ → ℝ} (h0 : c 0 = 0)
    (h1 : c 1 = 0) (hc : ∀ j, |c j| ≤ j + 1) : Summable fun m : ℕ => (m : ℝ) ^ 2 *
      |PowerSeries.coeff m (conv F (PowerSeries.mk c)) * (Fintype.card F : ℝ)⁻¹ ^ m| := by
  have hs := (summable_weighted F h0 h1 hc).hasSum.tsum_fiberwise fun p : ℕ × ℕ => p.1 * p.2
  refine hs.summable.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
  rw [tsum_fiber (c := fun j => |c j|) (by simp [h0]) (fun m => (m : ℝ) ^ 2 *
    (Fintype.card F : ℝ)⁻¹ ^ m), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤
    (Fintype.card F : ℝ)⁻¹ ^ m), mul_left_comm]
  gcongr
  simp only [conv, PowerSeries.coeff_mk]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul, Nat.abs_cast]

/-- A sum over the monic irreducible polynomials whose terms depend only on the degree. -/
private theorem hasSum_primes {g : ℕ → ℝ} {a : ℝ}
    (hs : Summable fun d => ((primes F d).card : ℝ) * |g d|)
    (ha : HasSum (fun d => ((primes F d).card : ℝ) * g d) a) :
    HasSum (fun P : monicIrreducible F => g P.1.natDegree) a := by
  let deg (P : monicIrreducible F) := P.1.natDegree
  have hmem (d : ℕ) : deg ⁻¹' {d} = ((primes F d).subtype (· ∈ monicIrreducible F) : Set _) := by
    ext P
    simp [deg, mem_primes]
  have hcard (d : ℕ) : ((primes F d).subtype (· ∈ monicIrreducible F)).card =
      (primes F d).card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun P hP => (mem_primes.mp hP).1]
  have hsum : Summable fun P : monicIrreducible F => g P.1.natDegree := by
    refine Summable.of_abs (summable_of_sum_le (c := ∑' d, ((primes F d).card : ℝ) * |g d|)
      (fun _ => abs_nonneg _) fun u => ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (s := u) (g := deg)
      fun P hP => Finset.mem_image_of_mem deg hP]
    refine (Finset.sum_le_sum fun d _ => ?_).trans
      (hs.sum_le_tsum (u.image deg) fun _ _ => by positivity)
    rw [Finset.sum_congr rfl fun P hP => by
      rw [show P.1.natDegree = d from (Finset.mem_filter.mp hP).2], Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (abs_nonneg _)
    rw [← hcard]
    refine Finset.card_le_card fun P hP => ?_
    rw [Finset.mem_subtype, mem_primes]
    exact ⟨P.2, (Finset.mem_filter.mp hP).2⟩
  convert hsum.hasSum
  refine ha.unique ((hsum.hasSum.tsum_fiberwise deg).congr_fun fun d => ?_)
  refine (((tsum_congr_set_coe (fun P => g (deg P)) (hmem d)).trans
    (Finset.tsum_subtype' _ fun P => g (deg P))).trans ?_).symm
  rw [Finset.sum_congr rfl fun P hP => by
    rw [show deg P = d from (mem_primes.mp (Finset.mem_subtype.mp hP)).2], Finset.sum_const,
    nsmul_eq_mul, hcard]

/-- Summing a power series without terms below degree two over all primes, at `1 / |P|`, regroups
into the series `conv F c` at `1 / q`. -/
private theorem hasSum_conv (F : Type*) [Field F] [Fintype F] {c : ℕ → ℝ} (h0 : c 0 = 0)
    (h1 : c 1 = 0) (hc : ∀ j, |c j| ≤ j + 1) :
    HasSum (fun P : monicIrreducible F => ∑' j, c j * (polyNorm F P)⁻¹ ^ j)
      (∑' m, PowerSeries.coeff m (conv F (PowerSeries.mk c)) * (Fintype.card F : ℝ)⁻¹ ^ m) := by
  let x : ℝ := (Fintype.card F : ℝ)⁻¹
  have hx : 0 ≤ x := by positivity
  let g (d : ℕ) : ℝ := ∑' j, c j * x ^ (d * j)
  have habs : Summable fun p : ℕ × ℕ => ((primes F p.1).card : ℝ) * |c p.2| * x ^ (p.1 * p.2) := by
    refine (summable_weighted F h0 h1 hc).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    rcases Nat.eq_zero_or_pos (p.1 * p.2) with e | e
    · rcases Nat.mul_eq_zero.mp e with e | e
      · simp [e, primes_zero]
      · simp [e, h0]
    · have : (1 : ℝ) ≤ (p.1 * p.2 : ℕ) := by exact_mod_cast e
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ this)
  have hs : Summable fun p : ℕ × ℕ => ((primes F p.1).card : ℝ) * c p.2 * x ^ (p.1 * p.2) := by
    refine Summable.of_abs (habs.congr fun p => ?_)
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg hx _)]
  have hfib : HasSum (fun p : ℕ × ℕ => ((primes F p.1).card : ℝ) * c p.2 * x ^ (p.1 * p.2))
      (∑' m, PowerSeries.coeff m (conv F (PowerSeries.mk c)) * x ^ m) := by
    convert hs.hasSum
    rw [← (hs.hasSum.tsum_fiberwise fun p : ℕ × ℕ => p.1 * p.2).tsum_eq]
    exact tsum_congr fun m => (tsum_fiber h0 (x ^ ·) m).symm
  have hdeg : HasSum (fun d => ((primes F d).card : ℝ) * g d)
      (∑' m, PowerSeries.coeff m (conv F (PowerSeries.mk c)) * x ^ m) := by
    refine (hfib.prod_fiberwise fun d => (hs.prod_factor d).hasSum).congr_fun fun d => ?_
    simp only [g, mul_assoc, tsum_mul_left]
  have habsdeg : Summable fun d => ((primes F d).card : ℝ) * |g d| := by
    refine habs.prod.of_nonneg_of_le (fun _ => by positivity) fun d => ?_
    have e (j : ℕ) : ((primes F d).card : ℝ) * |c j| * x ^ (d * j) =
        ‖((primes F d).card : ℝ) * c j * x ^ (d * j)‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg hx _)]
    calc
      _ = ‖∑' j, ((primes F d).card : ℝ) * c j * x ^ (d * j)‖ := by
        simp only [g, mul_assoc, tsum_mul_left, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      _ ≤ ∑' j, ‖((primes F d).card : ℝ) * c j * x ^ (d * j)‖ :=
        norm_tsum_le_tsum_norm ((habs.prod_factor d).congr e)
      _ = _ := tsum_congr fun j => (e j).symm
  refine (hasSum_primes habsdeg hdeg).congr_fun fun P => ?_
  rw [polyNorm_of_ne_zero F P.2.1.ne_zero]
  exact tsum_congr fun j => by rw [← inv_pow, ← pow_mul]

private theorem tsum_mul_series {a b : PowerSeries ℝ} {y : ℝ}
    (ha : Summable fun n => ‖PowerSeries.coeff n a * y ^ n‖)
    (hb : Summable fun n => ‖PowerSeries.coeff n b * y ^ n‖) :
    (∑' n, PowerSeries.coeff n a * y ^ n) * (∑' n, PowerSeries.coeff n b * y ^ n) =
      ∑' n, PowerSeries.coeff n (a * b) * y ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

variable {y : ℝ}

private theorem summable_localOne (h : ℕ) (hy0 : 0 ≤ y) (hy : y < 1) :
    Summable fun n => ‖PowerSeries.coeff n (localOne h) * y ^ n‖ := by
  refine (summable_geometric_of_lt_one hy0 hy).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [localOne, PowerSeries.coeff_mk, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0 n)]
  exact mul_le_of_le_one_left (pow_nonneg hy0 n) (abs_coeffOne_le h n)

/-- The value of `localOne h` at `y`. -/
private theorem tsum_localOne (hh : 2 ≤ h) (hy0 : 0 ≤ y) (hy : y < 1) :
    ∑' n, PowerSeries.coeff n (localOne h) * y ^ n = y * (1 - y) / (1 - y ^ h) := by
  have hc (n : ℕ) : PowerSeries.coeff n (∑ k ∈ Finset.range h, PowerSeries.X ^ k : PowerSeries ℝ) =
      if n < h then 1 else 0 := by
    simp [PowerSeries.coeff_X_pow]
  have hn (n : ℕ) (hn : n ∉ Finset.range h) : PowerSeries.coeff n
      (∑ k ∈ Finset.range h, PowerSeries.X ^ k : PowerSeries ℝ) * y ^ n = 0 := by
    rw [hc, ite_eq_right (by simpa using hn), zero_mul]
  have e := tsum_mul_series (b := ∑ k ∈ Finset.range h, PowerSeries.X ^ k)
    (summable_localOne h hy0 hy) (summable_of_ne_finset_zero (s := Finset.range h) fun n h' => by
      rw [hn n h', norm_zero])
  have hX : ∑' n, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℝ) * y ^ n = y := by
    rw [tsum_eq_single 1 fun n hn => by rw [PowerSeries.coeff_X, ite_eq_right hn, zero_mul],
      PowerSeries.coeff_one_X, one_mul, pow_one]
  rw [localOne_mul hh, hX, tsum_eq_sum hn,
    Finset.sum_congr rfl fun n hn => by rw [hc, ite_eq_left (Finset.mem_range.mp hn), one_mul]] at e
  have hd : 1 - y ^ h ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hy0 hy (by omega))).ne'
  rw [eq_div_iff hd, ← geom_sum_mul_neg, ← mul_assoc, e]

private theorem hasSum_inv_mul_pow (hy0 : 0 ≤ y) (hy : y < 1) :
    HasSum (fun j : ℕ => 1 / (j : ℝ) * y ^ j) (-Real.log (1 - y)) := by
  rw [← hasSum_nat_add_iff' 1]
  convert Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hy⟩) using 1
  · ext n
    push_cast
    ring
  · simp

private theorem prime_inv (P : monicIrreducible F) :
    0 < (polyNorm F P)⁻¹ ∧ (polyNorm F P)⁻¹ < 1 := by
  rw [polyNorm_of_ne_zero F P.2.1.ne_zero]
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq P.2.2.natDegree_pos.ne')⟩

/-- The summand of the squared prime sum, before squaring. -/
private theorem prime_term (hh : 2 ≤ h) {z : ℝ} (hz : 1 < z) :
    ∑' n, PowerSeries.coeff n (localOne h) * z⁻¹ ^ n = z ^ (h - 2) * (z - 1) / (z ^ h - 1) := by
  have hz0 : 0 < z := by linarith
  rw [tsum_localOne hh (by positivity) (inv_lt_one_of_one_lt₀ hz)]
  have h1 : z ^ h - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hz (by omega))).ne'
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  rw [Nat.add_sub_cancel, inv_pow, show 1 - (z ^ (k + 2))⁻¹ = (z ^ (k + 2) - 1) / z ^ (k + 2) by
    field_simp]
  field_simp
  ring

/-- The difference of the coefficients of `localOne h` and of `-log (1 - X)`. -/
private noncomputable def coeffDiff (h j : ℕ) : ℝ := coeffOne h j - 1 / j

private theorem coeffDiff_zero (h : ℕ) : coeffDiff h 0 = 0 := by
  have := coeff_zero_localOne h
  rw [localOne, PowerSeries.coeff_mk] at this
  simp [coeffDiff, this]

private theorem coeffOne_one (hh : 2 ≤ h) : coeffOne h 1 = 1 := by
  rw [coeffOne, Nat.mod_eq_of_lt (by omega), ite_eq_left rfl]

private theorem abs_sub_le_add_one {a b : ℝ} {j : ℕ} (h0 : j = 0 → a - b = 0) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) : |a - b| ≤ j + 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [h0 rfl]
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [abs_sub a b]

private theorem abs_one_div_le (j : ℕ) : |1 / (j : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj)

/-- The constant in the first moment, as a series over the degrees. -/
private theorem mertens_sub (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    functionFieldMertensConstant F - hFreeOmegaOneSum F h = Real.eulerMascheroniConstant +
      ∑' m, PowerSeries.coeff m (conv F (PowerSeries.mk (coeffDiff h))) *
        (Fintype.card F : ℝ)⁻¹ ^ m := by
  let δ (j : ℕ) : ℝ := if j = 1 then 1 else 0
  have hδ (j : ℕ) : |δ j| ≤ 1 := by
    simp only [δ]
    split_ifs <;> simp
  have hδy (y : ℝ) : HasSum (fun j => δ j * y ^ j) y := by
    simpa [δ] using hasSum_single (f := fun j => δ j * y ^ j) 1 fun j hj => by simp [δ, hj]
  have h0 : coeffOne h 0 = 0 := by simpa [localOne] using coeff_zero_localOne h
  have hone {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 1) := (summable_localOne h hy0 hy).of_norm.hasSum
  simp only [localOne, PowerSeries.coeff_mk] at hone
  -- the two series of the statement converge separately
  have s1 := (hasSum_conv F (c := fun j => δ j - 1 / j) (by simp [δ]) (by simp [δ]) fun j =>
    abs_sub_le_add_one (by rintro rfl; simp [δ]) (hδ j) (abs_one_div_le j)).summable
  have s2 := (hasSum_conv F (c := fun j => δ j - coeffOne h j) (by simp [δ, h0])
    (by simp [δ, coeffOne_one hh]) fun j => abs_sub_le_add_one (by rintro rfl; simp [δ, h0]) (hδ j)
    (abs_coeffOne_le h j)).summable
  have e1 (P : monicIrreducible F) : ∑' j, (δ j - 1 / j) * (polyNorm F P)⁻¹ ^ j =
      Real.log (1 - 1 / polyNorm F P) + 1 / polyNorm F P := by
    have hP := prime_inv P
    simp only [sub_mul]
    rw [((hδy _).sub (hasSum_inv_mul_pow hP.1.le hP.2)).tsum_eq, one_div]
    ring
  have e2 (P : monicIrreducible F) : ∑' j, (δ j - coeffOne h j) * (polyNorm F P)⁻¹ ^ j =
      (polyNorm F P ^ (h - 1) - 1) / (polyNorm F P * (polyNorm F P ^ h - 1)) := by
    have hP := prime_inv P
    have hz : 1 < polyNorm F P := (one_lt_inv₀ hP.1).mpr hP.2 |>.trans_eq (inv_inv _)
    have e := prime_term hh hz
    simp only [localOne, PowerSeries.coeff_mk] at e
    simp only [sub_mul]
    rw [((hδy _).sub (hone hP.1.le hP.2)).tsum_eq, e]
    have h1 : polyNorm F P ^ h - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hz (by omega))).ne'
    have hz0 : polyNorm F P ≠ 0 := by positivity
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    rw [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
    field_simp
    ring
  rw [functionFieldMertensConstant_eq, hFreeOmegaOneSum_eq, ← tsum_congr e1, ← tsum_congr e2,
    add_sub_assoc, ← s1.tsum_sub s2]
  congr 1
  have := hasSum_conv F (coeffDiff_zero h) (by simp [coeffDiff, coeffOne_one hh]) fun j =>
    abs_sub_le_add_one (by rintro rfl; exact coeffDiff_zero h) (abs_coeffOne_le h j)
      (abs_one_div_le j)
  rw [← this.tsum_eq]
  refine tsum_congr fun P => ?_
  have hP := prime_inv P
  simp only [coeffDiff, sub_mul]
  rw [((hδy _).sub (hasSum_inv_mul_pow hP.1.le hP.2)).tsum_eq,
    ((hδy _).sub (hone hP.1.le hP.2)).tsum_eq,
    ((hone hP.1.le hP.2).sub (hasSum_inv_mul_pow hP.1.le hP.2)).tsum_eq]
  ring

private theorem abs_coeff_sq_le (h j : ℕ) :
    |PowerSeries.coeff j (localOne h ^ 2)| ≤ (j : ℝ) + 1 := by
  rw [pow_two, PowerSeries.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans_eq
    (by rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_one]; push_cast; rfl)
  rw [abs_mul, localOne, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact (mul_le_mul (abs_coeffOne_le _ _) (abs_coeffOne_le _ _) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

private theorem coeff_sq_low (h : ℕ) : PowerSeries.coeff 0 (localOne h ^ 2) = 0 ∧
    PowerSeries.coeff 1 (localOne h ^ 2) = 0 := by
  rw [pow_two]
  simp [PowerSeries.coeff_mul, coeff_zero_localOne, Finset.Nat.antidiagonal_succ]

private theorem mk_coeff (c : PowerSeries ℝ) :
    PowerSeries.mk (fun j => PowerSeries.coeff j c) = c := by
  ext
  simp

/-- The squared prime sum, as a series over the degrees. -/
private theorem sqSum_eq (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    hFreeOmegaOneSqSum F h = ∑' m, PowerSeries.coeff m (conv F (localOne h ^ 2)) *
      (Fintype.card F : ℝ)⁻¹ ^ m := by
  have e := hasSum_conv F (c := fun j => PowerSeries.coeff j (localOne h ^ 2)) (coeff_sq_low h).1
    (coeff_sq_low h).2 (abs_coeff_sq_le h)
  rw [mk_coeff] at e
  rw [← e.tsum_eq, hFreeOmegaOneSqSum_eq]
  refine tsum_congr fun P => ?_
  have hP := prime_inv P
  have hz : 1 < polyNorm F P := (one_lt_inv₀ hP.1).mpr hP.2 |>.trans_eq (inv_inv _)
  have hs := summable_localOne h hP.1.le hP.2
  rw [← prime_term hh hz, pow_two (localOne h), ← tsum_mul_series hs hs, pow_two]

/-- By Gauss's count of irreducible polynomials, the main part of the coefficients of `conv F` is
`q ^ m / m`. -/
private theorem coeff_conv_diff (F : Type*) [Field F] [Fintype F] (h m : ℕ) :
    PowerSeries.coeff m (conv F (PowerSeries.mk (coeffDiff h))) * (Fintype.card F : ℝ)⁻¹ ^ m =
      PowerSeries.coeff m (conv F (localOne h)) * (Fintype.card F : ℝ)⁻¹ ^ m - 1 / m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [conv]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : ∑ p ∈ m.divisorsAntidiagonal, ((primes F p.1).card : ℝ) * (1 / p.2) =
      (Fintype.card F : ℝ) ^ m / m := by
    rw [eq_div_iff hm', Finset.sum_mul]
    have g := congrArg (Nat.cast : ℕ → ℝ) (sum_degree_primes (F := F) hm)
    push_cast at g
    rw [← g, ← Nat.sum_divisorsAntidiagonal fun d _ => (d : ℝ) * (primes F d).card]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have h2 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hp ▸ hm))
    rw [← hp]
    push_cast
    field_simp
  simp only [conv, PowerSeries.coeff_mk, coeffDiff, localOne, mul_sub, Finset.sum_sub_distrib,
    sub_mul]
  rw [e, inv_pow]
  field_simp

/-- A series with an absolutely convergent square-weighted sum has tails `O(1 / n)`. -/
private theorem tail_le {a : ℕ → ℝ} (h0 : a 0 = 0) (ha : Summable fun m : ℕ => (m : ℝ) ^ 2 * |a m|)
    (hn : 0 < n) : |∑ m ∈ Finset.range (n + 1), a m - ∑' m, a m| ≤
      (∑' m : ℕ, (m : ℝ) ^ 2 * |a m|) / n := by
  have hle (m : ℕ) : |a m| ≤ (m : ℝ) ^ 2 * |a m| := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h0]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ this)
  have hs : Summable a := Summable.of_abs (ha.of_nonneg_of_le (fun _ => abs_nonneg _) hle)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← hs.sum_add_tsum_nat_add (n + 1), sub_add_cancel_left, abs_neg, le_div_iff₀ (by positivity),
    mul_comm, ← ha.sum_add_tsum_nat_add (n + 1)]
  have h1 : Summable fun i => |a (i + (n + 1))| := (summable_nat_add_iff (n + 1)).mpr hs.abs
  calc
    _ ≤ (n : ℝ) * ∑' i, |a (i + (n + 1))| := by
      gcongr
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => a (i + (n + 1))) h1
    _ = ∑' i, (n : ℝ) * |a (i + (n + 1))| := tsum_mul_left.symm
    _ ≤ ∑' i, ((i + (n + 1) : ℕ) : ℝ) ^ 2 * |a (i + (n + 1))| := by
      refine (h1.mul_left _).tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff (n + 1)).mpr ha)
      gcongr
      push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)

private theorem harmonic_bound (hn : 0 < n) :
    |∑ m ∈ Finset.range (n + 1), 1 / (m : ℝ) - (Real.log n + Real.eulerMascheroniConstant)| ≤
      1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∑ m ∈ Finset.range (n + 1), 1 / (m : ℝ) = (harmonic n : ℝ) := by
    rw [Finset.sum_range_succ', harmonic]
    push_cast
    simp
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq] at h1
  rw [Real.eulerMascheroniSeq', ite_eq_right hn.ne'] at h2
  have h3 : Real.log (n + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [e, abs_le]
  constructor <;> linarith

/-- The error terms in the first moment. -/
private noncomputable def err (F : Type*) [Field F] [Fintype F] (h m : ℕ) : ℝ :=
  PowerSeries.coeff m (conv F (localOne h)) * (Fintype.card F : ℝ)⁻¹ ^ m - 1 / m

private theorem summable_err (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    Summable fun m : ℕ => (m : ℝ) ^ 2 * |err F h m| := by
  simp only [err, ← coeff_conv_diff]
  exact summable_conv F (coeffDiff_zero h) (by simp [coeffDiff, coeffOne_one hh]) fun j =>
    abs_sub_le_add_one (by rintro rfl; exact coeffDiff_zero h) (abs_coeffOne_le h j)
      (abs_one_div_le j)

/-- Partial sums of the first-moment series, with error `O(1 / n)`. -/
private theorem partialSum_one (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    ∃ K : ℝ, ∀ n : ℕ, 0 < n → |partialSum F (conv F (localOne h)) n -
      (Real.log n + (functionFieldMertensConstant F - hFreeOmegaOneSum F h))| ≤ K / n := by
  refine ⟨1 + ∑' m : ℕ, (m : ℝ) ^ 2 * |err F h m|, fun n hn => ?_⟩
  have h1 := harmonic_bound hn
  have h2 := tail_le (a := err F h) (by simp [err, conv]) (summable_err F hh) hn
  have e : partialSum F (conv F (localOne h)) n = ∑ m ∈ Finset.range (n + 1), 1 / (m : ℝ) +
      ∑ m ∈ Finset.range (n + 1), err F h m := by
    rw [partialSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [err]; ring
  rw [e, mertens_sub F hh, add_div, tsum_congr (g := err F h) (coeff_conv_diff F h)]
  refine (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [abs_le.mp h1, abs_le.mp h2]

/-- Partial sums of the series of the squared prime sum, with error `O(1 / n)`. -/
private theorem partialSum_sq (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    ∃ K : ℝ, ∀ n : ℕ, 0 < n → |partialSum F (conv F (localOne h ^ 2)) n - hFreeOmegaOneSqSum F h| ≤
      K / n := by
  have e := summable_conv F (c := fun j => PowerSeries.coeff j (localOne h ^ 2)) (coeff_sq_low h).1
    (coeff_sq_low h).2 (abs_coeff_sq_le h)
  rw [mk_coeff] at e
  rw [sqSum_eq F hh]
  exact ⟨_, fun n hn => tail_le (by simp [conv]) e hn⟩

/-- The part of a product of two partial sums beyond the triangle `i + j ≤ n`. -/
private noncomputable def corner (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) with n < p.1 + p.2, u p.1 * v p.2

private theorem corner_eq (u v : ℕ → ℝ) (n : ℕ) : corner u v n =
    (∑ i ∈ Finset.range (n + 1), u i) * (∑ j ∈ Finset.range (n + 1), v j) -
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m, u p.1 * v p.2 := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not _
    (fun p : ℕ × ℕ => n < p.1 + p.2), corner, eq_comm, sub_eq_iff_eq_add, add_right_inj,
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_antidiagonal] at *
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega

private theorem corner_comm (u v : ℕ → ℝ) (n : ℕ) : corner u v n = corner v u n := by
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [add_comm, mul_comm]

/-- If `u i = O(1 / i)`, then on `i + j > n` the factor `j` for the number of `i` and `n ≤ i * j`
make the corner `O(1 / n)`. -/
private theorem abs_corner_le {u v : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i : ℕ, 0 < i → |u i| ≤ C / i) (hv : Summable fun j : ℕ => (j : ℝ) ^ 2 * |v j|)
    (hn : 0 < n) : |corner u v n| ≤ C * (∑' j : ℕ, (j : ℝ) ^ 2 * |v j|) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [corner, Finset.sum_filter, Finset.sum_product_right]
  have hj (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      |∑ i ∈ Finset.range (n + 1), if n < i + j then u i * v j else 0| ≤
        C / n * ((j : ℝ) ^ 2 * |v j|) := by
    have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (C * j / n * |v j|) fun i hi => ?_).trans ?_)
    · obtain ⟨hi, hij⟩ := Finset.mem_filter.mp hi
      have hin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((hu i (by omega)).trans ?_) (abs_nonneg _)
      have h1 : n ≤ j * i := by
        obtain ⟨a, rfl⟩ : ∃ a, i = n - j + 1 + a := ⟨i - (n - j + 1), by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, n = j + b := ⟨n - j, by omega⟩
        obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel_left]
        nlinarith [Nat.zero_le (c * b), Nat.zero_le (c * a), Nat.zero_le a]
      have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      rw [div_le_div_iff₀ hi0 hn', mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hC
    · have hcard : ((Finset.range (n + 1)).filter fun i => n < i + j).card ≤ j := by
        refine (Finset.card_le_card (t := Finset.Ioc (n - j) n) fun i hi => ?_).trans
          (by rw [Nat.card_Ioc]; omega)
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at *
        omega
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans_eq ?_
      ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hj).trans ?_)
  rw [← Finset.mul_sum, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hv.sum_le_tsum _ fun _ _ => by positivity) (by positivity)

/-- `(∑ i ≤ n, 1 / i) ^ 2 - ∑ i + j ≤ n, 1 / (i * j) = ∑ i ≤ n, 1 / i ^ 2`. -/
private theorem corner_harmonic (n : ℕ) : corner (fun i => 1 / (i : ℝ)) (fun i => 1 / (i : ℝ)) n =
    ∑ m ∈ Finset.range (n + 1), 1 / (m : ℝ) ^ 2 := by
  rw [corner_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiag : ∑ p ∈ Finset.antidiagonal (n + 1), 1 / (p.1 : ℝ) * (1 / (p.2 : ℝ)) =
        2 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), 1 / (i : ℝ) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ', Finset.sum_range_succ' _ n]
      have hr := Finset.sum_range_reflect (fun i => 1 / ((i : ℝ) + 1)) n
      have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
          1 / ((i + 1 : ℕ) : ℝ) * (1 / ((n + 1 - (i + 1) : ℕ) : ℝ)) =
            1 / ((n : ℝ) + 1) * (1 / ((i : ℝ) + 1) + 1 / (((n - 1 - i : ℕ) : ℝ) + 1)) := by
        have hi := Finset.mem_range.mp hi
        obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i + 1), by omega⟩
        rw [show i + 1 + k + 1 - (i + 1) = k + 1 by omega, show i + 1 + k - 1 - i = k by omega]
        push_cast
        field_simp
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hr]
      push_cast
      simp
      ring
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ (fun m => 1 / (m : ℝ) ^ 2) (n + 1),
      Finset.sum_range_succ (fun m => ∑ p ∈ Finset.antidiagonal m, 1 / (p.1 : ℝ) * (1 / (p.2 : ℝ)))
        (n + 1), hdiag, ← ih]
    push_cast
    field_simp
    ring

private theorem zeta_tail (hn : 0 < n) :
    |∑ m ∈ Finset.range (n + 1), 1 / (m : ℝ) ^ 2 - Real.pi ^ 2 / 6| ≤ 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz := hasSum_zeta_two
  rw [← hz.tsum_eq, ← hz.summable.sum_add_tsum_nat_add (n + 1), sub_add_cancel_left, abs_neg,
    abs_of_nonneg (tsum_nonneg fun _ => by positivity)]
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun k => ?_
  have (k : ℕ) : ∑ i ∈ Finset.range k, 1 / ((i + (n + 1) : ℕ) : ℝ) ^ 2 ≤
      1 / (n : ℝ) - 1 / (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have : 1 / ((k + (n + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (n + k) - 1 / (n + (k + 1)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at ih this ⊢
      linarith
  exact (this k).trans (sub_le_self _ (by positivity))

/-- Partial sums of the square of the first-moment series, with error `O(1 / n)`. -/
private theorem partialSum_two (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    ∃ K : ℝ, ∀ n : ℕ, 0 < n → |partialSum F (conv F (localOne h) ^ 2) n -
      (partialSum F (conv F (localOne h)) n ^ 2 - Real.pi ^ 2 / 6)| ≤ K / n := by
  let S : ℝ := ∑' m : ℕ, (m : ℝ) ^ 2 * |err F h m|
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have hs := summable_err F hh
  let η (i : ℕ) : ℝ := 1 / i
  let l (i : ℕ) : ℝ := PowerSeries.coeff i (conv F (localOne h)) * (Fintype.card F : ℝ)⁻¹ ^ i
  have hl (i : ℕ) : l i = η i + err F h i := by simp only [l, η, err]; ring
  have hη (i : ℕ) (_ : 0 < i) : |η i| ≤ 1 / i := (abs_of_nonneg (by positivity)).le
  have hl' (i : ℕ) (hi : 0 < i) : |l i| ≤ (1 + S) / i := by
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h1 : (i : ℝ) * |err F h i| ≤ S := by
      refine le_trans ?_ (hs.le_tsum i fun _ _ => by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    rw [hl, add_div]
    refine (abs_add_le _ _).trans (add_le_add (hη i hi) ?_)
    rw [le_div_iff₀ (by linarith), mul_comm]
    exact h1
  refine ⟨1 + 1 * S + (1 + S) * S, fun n hn => ?_⟩
  have hsq : partialSum F (conv F (localOne h) ^ 2) n =
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m, l p.1 * l p.2 := by
    rw [partialSum, pow_two]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  have hsplit : corner l l n = corner η η n + corner η (err F h) n + corner l (err F h) n := by
    rw [corner_comm l (err F h)]
    simp only [corner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hl p.1, hl p.2]
    ring
  have h1 := zeta_tail hn
  have h2 := abs_corner_le zero_le_one hη hs hn
  have h3 := abs_corner_le (by positivity) hl' hs hn
  have h4 := corner_eq l l n
  rw [hsplit, corner_harmonic] at h4
  rw [hsq, show partialSum F (conv F (localOne h)) n = ∑ m ∈ Finset.range (n + 1), l m from rfl,
    add_div, add_div]
  rw [abs_le] at *
  constructor <;> nlinarith

omit [Field F] in
private theorem partialSum_add_sub (a b c : PowerSeries ℝ) (n : ℕ) :
    partialSum F (a - b + c) n = partialSum F a n - partialSum F b n + partialSum F c n := by
  simp only [partialSum, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- Asymptotics of the partial sums carry over to the averages over `h`-free polynomials. -/
private theorem transfer (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) {c : PowerSeries ℝ}
    {Φ r : ℕ → ℝ} {K K' : ℝ} (hK : 0 ≤ K) (h1 : ∀ n, 0 < n → |partialSum F c n - Φ n| ≤ K * r n)
    (h2 : ∀ n, 2 * h ≤ n → |Φ n - Φ (n - h)| ≤ K' * r n)
    (hr : ∀ n, 2 * h ≤ n → r (n - h) ≤ 2 * r n) : ∃ C : ℝ, ∀ n, 2 * h ≤ n →
      |PowerSeries.coeff n (c * gen F h fun _ => True) /
        PowerSeries.coeff n (gen F h fun _ => True) - Φ n| ≤ C * r n := by
  let κ : ℝ := (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) ^ h - Fintype.card F)
  refine ⟨K + |κ| * (3 * K + K'), fun n hn => ?_⟩
  rw [average hh (by omega) c]
  have e1 := h1 n (by omega)
  have e2 := h1 (n - h) (by omega)
  have e3 := h2 n hn
  have e4 := mul_le_mul_of_nonneg_left (hr n hn) hK
  have e5 : |partialSum F c n - partialSum F c (n - h)| ≤ (3 * K + K') * r n := by
    rw [abs_le] at *
    constructor <;> linarith
  calc
    _ = |(partialSum F c n - Φ n) + κ * (partialSum F c n - partialSum F c (n - h))| := by
      congr 1
      ring
    _ ≤ K * r n + |κ| * ((3 * K + K') * r n) := by
      refine (abs_add_le _ _).trans (add_le_add e1 ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left e5 (abs_nonneg _)
    _ = _ := by ring

private theorem moment_eq (F : Type*) [Field F] [Fintype F] (h j n : ℕ) : hFreeMoment F h 1 j n =
    (∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), (omegaMult F 1 f : ℝ) ^ j) /
      PowerSeries.coeff n (gen F h fun _ => True) := by
  rw [hFreeMoment_eq, gen, PowerSeries.coeff_mk]
  simp only [and_true]

private theorem log_shift (hn : 2 * h ≤ n) (hh : 0 < h) :
    0 ≤ Real.log (n - h : ℕ) ∧ Real.log (n - h : ℕ) ≤ Real.log n ∧
      Real.log n - Real.log (n - h : ℕ) ≤ 2 * h / n ∧ 1 / ((n - h : ℕ) : ℝ) ≤ 2 / n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + h := ⟨n - h, by omega⟩
  rw [Nat.add_sub_cancel]
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hhm : (h : ℝ) ≤ m := by exact_mod_cast (by omega : h ≤ m)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  push_cast
  have h4 : 1 / (m : ℝ) ≤ 2 / (m + h) := by
    rw [div_le_div_iff₀ hm (by positivity)]
    linarith
  refine ⟨Real.log_natCast_nonneg m, Real.log_le_log hm (by linarith), ?_, h4⟩
  rw [← Real.log_div (by positivity) hm.ne']
  calc
    _ ≤ ((m : ℝ) + h) / m - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = h * (1 / (m : ℝ)) := by field_simp; ring
    _ ≤ h * (2 / ((m : ℝ) + h)) := by gcongr
    _ = _ := by ring

/-- The first moment, with the error `O(1 / n)`. -/
private theorem mean_bound (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    ∃ C : ℝ, ∀ n, 2 * h ≤ n → |hFreeMoment F h 1 1 n -
      (Real.log n + (functionFieldMertensConstant F - hFreeOmegaOneSum F h))| ≤ C * (1 / n) := by
  obtain ⟨K, hK⟩ := partialSum_one F hh
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 1 one_pos)
  simp only [moment_eq, pow_one, moment_one hh]
  refine transfer F hh (Φ := fun n => Real.log n + _) (r := fun n => 1 / n) (K' := 2 * h) hK0
    (fun n hn => (hK n hn).trans_eq (by ring)) (fun n hn => ?_) fun n hn => ?_
  · obtain ⟨-, hl1, hl2, -⟩ := log_shift hn (by omega)
    rw [add_sub_add_right_eq_sub, abs_of_nonneg (sub_nonneg.mpr hl1)]
    exact hl2.trans_eq (by ring)
  · exact (log_shift hn (by omega)).2.2.2.trans_eq (by ring)

/-- The second moment, with the error `O(log n / n)` and the constants in terms of
`t = log n + B₁ - T_h`. -/
private theorem secondMoment_bound (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    ∃ C : ℝ, ∀ n, 2 * h ≤ n → |hFreeMoment F h 1 2 n -
      ((Real.log n + (functionFieldMertensConstant F - hFreeOmegaOneSum F h)) ^ 2 +
        (Real.log n + (functionFieldMertensConstant F - hFreeOmegaOneSum F h)) -
          Real.pi ^ 2 / 6 - hFreeOmegaOneSqSum F h)| ≤ C * ((1 + Real.log n) / n) := by
  obtain ⟨K₁, h1⟩ := partialSum_one F hh
  obtain ⟨K₂, h2⟩ := partialSum_two F hh
  obtain ⟨K₃, h3⟩ := partialSum_sq F hh
  generalize functionFieldMertensConstant F - hFreeOmegaOneSum F h = B at *
  generalize hFreeOmegaOneSqSum F h = U at *
  have pos {K x : ℝ} {n : ℕ} (hn : 0 < n) (e : |x| ≤ K / n) : 0 ≤ K := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_nonneg_iff.mp ((abs_nonneg x).trans e)).elim And.left
      fun e => absurd e.2 (not_le.mpr hn')
  have p1 := pos one_pos (h1 1 one_pos)
  have p2 := pos one_pos (h2 1 one_pos)
  have p3 := pos one_pos (h3 1 one_pos)
  simp only [moment_eq, moment_two hh]
  refine transfer F hh (Φ := fun n => (Real.log n + B) ^ 2 + (Real.log n + B) - Real.pi ^ 2 / 6 - U)
    (r := fun n => (1 + Real.log n) / n) (K := K₂ + K₃ + K₁ * (K₁ + 2 * |B| + 3))
    (K' := 2 * h * (2 * |B| + 3)) (by positivity) (fun n hn => ?_) (fun n hn => ?_) fun n hn => ?_
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hl := Real.log_natCast_nonneg n
    rw [partialSum_add_sub]
    have e1 := h1 n hn
    have e2 := h2 n hn
    have e3 := h3 n hn
    set T := partialSum F (conv F (localOne h)) n
    set t := Real.log n + B with ht
    have e4 : |T + t + 1| ≤ K₁ + 2 * Real.log n + 2 * |B| + 1 := by
      have := e1.trans (div_le_self p1 hn')
      rw [abs_le] at this ⊢
      constructor <;> linarith [neg_abs_le B, le_abs_self B]
    have e5 : |(T - t) * (T + t + 1)| ≤ K₁ / n * (K₁ + 2 * Real.log n + 2 * |B| + 1) := by
      rw [abs_mul]
      exact mul_le_mul e1 e4 (abs_nonneg _) (by positivity)
    calc
      _ = |(partialSum F (conv F (localOne h) ^ 2) n - (T ^ 2 - Real.pi ^ 2 / 6)) -
          (partialSum F (conv F (localOne h ^ 2)) n - U) + (T - t) * (T + t + 1)| := by
        congr 1
        ring
      _ ≤ K₂ / n + K₃ / n + K₁ / n * (K₁ + 2 * Real.log n + 2 * |B| + 1) :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e2 e3)) e5)
      _ = (K₂ + K₃ + K₁ * (K₁ + 2 * Real.log n + 2 * |B| + 1)) / n := by ring
      _ ≤ (K₂ + K₃ + K₁ * (K₁ + 2 * |B| + 3)) * (1 + Real.log n) / n := by
        gcongr
        have := abs_nonneg B
        nlinarith [mul_nonneg p2 hl, mul_nonneg p3 hl, mul_nonneg p1 hl,
          mul_nonneg (mul_nonneg p1 p1) hl, mul_nonneg (mul_nonneg p1 this) hl]
      _ = _ := by ring
  · obtain ⟨hl0, hl1, hl2, -⟩ := log_shift hn (by omega)
    have hl := Real.log_natCast_nonneg n
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    set s := Real.log (n - h : ℕ)
    calc
      _ = |(Real.log n - s) * (Real.log n + s + 2 * B + 1)| := by congr 1; ring
      _ ≤ 2 * h / n * (2 * Real.log n + 2 * |B| + 1) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl1)]
        refine mul_le_mul hl2 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]
        constructor <;> linarith [neg_abs_le B, le_abs_self B]
      _ ≤ 2 * h / n * ((2 * |B| + 3) * (1 + Real.log n)) := by
        gcongr
        nlinarith [mul_nonneg (abs_nonneg B) hl]
      _ = _ := by ring
  · obtain ⟨hl0, hl1, -, hl3⟩ := log_shift hn (by omega)
    calc
      _ = (1 + Real.log (n - h : ℕ)) * (1 / ((n - h : ℕ) : ℝ)) := by ring
      _ ≤ (1 + Real.log n) * (2 / n) := by gcongr
      _ = _ := by ring

/-- The variance, with the error `O(log n / n)`. -/
private theorem variance_bound (F : Type*) [Field F] [Fintype F] (hh : 2 ≤ h) :
    ∃ C : ℝ, ∀ n, 2 * h ≤ n → |hFreeMoment F h 1 2 n - hFreeMoment F h 1 1 n ^ 2 -
      (Real.log n + (functionFieldMertensConstant F - Real.pi ^ 2 / 6 - hFreeOmegaOneSqSum F h -
        hFreeOmegaOneSum F h))| ≤ C * ((1 + Real.log n) / n) := by
  obtain ⟨C₁, h1⟩ := mean_bound F hh
  obtain ⟨C₂, h2⟩ := secondMoment_bound F hh
  generalize functionFieldMertensConstant F = B at *
  generalize hFreeOmegaOneSum F h = T at *
  generalize hFreeOmegaOneSqSum F h = U at *
  refine ⟨C₂ + |C₁| * (|C₁| + 2 * |B - T| + 2), fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl := Real.log_natCast_nonneg n
  have e1 := h1 n hn
  have e2 := h2 n hn
  set m := hFreeMoment F h 1 1 n
  set t := Real.log n + (B - T)
  have e3 : |m - t| ≤ |C₁| / n := e1.trans (by rw [mul_one_div]; gcongr; exact le_abs_self _)
  have e4 : |m + t| ≤ |C₁| + 2 * Real.log n + 2 * |B - T| := by
    have := e3.trans (div_le_self (abs_nonneg _) hn')
    rw [abs_le] at this ⊢
    constructor <;> linarith [neg_abs_le (B - T), le_abs_self (B - T)]
  calc
    _ = |(hFreeMoment F h 1 2 n - (t ^ 2 + t - Real.pi ^ 2 / 6 - U)) - (m - t) * (m + t)| := by
      congr 1
      simp only [t]
      ring
    _ ≤ C₂ * ((1 + Real.log n) / n) + |C₁| / n * (|C₁| + 2 * Real.log n + 2 * |B - T|) := by
      refine (abs_sub _ _).trans (add_le_add e2 ?_)
      rw [abs_mul]
      exact mul_le_mul e3 e4 (abs_nonneg _) (by positivity)
    _ = (C₂ * (1 + Real.log n) + |C₁| * (|C₁| + 2 * Real.log n + 2 * |B - T|)) / n := by ring
    _ ≤ (C₂ + |C₁| * (|C₁| + 2 * |B - T| + 2)) * (1 + Real.log n) / n := by
      gcongr
      nlinarith [mul_nonneg (abs_nonneg C₁) hl, mul_nonneg (mul_nonneg (abs_nonneg C₁)
        (abs_nonneg C₁)) hl, mul_nonneg (mul_nonneg (abs_nonneg C₁) (abs_nonneg (B - T))) hl,
        abs_nonneg C₁]
    _ = _ := by ring

/-- An error `O(log n / n)` is `O(n ^ (ε - 1))`. -/
private theorem isBigO_rpow {g : ℕ → ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hC : ∀ n, 2 * h ≤ n → |g n| ≤ C * ((1 + Real.log n) / n)) :
    g =O[atTop] fun n : ℕ => (n : ℝ) ^ (ε - 1) := by
  refine Asymptotics.IsBigO.of_bound (|C| * (1 + 1 / ε)) ?_
  filter_upwards [eventually_ge_atTop (2 * h), eventually_gt_atTop 0] with n hn hn0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hl := Real.log_natCast_nonneg n
  calc
    _ ≤ |C| * ((1 + 1 / ε) * (n : ℝ) ^ ε / n) := by
      refine (hC n hn).trans (mul_le_mul (le_abs_self C) (div_le_div_of_nonneg_right ?_
        (by positivity)) (by positivity) (abs_nonneg _))
      have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ n) hε
      have h2 := Real.one_le_rpow hn' hε.le
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      exact add_le_add h2 h1
    _ = _ := by
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub_one (by positivity)]
      ring

end HFreeOmegaOne

open HFreeOmegaOne

/-- **Mean of $\omega_1$ over $h$-free polynomials.** Let $F$ be a finite field with $q$ elements
and let $h \ge 2$. Let $\omega_1(f)$ be the number of monic irreducible $P$ dividing $f$ exactly
once, write $|P| = q^{\deg P}$, and let $B_1 = \gamma + \sum_P (\log(1 - 1/|P|) + 1/|P|)$ be the
function field Mertens constant, with $\gamma$ the Euler–Mascheroni constant, and let
$T_h = \sum_P (|P|^{h-1} - 1)/(|P|(|P|^h - 1))$, both sums over monic irreducible $P$. Then the
mean of $\omega_1$ over the $h$-free monic polynomials of degree $n$ over $F$ is
$\log n + B_1 - T_h + O(1/n)$ as $n \to \infty$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 1, Equation (4) (`integers-2025-A9-thm-1`). -/
public theorem omegaOne_hFree_mean_asymptotic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h : ℕ) (hh : 2 ≤ h) :
    (fun n : ℕ => hFreeMoment F h 1 1 n -
        (Real.log n + (functionFieldMertensConstant F - hFreeOmegaOneSum F h)))
      =O[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  obtain rfl : ‹DecidableEq F› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨C, hC⟩ := mean_bound F hh
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 * h)] with n hn
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
  exact hC n hn

/-- **Second moment of $\omega_1$ over $h$-free polynomials.** Let $F$ be a finite field with $q$
elements, let $h \ge 2$ and let $\varepsilon > 0$. Let $\omega_1(f)$ be the number of monic
irreducible $P$ dividing $f$ exactly once, write $S_h \cap M_n$ for the set of $h$-free monic
polynomials of degree $n$ over $F$ and $|P| = q^{\deg P}$, and let
$B_1 = \gamma + \sum_P (\log(1 - 1/|P|) + 1/|P|)$ be the function field Mertens constant, with
$\gamma$ the Euler–Mascheroni constant, $T_h = \sum_P (|P|^{h-1} - 1)/(|P|(|P|^h - 1))$ and
$U_h = \sum_P (|P|^{h-2}(|P| - 1)/(|P|^h - 1))^2$, all sums over monic irreducible $P$. Then the
mean of $\omega_1^2$ over $S_h \cap M_n$ is $\log^2 n + C_2 \log n + C_3 + O(n^{\varepsilon - 1})$
as $n \to \infty$, where $C_2 = 2(B_1 - T_h) + 1$ and
$C_3 = B_1^2 + B_1 - \pi^2/6 - U_h + T_h^2 - (2B_1 + 1) T_h$.

The printed error $O_\varepsilon(q^n/n^{1-\varepsilon})$ is the error of the unnormalized sum in
the paper's proof; divided by $|S_h \cap M_n| = q^n/\zeta_q(h)$ for $n \ge h$, where
$\zeta_q(h) = (1 - q^{1-h})^{-1}$, it is $O_\varepsilon(n^{\varepsilon-1})$, the order that the
paper's remark (an extra factor $n^\varepsilon$ over the first moment's $O(1/n)$) and its
variance formula state.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 1, Equation (5) (`integers-2025-A9-thm-1`). -/
public theorem omegaOne_hFree_secondMoment_asymptotic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h : ℕ) (hh : 2 ≤ h) (ε : ℝ)
    (hε : 0 < ε) :
    (fun n : ℕ => hFreeMoment F h 1 2 n -
        (Real.log n ^ 2 +
          (2 * (functionFieldMertensConstant F - hFreeOmegaOneSum F h) + 1) * Real.log n +
          (functionFieldMertensConstant F ^ 2 + functionFieldMertensConstant F - Real.pi ^ 2 / 6 -
            hFreeOmegaOneSqSum F h + hFreeOmegaOneSum F h ^ 2 -
            (2 * functionFieldMertensConstant F + 1) * hFreeOmegaOneSum F h)))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (ε - 1)) := by
  obtain rfl : ‹DecidableEq F› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨C, hC⟩ := secondMoment_bound F hh
  refine isBigO_rpow (h := h) (C := C) hε fun n hn => ?_
  convert hC n hn using 2
  ring

/-- **Variance of $\omega_1$ over $h$-free polynomials.** Let $F$ be a finite field with $q$
elements, let $h \ge 2$ and let $\varepsilon > 0$. Let $\omega_1(f)$ be the number of monic
irreducible $P$ dividing $f$ exactly once, write $|P| = q^{\deg P}$, and let
$B_1 = \gamma + \sum_P (\log(1 - 1/|P|) + 1/|P|)$ be the function field Mertens constant, with
$\gamma$ the Euler–Mascheroni constant, $T_h = \sum_P (|P|^{h-1} - 1)/(|P|(|P|^h - 1))$ and
$U_h = \sum_P (|P|^{h-2}(|P| - 1)/(|P|^h - 1))^2$, all sums over monic irreducible $P$. Then the
variance of $\omega_1$ over the $h$-free monic polynomials of degree $n$ over $F$, that is, the
mean of $\omega_1^2$ minus the square of the mean of $\omega_1$, is
$\log n + B_1 - \pi^2/6 - U_h - T_h + O(n^{\varepsilon - 1})$ as $n \to \infty$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 1 (`integers-2025-A9-thm-1`). -/
public theorem omegaOne_hFree_variance_asymptotic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h : ℕ) (hh : 2 ≤ h) (ε : ℝ)
    (hε : 0 < ε) :
    (fun n : ℕ => hFreeMoment F h 1 2 n - hFreeMoment F h 1 1 n ^ 2 -
        (Real.log n + (functionFieldMertensConstant F - Real.pi ^ 2 / 6 -
          hFreeOmegaOneSqSum F h - hFreeOmegaOneSum F h)))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (ε - 1)) := by
  obtain rfl : ‹DecidableEq F› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨C, hC⟩ := variance_bound F hh
  exact isBigO_rpow hε hC

end MetaMathlibExt
