/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardTaoSieveWeights
import MathlibExt.NumberTheory.MaynardSieve.TotientSums
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Maynard's sieve weights with a fixed modulus

For a tuple `h` of `k` shifts, a modulus `W`, a residue `v₀`, a truncation level `R` and a profile
`F`, this module defines the coefficients `λ_d` and the weights `w_n` of Maynard's sieve with a
modulus `W` that does not depend on `N`, bounds their size, and expands the sum
`S₁ = ∑_{N ≤ n < 2N} w_n`.

## Main definitions

* `lamCoeff`, `sieveWeight`: the coefficients `λ_d` and the weights `w_n`; by
  `maynardTaoWeightPair_eq` they are those of `maynardTaoWeightPair`, for its modulus.
* `mainTermOne`: the main term `∑'_{d, e} λ_d λ_e / ∏ [dᵢ, eᵢ]` of `S₁`.

## Main results

* `abs_sum_sieveWeight_sub_le`: `S₁` is within `(∑_d |λ_d|)²` of `N/W` times its main term.
* `eventually_sum_abs_lamCoeff_sq_mul_log_pow_le`: `(∑_d |λ_d|)²` is negligible against `N`, by any
  power of `log N`, for `R = N^e` with `e < 1/2`.
* `sieveWeight_le`: a pointwise bound for `w_n` by divisor functions.

## References

* [J. Maynard, *Small gaps between primes* (arXiv version 3, Section 2, (2.4); Section 4, (4.1)
  and Proposition 4.1; Section 5, second paragraph)][maynard2013small].
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology WantedExt.NumberTheory.MaynardTaoSieveWeights

/-- The box `[1, M]^k` of `k`-tuples of natural numbers. For `M = ⌊R⌋` it is `boundedTuples k R`. -/
def tupleBox (k M : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Finset.Icc 1 M

/-- A `k`-tuple `r` is a sieve tuple for `W` if `∏ rᵢ` is squarefree and coprime to `W`. -/
def IsSieveTuple (W : ℕ) {k : ℕ} (r : Fin k → ℕ) : Prop :=
  Squarefree (∏ i, r i) ∧ Nat.Coprime (∏ i, r i) W

instance instDecidablePredIsSieveTuple (W : ℕ) {k : ℕ} :
    DecidablePred (IsSieveTuple (k := k) W) := fun r =>
  inferInstanceAs (Decidable (Squarefree (∏ i, r i) ∧ Nat.Coprime (∏ i, r i) W))

/-- The coefficients `y_r = F(log r₁ / log R, …, log r_k / log R)` on the sieve tuples `r` for `W`,
and `0` elsewhere. -/
noncomputable def yCoeff (W : ℕ) {k : ℕ} (F : (Fin k → ℝ) → ℝ) (R : ℝ) (r : Fin k → ℕ) : ℝ :=
  if IsSieveTuple W r then F (fun i => Real.log (r i) / Real.log R) else 0

/-- The coefficients `λ_d = (∏ μ(dᵢ) dᵢ) ∑_{d ∣ r} y_r / ∏ φ(rᵢ)` of Maynard's sieve on the sieve
tuples `d` for `W`, and `0` elsewhere. Here `r` runs over the tuples with `1 ≤ rᵢ ≤ R` and `dᵢ ∣ rᵢ`
for every `i`, and `y_r = yCoeff W F R r`.

Source: introduced here, for the weights of [J. Maynard, *Small gaps between primes* (arXiv version
3, Section 2, (2.4); Section 4, (4.1) and Proposition 4.1; Section 5, second
paragraph)][maynard2013small] with a modulus that does not depend on `N`. -/
noncomputable def lamCoeff (W : ℕ) {k : ℕ} (F : (Fin k → ℝ) → ℝ) (R : ℝ)
    (d : Fin k → ℕ) : ℝ :=
  if IsSieveTuple W d then
    (∏ i, ((ArithmeticFunction.moebius (d i) : ℝ) * d i)) *
      ∑ r ∈ tupleBox k ⌊R⌋₊,
        if ∀ i, d i ∣ r i then yCoeff W F R r / ∏ i, (Nat.totient (r i) : ℝ) else 0
  else 0

/-- Maynard's sieve weight with the fixed modulus `W`: `w_n = (∑_d λ_d)²` for `n ≡ v₀ (mod W)`, and
`w_n = 0` elsewhere. Here `d` runs over the tuples with `1 ≤ dᵢ ≤ R` and `dᵢ ∣ n + hᵢ` for every
`i`, and `λ_d = lamCoeff W F R d`.

Source: introduced here, for the weights of [J. Maynard, *Small gaps between primes* (arXiv version
3, Section 2, (2.4); Section 4, (4.1) and Proposition 4.1; Section 5, second
paragraph)][maynard2013small] with a modulus that does not depend on `N`. -/
noncomputable def sieveWeight (W v₀ : ℕ) {k : ℕ} (h : Fin k → ℕ) (F : (Fin k → ℝ) → ℝ)
    (R : ℝ) (n : ℕ) : ℝ :=
  if n ≡ v₀ [MOD W] then
    (∑ d ∈ tupleBox k ⌊R⌋₊, if ∀ i, d i ∣ n + h i then lamCoeff W F R d else 0) ^ 2
  else 0

/-- The normalisation `(N / W) (φ(W)/W · log R)^k` of the sums of the sieve weights over `[N, 2N)`.
-/
noncomputable def sieveNorm (W k : ℕ) (R : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) / W * ((Nat.totient W : ℝ) / W * Real.log R) ^ k

theorem sieveWeight_nonneg (W v₀ : ℕ) {k : ℕ} (h : Fin k → ℕ) (F : (Fin k → ℝ) → ℝ) (R : ℝ)
    (n : ℕ) : 0 ≤ sieveWeight W v₀ h F R n := by
  unfold sieveWeight
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The entries `dᵢ` and `eⱼ` are coprime whenever `i ≠ j`. -/
def CrossCoprime {k : ℕ} (d e : Fin k → ℕ) : Prop :=
  ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)

instance instDecidableCrossCoprime {k : ℕ} (d e : Fin k → ℕ) : Decidable (CrossCoprime d e) :=
  inferInstanceAs (Decidable (∀ i j, i ≠ j → Nat.Coprime (d i) (e j)))

theorem IsSieveTuple.ne_zero {W k : ℕ} {d : Fin k → ℕ} (hd : IsSieveTuple W d) (i : Fin k) :
    d i ≠ 0 := fun h0 => hd.1.ne_zero (Finset.prod_eq_zero (Finset.mem_univ i) h0)

theorem IsSieveTuple.coprime {W k : ℕ} {d : Fin k → ℕ} (hd : IsSieveTuple W d) {i j : Fin k}
    (hij : i ≠ j) : Nat.Coprime (d i) (d j) := by
  apply Nat.coprime_of_squarefree_mul
  refine hd.1.squarefree_of_dvd ?_
  rw [← Finset.prod_pair hij]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

theorem IsSieveTuple.coprime_W {W k : ℕ} {d : Fin k → ℕ} (hd : IsSieveTuple W d) (i : Fin k) :
    Nat.Coprime (d i) W :=
  Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) hd.2

theorem IsSieveTuple.squarefree {W k : ℕ} {d : Fin k → ℕ} (hd : IsSieveTuple W d) (i : Fin k) :
    Squarefree (d i) := hd.1.squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i))

theorem IsSieveTuple.of_dvd {W k : ℕ} {d r : Fin k → ℕ} (hr : IsSieveTuple W r)
    (h : ∀ i, d i ∣ r i) : IsSieveTuple W d := by
  have hdvd : ∏ i, d i ∣ ∏ i, r i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h i
  exact ⟨hr.1.squarefree_of_dvd hdvd, Nat.Coprime.coprime_dvd_left hdvd hr.2⟩

/- Removing the coordinate `m`, with entry `b`, from a sieve tuple. -/
theorem IsSieveTuple.of_insertNth {W n : ℕ} {m : Fin (n + 1)} {b : ℕ} {v : Fin n → ℕ}
    (h : IsSieveTuple W (Fin.insertNth m b v : Fin (n + 1) → ℕ)) :
    IsSieveTuple W v ∧ Squarefree b ∧ Nat.Coprime b W ∧ Nat.Coprime b (∏ j, v j) := by
  have hprod : ∏ i, (Fin.insertNth m b v : Fin (n + 1) → ℕ) i = b * ∏ j, v j := by
    rw [Fin.prod_univ_succAbove _ m]
    simp
  unfold IsSieveTuple at h ⊢
  rw [hprod] at h
  exact ⟨⟨h.1.of_mul_right, Nat.Coprime.coprime_mul_left h.2⟩, h.1.of_mul_left,
    Nat.Coprime.coprime_mul_right h.2, Nat.coprime_of_squarefree_mul h.1⟩

/- Adding a coordinate `m`, with entry `b`, to a sieve tuple. -/
theorem IsSieveTuple.insertNth {W n : ℕ} (m : Fin (n + 1)) {b : ℕ} {v : Fin n → ℕ}
    (hv : IsSieveTuple W v) (hb : Squarefree b) (hbW : Nat.Coprime b W)
    (hbv : Nat.Coprime b (∏ j, v j)) :
    IsSieveTuple W (Fin.insertNth m b v : Fin (n + 1) → ℕ) := by
  have hprod : ∏ i, (Fin.insertNth m b v : Fin (n + 1) → ℕ) i = b * ∏ j, v j := by
    rw [Fin.prod_univ_succAbove _ m]
    simp
  unfold IsSieveTuple
  rw [hprod]
  exact ⟨(Nat.squarefree_mul hbv).mpr ⟨hb, hv.1⟩, Nat.coprime_mul_iff_left.mpr ⟨hbW, hv.2⟩⟩

theorem isSieveTuple_of_lamCoeff_ne_zero {W k : ℕ} {F : (Fin k → ℝ) → ℝ} {R : ℝ}
    {d : Fin k → ℕ} (hd : lamCoeff W F R d ≠ 0) : IsSieveTuple W d := by
  unfold lamCoeff at hd
  by_contra h
  exact hd (ite_eq_right h)

theorem isSieveTuple_of_yCoeff_ne_zero {W k : ℕ} {F : (Fin k → ℝ) → ℝ} {R : ℝ}
    {r : Fin k → ℕ} (hr : yCoeff W F R r ≠ 0) : IsSieveTuple W r := by
  unfold yCoeff at hr
  by_contra h
  exact hr (ite_eq_right h)

theorem abs_yCoeff_le {W k : ℕ} {F : (Fin k → ℝ) → ℝ} {B : ℝ} (hB : ∀ x, |F x| ≤ B) (R : ℝ)
    (r : Fin k → ℕ) : |yCoeff W F R r| ≤ B := by
  unfold yCoeff
  split_ifs
  · exact hB _
  · rw [abs_zero]; exact le_trans (abs_nonneg _) (hB 0)

/-- **The weights of `maynardTaoWeightPair`.** The pair `(λ, w)` of
`maynardTaoWeightPair k h N v₀ R F` is `(lamCoeff W F R, sieveWeight W v₀ h F R)` for
`W = wTrickModulus N`, the product of the primes up to `⌊log log log N⌋`. -/
theorem maynardTaoWeightPair_eq (k : ℕ) (h : Fin k → ℕ) (N v₀ : ℕ) (R : ℝ)
    (F : (Fin k → ℝ) → ℝ) :
    maynardTaoWeightPair k h N v₀ R F =
      (lamCoeff (wTrickModulus N) F R, sieveWeight (wTrickModulus N) v₀ h F R) := by
  have hcoeff : ∀ d,
      (maynardTaoWeightPair k h N v₀ R F).1 d = lamCoeff (wTrickModulus N) F R d := by
    intro d
    simp only [maynardTaoWeightPair, lamCoeff]
    have hiff : ((∀ i, 0 < d i) ∧ Squarefree (∏ i, d i) ∧
        Nat.Coprime (∏ i, d i) (wTrickModulus N)) ↔ IsSieveTuple (wTrickModulus N) d :=
      ⟨fun h => h.2, fun h => ⟨fun i => Nat.pos_of_ne_zero (h.ne_zero i), h⟩⟩
    simp only [hiff]
    split_ifs
    · rw [Finset.prod_mul_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hdr : ∀ i, d i ∣ r i
      · by_cases hr : Nat.Coprime (∏ i, r i) (wTrickModulus N)
        · rw [ite_eq_left ⟨hdr, hr⟩, ite_eq_left hdr]
          unfold yCoeff
          by_cases hsq : Squarefree (∏ i, r i)
          · have hμ : ((ArithmeticFunction.moebius (∏ i, r i) : ℤ) : ℝ) ^ 2 = 1 := by
              exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
            rw [ite_eq_left (show IsSieveTuple _ r from ⟨hsq, hr⟩), hμ]
            ring
          · rw [ite_eq_right (fun h' : IsSieveTuple _ r => hsq h'.1),
              ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
            simp
        · rw [ite_eq_right (fun h' => hr h'.2), ite_eq_left hdr]
          unfold yCoeff
          rw [ite_eq_right (fun h' : IsSieveTuple _ r => hr h'.2), zero_div]
      · rw [ite_eq_right (fun h' => hdr h'.1), ite_eq_right hdr]
    · rfl
  refine Prod.ext (funext hcoeff) (funext fun n => ?_)
  change (if Nat.ModEq (wTrickModulus N) n v₀ then
    (∑ d ∈ boundedTuples k R, if ∀ i, d i ∣ n + h i then
      (maynardTaoWeightPair k h N v₀ R F).1 d else 0) ^ 2 else 0) = _
  simp only [hcoeff]
  rfl

/- A sum over a box, split along the coordinate `m`. -/
theorem sum_tupleBox_succ {k : ℕ} (m : Fin (k + 1)) (M : ℕ) (f : (Fin (k + 1) → ℕ) → ℝ) :
    ∑ u ∈ tupleBox (k + 1) M, f u =
      ∑ v ∈ tupleBox k M, ∑ n ∈ Finset.Icc 1 M, f (Fin.insertNth m n v) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun u => (Fin.removeNth m u, u m)) (fun p => Fin.insertNth m p.2 p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    have hu' := Fintype.mem_piFinset.mp hu
    exact Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => hu' (m.succAbove i), hu' m⟩
  · rintro ⟨v, n⟩ hp
    rw [Finset.mem_product] at hp
    refine Fintype.mem_piFinset.mpr fun i => ?_
    refine Fin.succAboveCases m ?_ (fun j => ?_) i
    · simpa using hp.2
    · simpa using (Fintype.mem_piFinset.mp hp.1) j
  · intro u _
    simp
  · rintro ⟨v, n⟩ _
    simp
  · intro u _
    simp

theorem sum_tupleBox_prod (k M : ℕ) (a : ℕ → ℝ) :
    ∑ u ∈ tupleBox k M, ∏ i, a (u i) = (∑ n ∈ Finset.Icc 1 M, a n) ^ k := by
  rw [tupleBox, ← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/- If `|F| ≤ B`, then `|λ_d| ≤ B (∑_{n ≤ R} 1/φ(n))^k`. -/
theorem abs_lamCoeff_le {k : ℕ} (W : ℕ) (F : (Fin k → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) (R : ℝ) (d : Fin k → ℕ) :
    |lamCoeff W F R d| ≤ B * (∑ n ∈ Finset.Icc 1 ⌊R⌋₊, (1 : ℝ) / Nat.totient n) ^ k := by
  classical
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set M := ⌊R⌋₊ with hM
  unfold lamCoeff
  split_ifs with hd
  swap
  · simp only [abs_zero]; positivity
  set Sx : Fin k → Finset ℕ := fun i => (Finset.Icc 1 M).filter (fun r => d i ∣ r ∧ Squarefree r)
    with hSx
  have hterm : ∀ r ∈ tupleBox k M, |if ∀ i, d i ∣ r i then yCoeff W F R r /
      ∏ i, (Nat.totient (r i) : ℝ) else 0| ≤
      B * (if r ∈ Fintype.piFinset Sx then ∏ i, (1 : ℝ) / Nat.totient (r i) else 0) := by
    intro r hr
    by_cases hdr : ∀ i, d i ∣ r i
    · rw [ite_eq_left hdr]
      unfold yCoeff
      split_ifs with hrs hmem
      · have hpos : (0 : ℝ) < ∏ i, (Nat.totient (r i) : ℝ) := Finset.prod_pos fun i _ => by
          have : 0 < r i := by
            have := (Fintype.mem_piFinset.mp hr) i
            rw [Finset.mem_Icc] at this; omega
          exact_mod_cast Nat.totient_pos.mpr this
        rw [abs_div, abs_of_pos hpos, Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
        exact div_le_div_of_nonneg_right (hB _) hpos.le
      · exfalso
        apply hmem
        refine Fintype.mem_piFinset.mpr fun i => ?_
        rw [hSx, Finset.mem_filter]
        exact ⟨(Fintype.mem_piFinset.mp hr) i, hdr i, hrs.squarefree i⟩
      · simp only [zero_div, abs_zero]
        exact mul_nonneg hB0 (by positivity)
      · simp
    · rw [ite_eq_right hdr, abs_zero]
      split_ifs <;> [exact mul_nonneg hB0 (by positivity); simp]
  have hsub : Fintype.piFinset Sx ⊆ tupleBox k M := by
    intro r hr
    exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp
      ((Fintype.mem_piFinset.mp hr) i)).1
  calc |(∏ i, ((ArithmeticFunction.moebius (d i) : ℝ) * d i)) *
        ∑ r ∈ tupleBox k M, if ∀ i, d i ∣ r i then yCoeff W F R r /
          ∏ i, (Nat.totient (r i) : ℝ) else 0|
      ≤ (∏ i, (d i : ℝ)) * ∑ r ∈ tupleBox k M, B *
          (if r ∈ Fintype.piFinset Sx then ∏ i, (1 : ℝ) / Nat.totient (r i) else 0) := by
        rw [abs_mul]
        gcongr
        · rw [Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
          rw [abs_mul, Nat.abs_cast]
          have : |(ArithmeticFunction.moebius (d i) : ℝ)| ≤ 1 := by
            have := ArithmeticFunction.abs_moebius_le_one (n := d i)
            exact_mod_cast this
          calc |(ArithmeticFunction.moebius (d i) : ℝ)| * (d i : ℝ) ≤ 1 * d i := by gcongr
            _ = d i := one_mul _
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = B * ∏ i, ((d i : ℝ) * ∑ r ∈ Sx i, (1 : ℝ) / Nat.totient r) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hsub, Finset.prod_mul_distrib,
          Finset.prod_univ_sum (t := Sx) (f := fun _ r => (1 : ℝ) / Nat.totient r)]
        ring
    _ ≤ B * ∏ _i : Fin k, ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / Nat.totient n := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_) hB0
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => by positivity)
        · exact mul_sum_dvd_inv_totient_le (hd.squarefree i)
    _ = B * (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / Nat.totient n) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/- If `F(t) = 0` unless `∑ tᵢ < 1`, and `R > 1`, then `λ_d` vanishes unless `∏ dᵢ < R`. -/
theorem prod_lt_of_lamCoeff_ne_zero {k : ℕ} {W : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hsupp : ∀ x, F x ≠ 0 → ∑ i, x i < 1) {R : ℝ} (hR : 1 < R) {d : Fin k → ℕ}
    (hd : lamCoeff W F R d ≠ 0) : ((∏ i, d i : ℕ) : ℝ) < R := by
  classical
  unfold lamCoeff at hd
  split_ifs at hd with hds
  · have hsum := right_ne_zero_of_mul hd
    obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    by_cases hdr : ∀ i, d i ∣ r i
    · rw [ite_eq_left hdr] at hrne
      have hy : yCoeff W F R r ≠ 0 := fun h => hrne (by rw [h, zero_div])
      unfold yCoeff at hy
      by_cases hrs : IsSieveTuple W r
      swap
      · simp [hrs] at hy
      rw [ite_eq_left hrs] at hy
      have hlt := hsupp _ hy
      have hr0 : ∀ i, 0 < r i := fun i => by
        have := (Fintype.mem_piFinset.mp hr) i
        rw [Finset.mem_Icc] at this; omega
      have hlogR : 0 < Real.log R := Real.log_pos hR
      have hsumlog : ∑ i, Real.log (r i) < Real.log R := by
        rw [← Finset.sum_div, div_lt_one hlogR] at hlt
        exact hlt
      have hprodr : ((∏ i, r i : ℕ) : ℝ) < R := by
        have hpos : (0 : ℝ) < ((∏ i, r i : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos fun i _ => hr0 i
        rw [← Real.log_lt_log_iff hpos (by linarith)]
        push_cast
        rw [Real.log_prod (fun i _ => by exact_mod_cast (hr0 i).ne')]
        exact hsumlog
      have hle : (∏ i, d i) ≤ ∏ i, r i := Finset.prod_le_prod fun i _ =>
        Nat.le_of_dvd (hr0 i) (hdr i)
      calc ((∏ i, d i : ℕ) : ℝ) ≤ ((∏ i, r i : ℕ) : ℝ) := by exact_mod_cast hle
        _ < R := hprodr
    · rw [ite_eq_right hdr] at hrne
      exact absurd rfl hrne
  · exact absurd rfl hd

/-- **Size of the coefficients `λ_d`.** If `|F| ≤ B` and `F(t) = 0` unless `∑ tᵢ < 1`, there is `C`
such that `∑_d |λ_d| ≤ C R (log R)^{2k}` for all `R ≥ 2`, where `λ_d = lamCoeff W F R d` and `d`
runs over the tuples with `1 ≤ dᵢ ≤ R`. -/
private theorem exists_sum_abs_lamCoeff_le {k : ℕ} (W : ℕ) (F : (Fin k → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) (hsupp : ∀ x, F x ≠ 0 → ∑ i, x i < 1) :
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R →
      ∑ d ∈ tupleBox k ⌊R⌋₊, |lamCoeff W F R d| ≤ C * R * Real.log R ^ (2 * k) := by
  classical
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set K : ℝ := 1 + 1 / Real.log 2 with hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B * Real.exp 2 ^ k * K ^ (2 * k), fun R hR => ?_⟩
  set M := ⌊R⌋₊ with hM
  have hR1 : (1 : ℝ) < R := by linarith
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlogR0 : 0 < Real.log R := by linarith
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hMR : (M : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hlogM : Real.log M ≤ Real.log R := Real.log_le_log (by exact_mod_cast hM1) hMR
  set S := ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / Nat.totient n with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  have hSle : S ≤ Real.exp 2 * (1 + Real.log R) := by
    have := sum_inv_totient_le M
    have : Real.exp 2 * (1 + Real.log M) ≤ Real.exp 2 * (1 + Real.log R) := by gcongr
    linarith
  have hpt : ∀ d ∈ tupleBox k M, |lamCoeff W F R d| ≤
      B * S ^ k * (R * ∏ i, (1 : ℝ) / d i) := by
    intro d hd
    have hd0 : ∀ i, 0 < d i := fun i => by
      have := (Fintype.mem_piFinset.mp hd) i
      rw [Finset.mem_Icc] at this; omega
    have hprodpos : (0 : ℝ) < ∏ i, (d i : ℝ) := Finset.prod_pos fun i _ => by
      exact_mod_cast hd0 i
    have hrat : R * ∏ i, (1 : ℝ) / d i = R / ∏ i, (d i : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
    by_cases hz : lamCoeff W F R d = 0
    · rw [hz, abs_zero, hrat]; positivity
    · have hlt := prod_lt_of_lamCoeff_ne_zero hsupp hR1 hz
      push_cast at hlt
      have h1 : 1 ≤ R / ∏ i, (d i : ℝ) := by
        rw [le_div_iff₀ hprodpos]; linarith
      rw [hrat]
      calc |lamCoeff W F R d| ≤ B * S ^ k := abs_lamCoeff_le W F hB R d
        _ = B * S ^ k * 1 := (mul_one _).symm
        _ ≤ B * S ^ k * (R / ∏ i, (d i : ℝ)) := by gcongr
  have hH : ∑ d ∈ tupleBox k M, ∏ i, (1 : ℝ) / d i ≤ (1 + Real.log R) ^ k := by
    rw [tupleBox, ← Finset.prod_univ_sum (t := fun _ => Finset.Icc 1 M)
      (f := fun _ n => (1 : ℝ) / n), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / n ≤ 1 + Real.log M := by
      simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log M
    have h2 : 0 ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / n := Finset.sum_nonneg fun n _ => by positivity
    exact pow_le_pow_left₀ h2 (by linarith) k
  have hlogK : 1 + Real.log R ≤ K * Real.log R := by
    have h1 : 1 ≤ Real.log R / Real.log 2 := by rw [le_div_iff₀ hlog2]; linarith
    have h2 : K * Real.log R = Real.log R + Real.log R / Real.log 2 := by
      rw [hK]; field_simp
    linarith
  calc ∑ d ∈ tupleBox k M, |lamCoeff W F R d|
      ≤ ∑ d ∈ tupleBox k M, B * S ^ k * (R * ∏ i, (1 : ℝ) / d i) := Finset.sum_le_sum hpt
    _ = B * S ^ k * R * ∑ d ∈ tupleBox k M, ∏ i, (1 : ℝ) / d i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ ≤ B * (Real.exp 2 * (1 + Real.log R)) ^ k * R * (1 + Real.log R) ^ k := by
        gcongr
    _ = B * Real.exp 2 ^ k * R * (1 + Real.log R) ^ (2 * k) := by
        rw [mul_pow, two_mul, pow_add]; ring
    _ ≤ B * Real.exp 2 ^ k * R * (K * Real.log R) ^ (2 * k) := by
        gcongr
    _ = B * Real.exp 2 ^ k * K ^ (2 * k) * R * Real.log R ^ (2 * k) := by ring_nf

/-- **The squared sum of the `|λ_d|` is negligible.** Let `|F| ≤ B`, let `F(t) = 0` unless
`∑ tᵢ < 1`, and let `R = N^e` with `0 < e < 1/2`. For every natural number `j` and every `ε > 0`,
`(∑_d |λ_d|)² (log N)^j ≤ ε N` for all large `N`, where `λ_d = lamCoeff W F R d` and `d` runs over
the tuples with `1 ≤ dᵢ ≤ R`. -/
theorem eventually_sum_abs_lamCoeff_sq_mul_log_pow_le {k : ℕ} (W : ℕ) (F : (Fin k → ℝ) → ℝ)
    {B : ℝ} (hB : ∀ x, |F x| ≤ B) (hsupp : ∀ x, F x ≠ 0 → ∑ i, x i < 1) {e : ℝ} (he0 : 0 < e)
    (he1 : e < 1 / 2) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ tupleBox k ⌊(N : ℝ) ^ e⌋₊, |lamCoeff W F ((N : ℝ) ^ e) d|) ^ 2 * Real.log N ^ j ≤
        ε * N := by
  obtain ⟨C, hC⟩ := exists_sum_abs_lamCoeff_le W F hB hsupp
  set K : ℝ := C ^ 2 * e ^ (4 * k) with hK
  have hK0 : 0 ≤ K := by positivity
  have hb := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop ((4 * k + j : ℕ) : ℝ) (s := 1 - 2 * e) (by linarith)).bound
      (show (0 : ℝ) < ε / (K + 1) by positivity))
  have hRN : Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hb, hRN.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2]
    with N hN hR hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_pos (by positivity),
    abs_of_pos (by positivity)] at hN
  have hL := hC _ hR
  rw [Real.log_rpow hNpos] at hL
  have hL0 : 0 ≤ ∑ d ∈ tupleBox k ⌊(N : ℝ) ^ e⌋₊, |lamCoeff W F ((N : ℝ) ^ e) d| :=
    Finset.sum_nonneg fun d _ => abs_nonneg _
  have hNe : ((N : ℝ) ^ e) ^ 2 * (N : ℝ) ^ (1 - 2 * e) = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos,
      show e * ((2 : ℕ) : ℝ) + (1 - 2 * e) = 1 by push_cast; ring, Real.rpow_one]
  have hK1 : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  calc _ ≤ (C * (N : ℝ) ^ e * (e * Real.log N) ^ (2 * k)) ^ 2 * Real.log N ^ j := by gcongr
    _ = K * ((N : ℝ) ^ e) ^ 2 * Real.log N ^ (4 * k + j) := by rw [hK]; ring
    _ ≤ K * ((N : ℝ) ^ e) ^ 2 * (ε / (K + 1) * (N : ℝ) ^ (1 - 2 * e)) := by gcongr
    _ = K / (K + 1) * (ε * (((N : ℝ) ^ e) ^ 2 * (N : ℝ) ^ (1 - 2 * e))) := by ring
    _ ≤ 1 * (ε * (((N : ℝ) ^ e) ^ 2 * (N : ℝ) ^ (1 - 2 * e))) := by gcongr
    _ = ε * N := by rw [hNe, one_mul]

/-- If `|F x| ≤ B` for every `x` and `n ≥ 1`, then `sieveWeight W v₀ h F R n` is at most
`(B (∑_{1 ≤ t ≤ ⌊R⌋} 1/φ(t))^k ∏ᵢ τ(n + hᵢ))²`, where `τ` counts divisors. -/
theorem sieveWeight_le {k : ℕ} (W v₀ : ℕ) (h : Fin k → ℕ) (F : (Fin k → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) (R : ℝ) {n : ℕ} (hn : 0 < n) :
    sieveWeight W v₀ h F R n ≤
      (B * (∑ t ∈ Finset.Icc 1 ⌊R⌋₊, (1 : ℝ) / Nat.totient t) ^ k *
        ∏ i, ((n + h i).divisors.card : ℝ)) ^ 2 := by
  classical
  set Lm := B * (∑ t ∈ Finset.Icc 1 ⌊R⌋₊, (1 : ℝ) / Nat.totient t) ^ k with hLm
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLm0 : 0 ≤ Lm := by
    rw [hLm]
    exact mul_nonneg hB0 (pow_nonneg (Finset.sum_nonneg fun t _ => by positivity) k)
  unfold sieveWeight
  split_ifs
  swap
  · exact sq_nonneg _
  set D := (tupleBox k ⌊R⌋₊).filter (fun d => ∀ i, d i ∣ n + h i) with hD
  have hDsub : D ⊆ Fintype.piFinset fun i => (n + h i).divisors := by
    intro d hd
    rw [hD, Finset.mem_filter] at hd
    exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨hd.2 i, by omega⟩
  have hcard : (D.card : ℝ) ≤ ∏ i, ((n + h i).divisors.card : ℝ) := by
    have := Finset.card_le_card hDsub
    rw [Fintype.card_piFinset] at this
    exact_mod_cast this
  have habs : |∑ d ∈ tupleBox k ⌊R⌋₊, if ∀ i, d i ∣ n + h i then lamCoeff W F R d else 0| ≤
      Lm * ∏ i, ((n + h i).divisors.card : ℝ) := by
    rw [← Finset.sum_filter, ← hD]
    calc |∑ d ∈ D, lamCoeff W F R d| ≤ ∑ d ∈ D, |lamCoeff W F R d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ D, Lm := Finset.sum_le_sum fun d _ => abs_lamCoeff_le W F hB R d
      _ = D.card * Lm := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∏ i, ((n + h i).divisors.card : ℝ)) * Lm := by gcongr
      _ = Lm * ∏ i, ((n + h i).divisors.card : ℝ) := mul_comm _ _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- The main term `∑'_{d, e} λ_d λ_e / ∏ [dᵢ, eᵢ]` of the sum of the sieve weights over `[N, 2N)`,
over the pairs with `1 ≤ dᵢ, eᵢ ≤ R` and `dᵢ`, `eⱼ` coprime for `i ≠ j`, where
`λ_d = lamCoeff W F R d`. -/
noncomputable def mainTermOne (W : ℕ) {k : ℕ} (F : (Fin k → ℝ) → ℝ) (R : ℝ) : ℝ :=
  ∑ d ∈ tupleBox k ⌊R⌋₊, ∑ e ∈ tupleBox k ⌊R⌋₊,
    if CrossCoprime d e then
      lamCoeff W F R d * lamCoeff W F R e / ∏ i, (Nat.lcm (d i) (e i) : ℝ)
    else 0

/-- **Congruence modulo a product of pairwise coprime moduli.** -/
private theorem modEq_prod_of_pairwise_coprime {ι : Type*} (t : Finset ι) (s : ι → ℕ)
    (hs : Set.Pairwise (t : Set ι) (Function.onFun Nat.Coprime s)) {a b : ℕ}
    (h : ∀ i ∈ t, a ≡ b [MOD s i]) : a ≡ b [MOD ∏ i ∈ t, s i] := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert j t hj ih =>
    rw [Finset.prod_insert hj]
    have hcop : Nat.Coprime (s j) (∏ i ∈ t, s i) := Nat.Coprime.prod_right fun i hi =>
      hs (Finset.mem_insert_self j t) (Finset.mem_insert_of_mem hi) (fun h => hj (h ▸ hi))
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h j (Finset.mem_insert_self j t), ?_⟩
    exact ih (hs.mono (by simp)) fun i hi => h i (Finset.mem_insert_of_mem hi)

/-- **Counting a residue class in `[N, 2N)`.** The number of `n ∈ [N, 2N)` with `n ≡ c (mod Q)` is
within `1` of `N / Q`. -/
private theorem abs_card_Ico_modEq_sub_le {Q : ℕ} (hQ : 0 < Q) (c N : ℕ) :
    |(((Finset.Ico N (2 * N)).filter fun n => n ≡ c [MOD Q]).card : ℝ) - (N : ℝ) / Q| ≤ 1 := by
  have hcard := Nat.Ico_filter_modEq_card (a := N) (b := 2 * N) hQ c
  set x : ℚ := ((N : ℚ) - c) / Q with hx
  have h2 : (((2 * N : ℕ) : ℚ) - c) / Q = x + (N : ℚ) / Q := by
    rw [hx]; push_cast; field_simp; ring
  rw [h2] at hcard
  have hNQ : (0 : ℚ) ≤ (N : ℚ) / Q := by positivity
  have hc1 := Int.le_ceil (x + (N : ℚ) / Q)
  have hc2 := Int.ceil_lt_add_one (x + (N : ℚ) / Q)
  have hc3 := Int.le_ceil x
  have hc4 := Int.ceil_lt_add_one x
  set z : ℤ := ⌈x + (N : ℚ) / Q⌉ - ⌈x⌉ with hz
  have hge : 0 ≤ z := by
    have := Int.ceil_mono (show x ≤ x + (N : ℚ) / Q by linarith)
    omega
  rw [max_eq_left hge] at hcard
  have key : |((z : ℤ) : ℚ) - (N : ℚ) / Q| ≤ 1 := by
    rw [abs_le, hz]; push_cast; constructor <;> linarith
  have hR : (((Finset.Ico N (2 * N)).filter fun n => n ≡ c [MOD Q]).card : ℝ) = ((z : ℤ) : ℝ) := by
    exact_mod_cast hcard
  rw [hR]
  have h := (Rat.cast_le (K := ℝ)).mpr key
  push_cast at h
  exact h

/- For sieve tuples `d`, `e` with `dᵢ`, `eⱼ` coprime for `i ≠ j`, the moduli `[dᵢ, eᵢ]` are
positive, coprime to `W` and pairwise coprime. -/
theorem lcm_coprime_of_crossCoprime {W k : ℕ} {d e : Fin k → ℕ} (hd : IsSieveTuple W d)
    (he : IsSieveTuple W e) (hC : CrossCoprime d e) :
    (∀ i, 0 < Nat.lcm (d i) (e i)) ∧ (∀ i, Nat.Coprime (Nat.lcm (d i) (e i)) W) ∧
      ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)) := by
  refine ⟨fun i => Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd.ne_zero i) (he.ne_zero i)),
    fun i => Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul (d i) (e i))
      (Nat.coprime_mul_iff_left.mpr ⟨hd.coprime_W i, he.coprime_W i⟩), fun i j hij => ?_⟩
  exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul (d i) (e i))
    (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul (d j) (e j))
      (Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.mul_right (hd.coprime hij) (hC i j hij),
        Nat.Coprime.mul_right (hC j i hij.symm).symm (he.coprime hij)⟩))

/- For sieve tuples `d`, `e` with `dᵢ`, `eⱼ` coprime for `i ≠ j`, the conditions `n ≡ v₀ (mod W)`
and `[dᵢ, eᵢ] ∣ n + hᵢ` for all `i` define one residue class modulo `W ∏ [dᵢ, eᵢ]`. -/
theorem exists_modEq_iff_of_crossCoprime {k : ℕ} (h : Fin k → ℕ) {W : ℕ} (v₀ : ℕ) (hW : 0 < W)
    {d e : Fin k → ℕ} (hd : IsSieveTuple W d) (he : IsSieveTuple W e) (hC : CrossCoprime d e) :
    ∃ c : ℕ, ∀ n, (n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i) ↔
      n ≡ c [MOD W * ∏ i, Nat.lcm (d i) (e i)] := by
  classical
  obtain ⟨hL0, hLW, hLL⟩ := lcm_coprime_of_crossCoprime hd he hC
  set L : Fin k → ℕ := fun i => Nat.lcm (d i) (e i) with hL
  set s : Option (Fin k) → ℕ := fun o => Option.elim o W L with hs
  set a : Option (Fin k) → ℕ := fun o => Option.elim o v₀ (fun i => L i - h i % L i) with ha
  have hs0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))), s o ≠ 0 := by
    intro o _
    cases o with
    | none => exact hW.ne'
    | some i => exact (hL0 i).ne'
  have hpp : Set.Pairwise ((Finset.univ : Finset (Option (Fin k))) : Set (Option (Fin k)))
      (Function.onFun Nat.Coprime s) := by
    intro o _ o' _ hoo'
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hoo'
      | some j => exact (hLW j).symm
    | some i =>
      cases o' with
      | none => exact hLW i
      | some j => exact hLL i j (fun h' => hoo' (by rw [h']))
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset a s Finset.univ hs0 hpp
  have hcW : c ≡ v₀ [MOD W] := hc none (Finset.mem_univ _)
  have hcL : ∀ i, L i ∣ c + h i := by
    intro i
    have h1 : c ≡ L i - h i % L i [MOD L i] := hc (some i) (Finset.mem_univ _)
    have h2 : c + h i ≡ L i - h i % L i + h i [MOD L i] := Nat.ModEq.add_right _ h1
    have h3 : L i ∣ L i - h i % L i + h i := by
      have h4 : h i % L i < L i := Nat.mod_lt (h i) (hL0 i)
      have h5 := Nat.mod_add_div (h i) (L i)
      exact ⟨h i / L i + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
    exact (Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr h3)))
  have hprod : ∏ o, s o = W * ∏ i, L i := by
    rw [Fintype.prod_option]
    rfl
  refine ⟨c, fun n => ⟨?_, fun hn => ?_⟩⟩
  · rintro ⟨hnW, hnL⟩
    rw [← hprod]
    refine modEq_prod_of_pairwise_coprime Finset.univ s hpp fun o _ => ?_
    cases o with
    | none => exact hnW.trans hcW.symm
    | some i =>
      have e1 : n + h i ≡ 0 [MOD L i] := Nat.modEq_zero_iff_dvd.mpr (hnL i)
      have e2 : c + h i ≡ 0 [MOD L i] := Nat.modEq_zero_iff_dvd.mpr (hcL i)
      exact Nat.ModEq.add_right_cancel' (h i) (e1.trans e2.symm)
  · refine ⟨(Nat.ModEq.of_mul_right _ hn).trans hcW, fun i => ?_⟩
    have hni : n ≡ c [MOD L i] := Nat.ModEq.of_dvd
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) W) hn
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right (h i) hni).trans
      (Nat.modEq_zero_iff_dvd.mpr (hcL i)))

/- If `dᵢ` and `eⱼ` are not coprime for some `i ≠ j`, no `n` satisfies these conditions, provided
every prime dividing a difference `hᵢ - hⱼ` (`i ≠ j`) divides `W`. -/
theorem not_sieve_conditions_of_not_crossCoprime {k : ℕ} (h : Fin k → ℕ) {W v₀ : ℕ}
    (hdiff : ∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h i : ℤ) - h j) → p ∣ W)
    {d e : Fin k → ℕ} (hd : IsSieveTuple W d) (hC : ¬ CrossCoprime d e) (n : ℕ) :
    ¬ (n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i) := by
  intro hn
  unfold CrossCoprime at hC
  push Not at hC
  obtain ⟨i, j, hij, hcop⟩ := hC
  obtain ⟨p, hp, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hpi : p ∣ n + h i := hpg.1.trans ((Nat.dvd_lcm_left _ _).trans (hn.2 i))
  have hpj : p ∣ n + h j := hpg.2.trans ((Nat.dvd_lcm_right _ _).trans (hn.2 j))
  have hpdiff : p ∣ Int.natAbs ((h i : ℤ) - h j) := by
    rw [← Int.natCast_dvd]
    have : ((h i : ℤ) - h j) = ((n + h i : ℕ) : ℤ) - ((n + h j : ℕ) : ℤ) := by push_cast; ring
    rw [this]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hpi) (Int.natCast_dvd_natCast.mpr hpj)
  have hpW := hdiff i j hij p hp hpdiff
  have hcp : Nat.Coprime p W := Nat.Coprime.coprime_dvd_left hpg.1 (hd.coprime_W i)
  exact hp.one_lt.ne' (hcp.eq_one_of_dvd hpW)

/-- **Counting a residue class with divisibility conditions.** Let every prime dividing a difference
`hᵢ - hⱼ` (`i ≠ j`) divide `W ≥ 1`, and let `d`, `e` be sieve tuples for `W`. Among `N ≤ n < 2N`,
the number of `n ≡ v₀ (mod W)` with `[dᵢ, eᵢ] ∣ n + hᵢ` for every `i` is within `1` of
`N / (W ∏ [dᵢ, eᵢ])` if `dᵢ` and `eⱼ` are coprime for all `i ≠ j`, and at most `1` otherwise. -/
private theorem abs_card_filter_lcm_dvd_sub_le {k : ℕ} (h : Fin k → ℕ) {W v₀ : ℕ} (hW : 0 < W)
    (hdiff : ∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h i : ℤ) - h j) → p ∣ W)
    {d e : Fin k → ℕ} (hd : IsSieveTuple W d) (he : IsSieveTuple W e) (N : ℕ) :
    |((((Finset.Ico N (2 * N)).filter fun n =>
          n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i).card : ℕ) : ℝ) -
        (if CrossCoprime d e then (N : ℝ) / (W * ∏ i, (Nat.lcm (d i) (e i) : ℝ)) else 0)| ≤ 1 := by
  classical
  split_ifs with hC
  · obtain ⟨c, hc⟩ := exists_modEq_iff_of_crossCoprime h v₀ hW hd he hC
    have hQ : 0 < W * ∏ i, Nat.lcm (d i) (e i) := Nat.mul_pos hW
      (Finset.prod_pos fun i _ => (lcm_coprime_of_crossCoprime hd he hC).1 i)
    rw [Finset.filter_congr fun n _ => hc n]
    have := abs_card_Ico_modEq_sub_le hQ c N
    push_cast at this
    exact this
  · rw [Finset.filter_eq_empty_iff.mpr fun n _ =>
      not_sieve_conditions_of_not_crossCoprime h hdiff hd hC n]
    simp

/-- **Expansion of the sum of the sieve weights.** Let every prime dividing a difference `hᵢ - hⱼ`
(`i ≠ j`) divide `W ≥ 1`. The sum `∑_{N ≤ n < 2N} w_n` of the weights
`w_n = sieveWeight W v₀ h F R n` is within `(∑_d |λ_d|)²` of `N / W` times the main term
`mainTermOne W F R`, where `λ_d = lamCoeff W F R d` and `d` runs over the tuples with `1 ≤ dᵢ ≤ R`.
-/
theorem abs_sum_sieveWeight_sub_le {k : ℕ} (h : Fin k → ℕ) {W v₀ : ℕ} (hW : 0 < W)
    (hdiff : ∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h i : ℤ) - h j) → p ∣ W)
    (F : (Fin k → ℝ) → ℝ) (R : ℝ) (N : ℕ) :
    |∑ n ∈ Finset.Ico N (2 * N), sieveWeight W v₀ h F R n - (N : ℝ) / W * mainTermOne W F R| ≤
      (∑ d ∈ tupleBox k ⌊R⌋₊, |lamCoeff W F R d|) ^ 2 := by
  classical
  set B := tupleBox k ⌊R⌋₊ with hB
  set lam := lamCoeff W F R with hlam
  set cnt : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d e =>
    ((((Finset.Ico N (2 * N)).filter fun n =>
      n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i).card : ℕ) : ℝ) with hcnt
  set ex : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d e =>
    if CrossCoprime d e then (N : ℝ) / (W * ∏ i, (Nat.lcm (d i) (e i) : ℝ)) else 0 with hex
  have hS : ∑ n ∈ Finset.Ico N (2 * N), sieveWeight W v₀ h F R n =
      ∑ d ∈ B, ∑ e ∈ B, lam d * lam e * cnt d e := by
    have h1 : ∀ n, sieveWeight W v₀ h F R n = ∑ d ∈ B, ∑ e ∈ B,
        if n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i then lam d * lam e else 0 := by
      intro n
      unfold sieveWeight
      split_ifs with hn
      · rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
        simp only [Nat.lcm_dvd_iff, forall_and, hn, true_and]
        split_ifs <;> simp_all
      · simp [hn]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcnt]
    ring
  have hM : (N : ℝ) / W * mainTermOne W F R = ∑ d ∈ B, ∑ e ∈ B, lam d * lam e * ex d e := by
    unfold mainTermOne
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hex]
    split_ifs
    · ring
    · simp
  rw [hS, hM, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc |∑ d ∈ B, ∑ e ∈ B, lam d * lam e * (cnt d e - ex d e)|
      ≤ ∑ d ∈ B, ∑ e ∈ B, |lam d| * |lam e| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul, abs_mul]
        by_cases hd : lam d = 0
        · simp [hd]
        by_cases he : lam e = 0
        · simp [he]
        have hU1 := abs_card_filter_lcm_dvd_sub_le h (v₀ := v₀) hW hdiff
          (isSieveTuple_of_lamCoeff_ne_zero hd) (isSieveTuple_of_lamCoeff_ne_zero he) N
        calc |lam d| * |lam e| * |cnt d e - ex d e| ≤ |lam d| * |lam e| * 1 := by
              gcongr
          _ = |lam d| * |lam e| := mul_one _
    _ = (∑ d ∈ B, |lam d|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

end MathlibExt.NumberTheory.MaynardSieve
