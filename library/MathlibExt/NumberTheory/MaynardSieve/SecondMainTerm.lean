/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.RiemannSums
import MathlibExt.NumberTheory.MaynardSieve.QuadraticForm
import MathlibExt.NumberTheory.MaynardSieve.TotientSums

/-!
# The main term of the prime-weighted sums of Maynard's sieve

For a coordinate `m`, the sum `∑_{N ≤ n < 2N} Λ(n + h_m) w_n` of Maynard's sieve weights has the
main term `mainTermTwo`, that is `∑'_{d, e} λ_d λ_e / ∏ φ([dᵢ, eᵢ])` over the pairs with
`d_m = e_m = 1` and `dᵢ`, `eⱼ` coprime for `i ≠ j`.

## Main results

* `exists_mainTermTwo_ge`: for a Lipschitz profile `F` and `W = ∏_{p ≤ D₀} p` with `D₀` large, this
  main term is eventually at least `(J_k^{(m)}(F) - ε) (φ(W)/W · log R)^{k+1}`.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), no. 1, 383–413,
  Proposition 4.1 and Sections 5–6.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology
open ArithmeticFunction (prodPrimeFactors_apply)
open ArithmeticFunction.IsMultiplicative (prodPrimeFactors)
open scoped ArithmeticFunction
open MathlibExt.NumberTheory.GPYMaynard

/-- The main term `∑'_{d, e} λ_d λ_e / ∏ φ([dᵢ, eᵢ])` of the sum of the sieve weights against
`Λ(n + h_m)`, over the pairs with `1 ≤ dᵢ, eᵢ ≤ R`, `d_m = e_m = 1`, and `dᵢ`, `eⱼ` coprime for
`i ≠ j`, where `λ_d = lamCoeff W F R d`. -/
noncomputable def mainTermTwo (W : ℕ) {k : ℕ} (F : (Fin k → ℝ) → ℝ) (R : ℝ) (m : Fin k) : ℝ :=
  ∑ d ∈ tupleBox k ⌊R⌋₊, ∑ e ∈ tupleBox k ⌊R⌋₊,
    if d m = 1 ∧ e m = 1 ∧ CrossCoprime d e then
      lamCoeff W F R d * lamCoeff W F R e / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)
    else 0

/-- **`∑_{b ∣ n} μ(b) b = μ(n) φ(n)` for squarefree `n`.** -/
private theorem sum_divisors_moebius_mul_self {n : ℕ} (hn : Squarefree n) :
    ∑ b ∈ n.divisors, ((ArithmeticFunction.moebius b : ℤ) : ℝ) * b =
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Nat.totient n := by
  have h := (ArithmeticFunction.isMultiplicative_id.natCast (R := ℝ)).prodPrimeFactors_one_sub
    ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) hn.ne_zero
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply] at h
  rw [← h, moebius_eq_prodPrimeFactors hn, ← prodPrimeFactors_sub_one hn,
    prodPrimeFactors_apply hn.ne_zero, prodPrimeFactors_apply hn.ne_zero, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by ring

/-- **Möbius sums over an interval of divisors.** For `a` squarefree and `d ∣ a`,
`∑_{d ∣ r ∣ a} μ(r) r = d μ(a) φ(a) / φ(d)`. -/
private theorem sum_divisors_filter_dvd_moebius_mul {a d : ℕ} (ha : Squarefree a) (hd : d ∣ a) :
    ∑ r ∈ a.divisors.filter (fun r => d ∣ r), ((ArithmeticFunction.moebius r : ℤ) : ℝ) * r =
      d * ((ArithmeticFunction.moebius a : ℤ) : ℝ) * Nat.totient a / Nat.totient d := by
  obtain ⟨b, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at ha
  have hcop : Nat.Coprime d b := Nat.coprime_of_squarefree_mul ha
  have himg : (d * b).divisors.filter (fun r => d ∣ r) = b.divisors.image (fun c => d * c) := by
    ext r
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, -⟩, ⟨c, rfl⟩⟩
      exact ⟨c, ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hd0) h1, hb0⟩, rfl⟩
    · rintro ⟨c, ⟨h1, -⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left d h1, Nat.mul_ne_zero hd0 hb0⟩, dvd_mul_right _ _⟩
  rw [himg, Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h]
  have h1 : ∀ c ∈ b.divisors, ((ArithmeticFunction.moebius (d * c) : ℤ) : ℝ) * ((d * c : ℕ) : ℝ) =
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * d *
        (((ArithmeticFunction.moebius c : ℤ) : ℝ) * c) := by
    intro c hc
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hc) hcop)]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_divisors_moebius_mul_self ha.of_mul_right,
    Nat.totient_mul hcop, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  have hφ : (Nat.totient d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)).ne'
  push_cast
  field_simp

/-- The inner sum `Z_r = ∑_{r ∣ a} (y_a / ∏ φ(aᵢ)) ∏_{i ≠ m} μ(aᵢ) / φ(aᵢ)` of Maynard's
coefficients `y^{(m)}`. -/
private noncomputable def innerSum {k : ℕ} (m : Fin k) (M : ℕ) (y : (Fin k → ℕ) → ℝ)
    (r : Fin k → ℕ) : ℝ :=
  ∑ a ∈ tupleBox k M, if ∀ i, r i ∣ a i then
    y a / (∏ i, (Nat.totient (a i) : ℝ)) * ∏ i ∈ Finset.univ.erase m,
      ((ArithmeticFunction.moebius (a i) : ℤ) : ℝ) / Nat.totient (a i) else 0

/-- Maynard's coefficients `y^{(m)}_r = ∏ μ(rᵢ) g(rᵢ) rᵢ · Z_r` on sieve tuples with `r_m = 1`,
where `g(n) = ∏_{p ∣ n} (p - 2)`; `0` elsewhere. -/
private noncomputable def yCoeffTwo (W : ℕ) {k : ℕ} (m : Fin k) (M : ℕ) (y : (Fin k → ℕ) → ℝ)
    (r : Fin k → ℕ) : ℝ :=
  if IsSieveTuple W r ∧ r m = 1 then
    (∏ i, (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) *
      (∏ᵖ p ∣ r i, ((p : ℝ) - 1 - 1)) * r i)) * innerSum m M y r
  else 0

/-- **Maynard's change of variables for the prime-weighted sum.** For `W` even and `y` supported on
sieve tuples, the coefficients dual to `y^{(m)}` for `c(p) = p - 1` are the coefficients dual to `y`
for `c(p) = p`, restricted to `d_m = 1`. -/
private theorem dualCoeff_yCoeffTwo {W k : ℕ} (hW2 : 2 ∣ W) (m : Fin k) (M : ℕ)
    {y : (Fin k → ℕ) → ℝ} (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r) (d : Fin k → ℕ) :
    dualCoeff W (fun p => (p : ℝ) - 1) M (yCoeffTwo W m M y) d =
      if d m = 1 then dualCoeff W (fun p => (p : ℝ)) M y d else 0 := by
  classical
  have hg : ∀ {r : Fin k → ℕ}, IsSieveTuple W r → ∀ i,
      0 < ∏ᵖ p ∣ r i, ((p : ℝ) - 1 - 1) := by
    intro r hr i
    rw [prodPrimeFactors_apply (hr.ne_zero i)]
    refine Finset.prod_pos fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact absurd (Nat.eq_one_of_dvd_coprimes (hr.coprime_W i) (Nat.dvd_of_mem_primeFactors hp)
        hW2) (by norm_num)
    have h3 : 3 ≤ p := by have := hpp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast h3
    linarith
  by_cases hd : IsSieveTuple W d
  swap
  · unfold dualCoeff
    rw [ite_eq_right hd, ite_eq_right hd]
    simp
  set Bx := tupleBox k M with hBx
  by_cases hdm : d m = 1
  swap
  · rw [ite_eq_right hdm]
    unfold dualCoeff
    rw [ite_eq_left hd]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
    split_ifs with hdr
    · have : yCoeffTwo W m M y r = 0 := by
        unfold yCoeffTwo
        refine ite_eq_right fun h => hdm ?_
        have := hdr m
        rw [h.2] at this
        exact Nat.dvd_one.mp this
      rw [this, zero_div]
    · rfl
  rw [ite_eq_left hdm]
  -- the summand of `Z_r`
  set X : (Fin k → ℕ) → ℝ := fun a => y a / (∏ i, (Nat.totient (a i) : ℝ)) *
    ∏ i ∈ Finset.univ.erase m, ((ArithmeticFunction.moebius (a i) : ℤ) : ℝ) / Nat.totient (a i)
    with hX
  set P : (Fin k → ℕ) → ℝ := fun r =>
    ∏ i, (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) * r i) with hP
  have h1 : ∑ r ∈ Bx, (if ∀ i, d i ∣ r i then yCoeffTwo W m M y r /
      ∏ i, ∏ᵖ p ∣ r i, ((p : ℝ) - 1 - 1) else 0) =
      ∑ a ∈ Bx, ∑ r ∈ Bx, if (∀ i, d i ∣ r i) ∧ r m = 1 ∧ ∀ i, r i ∣ a i then P r * X a else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hdr : ∀ i, d i ∣ r i
    · rw [ite_eq_left hdr]
      unfold yCoeffTwo
      by_cases hr : IsSieveTuple W r ∧ r m = 1
      · rw [ite_eq_left hr, innerSum, mul_div_right_comm, ← Finset.prod_div_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hra : ∀ i, r i ∣ a i
        · rw [ite_eq_left hra, ite_eq_left ⟨hdr, hr.2, hra⟩]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have := hg hr.1 i
          field_simp
        · rw [ite_eq_right hra, ite_eq_right (fun h => hra h.2.2), mul_zero]
      · rw [ite_eq_right hr, zero_div]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with h
        · have : y a = 0 := by
            by_contra hya
            exact hr ⟨(hy a hya).of_dvd h.2.2, h.2.1⟩
          simp [hX, this]
        · rfl
    · rw [ite_eq_right hdr]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ite_eq_right (fun h => hdr h.1)]
  have h2 : ∀ a ∈ Bx, (∑ r ∈ Bx, if (∀ i, d i ∣ r i) ∧ r m = 1 ∧ ∀ i, r i ∣ a i then P r * X a
      else 0) = if ∀ i, d i ∣ a i then
        (∏ i ∈ Finset.univ.erase m, (d i : ℝ) / Nat.totient (d i)) *
          (y a / ∏ i, (Nat.totient (a i) : ℝ)) else 0 := by
    intro a ha
    by_cases hya : y a = 0
    · simp [hX, hya]
    have has := hy a hya
    by_cases hda : ∀ i, d i ∣ a i
    swap
    · rw [ite_eq_right hda]
      exact Finset.sum_eq_zero fun r _ => ite_eq_right fun h => hda fun i =>
        (h.1 i).trans (h.2.2 i)
    rw [ite_eq_left hda, ← Finset.sum_filter, ← Finset.sum_mul]
    have hset : Bx.filter (fun r => (∀ i, d i ∣ r i) ∧ r m = 1 ∧ ∀ i, r i ∣ a i) =
        Fintype.piFinset fun i =>
          if i = m then {1} else (a i).divisors.filter (fun r => d i ∣ r) := by
      ext r
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h1, h2, h3⟩ i
        split_ifs with him
        · subst him; rw [Finset.mem_singleton]; exact h2
        · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3 i, has.ne_zero i⟩, h1 i⟩
      · intro h
        have h3 : r m = 1 := by
          have := h m
          rw [ite_eq_left rfl, Finset.mem_singleton] at this
          exact this
        have h4 : ∀ i, d i ∣ r i ∧ r i ∣ a i := by
          intro i
          by_cases him : i = m
          · subst him
            rw [h3, hdm]
            exact ⟨dvd_rfl, one_dvd _⟩
          · have := h i
            rw [ite_eq_right him, Finset.mem_filter, Nat.mem_divisors] at this
            exact ⟨this.2, this.1.1⟩
        refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun i => (h4 i).1, h3, fun i => (h4 i).2⟩
        have hai := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp ha) i)
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (h4 i).2 hai.1,
          le_trans (Nat.le_of_dvd hai.1 (h4 i).2) hai.2⟩
    have hsum : ∑ r ∈ Fintype.piFinset fun i => (if i = m then {1} else
        (a i).divisors.filter (fun r => d i ∣ r)), P r =
        ∏ i ∈ Finset.univ.erase m, ((d i : ℝ) * ((ArithmeticFunction.moebius (a i) : ℤ) : ℝ) *
          Nat.totient (a i) / Nat.totient (d i)) := by
      simp only [hP]
      rw [← Finset.prod_univ_sum (t := fun i => if i = m then {1} else
        (a i).divisors.filter (fun r => d i ∣ r))
        (f := fun _ r => ((ArithmeticFunction.moebius r : ℤ) : ℝ) * r),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
      rw [ite_eq_left rfl, Finset.sum_singleton]
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hi).1,
        sum_divisors_filter_dvd_moebius_mul (has.squarefree i) (hda i)]
    rw [hset, hsum]
    simp only [hX]
    have hcomb : (∏ i ∈ Finset.univ.erase m, ((d i : ℝ) *
        ((ArithmeticFunction.moebius (a i) : ℤ) : ℝ) * Nat.totient (a i) / Nat.totient (d i))) *
        ∏ i ∈ Finset.univ.erase m, ((ArithmeticFunction.moebius (a i) : ℤ) : ℝ) /
          Nat.totient (a i) =
        ∏ i ∈ Finset.univ.erase m, (d i : ℝ) / Nat.totient (d i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hφ : (Nat.totient (a i) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (has.ne_zero i))).ne'
      have hφd : (Nat.totient (d i) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hd.ne_zero i))).ne'
      have hμ : ((ArithmeticFunction.moebius (a i) : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (a i) : ℤ) : ℝ) = 1 := by
        have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (has.squarefree i)
        rw [← sq]
        exact_mod_cast this
      field_simp
      linear_combination (d i : ℝ) * hμ
    linear_combination (y a / ∏ i, (Nat.totient (a i) : ℝ)) * hcomb
  have h3 : dualCoeff W (fun p => (p : ℝ) - 1) M (yCoeffTwo W m M y) d =
      (∏ i, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) *
        ∏ᵖ p ∣ d i, ((p : ℝ) - 1))) *
      ∑ r ∈ Bx, (if ∀ i, d i ∣ r i then yCoeffTwo W m M y r /
        ∏ i, ∏ᵖ p ∣ r i, ((p : ℝ) - 1 - 1) else 0) := by
    unfold dualCoeff
    rw [ite_eq_left hd]
  have h4 : dualCoeff W (fun p => (p : ℝ)) M y d =
      (∏ i, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * ∏ᵖ p ∣ d i, (p : ℝ))) *
      ∑ a ∈ Bx, (if ∀ i, d i ∣ a i then y a / ∏ i, (Nat.totient (a i) : ℝ) else 0) := by
    unfold dualCoeff
    rw [ite_eq_left hd]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · by_cases hya : y a = 0
      · rw [hya, zero_div, zero_div]
      · congr 1
        exact Finset.prod_congr rfl fun i _ => prodPrimeFactors_sub_one ((hy a hya).squarefree i)
    · rfl
  rw [h3, h4, h1, Finset.sum_congr rfl h2]
  have h5 : ∑ a ∈ Bx, (if ∀ i, d i ∣ a i then
        (∏ i ∈ Finset.univ.erase m, (d i : ℝ) / Nat.totient (d i)) *
          (y a / ∏ i, (Nat.totient (a i) : ℝ)) else 0) =
      (∏ i ∈ Finset.univ.erase m, (d i : ℝ) / Nat.totient (d i)) *
        ∑ a ∈ Bx, (if ∀ i, d i ∣ a i then y a / ∏ i, (Nat.totient (a i) : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [h5, ← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin k)) (fun i =>
      ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * ∏ᵖ p ∣ d i, (p : ℝ))
      (Finset.mem_univ m), hdm, (prodPrimeFactors _).map_one, (prodPrimeFactors _).map_one,
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prodPrimeFactors_sub_one (hd.squarefree i), prodPrimeFactors_natCast (hd.squarefree i)]
  have hφ : (Nat.totient (d i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hd.ne_zero i))).ne'
  field_simp

/-- **Products over all coordinates but one.** -/
private theorem prod_erase_eq_prod_succAbove {n : ℕ} (m : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    ∏ i ∈ Finset.univ.erase m, f i = ∏ j, f (m.succAbove j) := by
  rw [← Finset.compl_singleton, ← Fin.image_succAbove_univ, Finset.prod_image]
  exact fun a _ b _ h => Fin.succAbove_right_injective h

/-- The sum `∑_{b ≤ M} y_{(v, b)} / φ(b)` over the coordinate `m`. -/
private noncomputable def lineSum {n : ℕ} (m : Fin (n + 1)) (M : ℕ) (y : (Fin (n + 1) → ℕ) → ℝ)
    (v : Fin n → ℕ) : ℝ :=
  ∑ b ∈ Finset.Icc 1 M, y (Fin.insertNth m b v) / Nat.totient b

/-- **Size of a line sum.** If `|y| ≤ B` and `y` is supported on sieve tuples, then
`|∑_{b ≤ M} y_{(v, b)} / φ(b)| ≤ B A_W(M)`. -/
private theorem abs_lineSum_le {W n : ℕ} (m : Fin (n + 1)) (M : ℕ)
    {y : (Fin (n + 1) → ℕ) → ℝ} {B : ℝ} (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r)
    (hB : ∀ r, |y r| ≤ B) (v : Fin n → ℕ) :
    |lineSum m M y v| ≤ B * sqfreeTotientSum W M := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  unfold lineSum sqfreeTotientSum
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  by_cases h : y (Fin.insertNth m b v) = 0
  · rw [h, zero_div, abs_zero]
    exact mul_nonneg hB0 (sqfreeWeight_nonneg W b)
  · have hb := (hy _ h).of_insertNth
    unfold sqfreeWeight
    rw [ite_eq_left ⟨hb.2.1, hb.2.2.1⟩, abs_div, Nat.abs_cast, mul_one_div]
    exact div_le_div_of_nonneg_right (hB _) (Nat.cast_nonneg _)

/-- **Line sums vanish off sieve tuples.** -/
private theorem lineSum_eq_zero {W n : ℕ} (m : Fin (n + 1)) (M : ℕ) {y : (Fin (n + 1) → ℕ) → ℝ}
    (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r) {v : Fin n → ℕ} (hv : ¬ IsSieveTuple W v) :
    lineSum m M y v = 0 := by
  unfold lineSum
  refine Finset.sum_eq_zero fun b _ => ?_
  have : y (Fin.insertNth m b v) = 0 := by
    by_contra h
    exact hv (hy _ h).of_insertNth.1
  rw [this, zero_div]

/-- **The inner sum of `y^{(m)}` through line sums.** -/
private theorem innerSum_insertNth_one {n : ℕ} (m : Fin (n + 1)) (M : ℕ) (y : (Fin (n + 1) → ℕ) → ℝ)
    (v : Fin n → ℕ) :
    innerSum m M y (Fin.insertNth m 1 v) =
      ∑ u ∈ tupleBox n M, if ∀ j, v j ∣ u j then
        (∏ j, ((ArithmeticFunction.moebius (u j) : ℤ) : ℝ) / (Nat.totient (u j) : ℝ) ^ 2) *
          lineSum m M y u else 0 := by
  unfold innerSum
  rw [sum_tupleBox_succ m]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hiff : ∀ b : ℕ, (∀ i, (Fin.insertNth m 1 v : Fin (n + 1) → ℕ) i ∣
      (Fin.insertNth m b u : Fin (n + 1) → ℕ) i) ↔ ∀ j, v j ∣ u j := by
    intro b
    rw [Fin.forall_iff_succAbove m]
    simp
  simp only [hiff]
  split_ifs
  · unfold lineSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.prod_univ_succAbove _ m, prod_erase_eq_prod_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow]
    rw [div_mul_div_comm, div_mul_div_comm]
    ring
  · simp

/-- **Sum of `1/φ²` over proper componentwise multiples.** For a sieve tuple `v` in the box,
`∑_{v ∣ u, u ≠ v} ∏ 1/φ(uⱼ)² ≤ (∏ 1/φ(vⱼ)²) ((1 + T_W(M))^n - 1)`, over sieve tuples `u` in the
box. -/
private theorem sum_multiples_inv_totient_sq_le {W n M : ℕ} {v : Fin n → ℕ} (hv : v ∈ tupleBox n M)
    (hM : 1 ≤ M) :
    ∑ u ∈ (tupleBox n M).filter (fun u => (∀ j, v j ∣ u j) ∧ u ≠ v ∧ IsSieveTuple W u),
        ∏ j, (1 : ℝ) / (Nat.totient (u j) : ℝ) ^ 2 ≤
      (∏ j, (1 : ℝ) / (Nat.totient (v j) : ℝ) ^ 2) *
        ((1 + sqfreeTotientSqTail W M) ^ n - 1) := by
  classical
  have hv1 : ∀ j, 1 ≤ v j ∧ v j ≤ M := fun j =>
    Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hv) j)
  set S := (tupleBox n M).filter (fun u => (∀ j, v j ∣ u j) ∧ u ≠ v ∧ IsSieveTuple W u) with hS
  set q : (Fin n → ℕ) → (Fin n → ℕ) := fun u j => u j / v j with hq
  have hterm : ∀ u ∈ S, ∏ j, (1 : ℝ) / (Nat.totient (u j) : ℝ) ^ 2 =
      (∏ j, (1 : ℝ) / (Nat.totient (v j) : ℝ) ^ 2) * ∏ j, sqfreeWeight W (q u j) ^ 2 := by
    intro u hu
    obtain ⟨-, hdvd, -, hus⟩ := Finset.mem_filter.mp hu
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨c, hc⟩ := hdvd j
    have hqj : q u j = c := by simp only [hq, hc]; exact Nat.mul_div_cancel_left c (hv1 j).1
    have hsq : Squarefree (v j * c) := hc ▸ hus.squarefree j
    have hcW : Nat.Coprime c W :=
      Nat.Coprime.coprime_dvd_left (Dvd.intro_left (v j) hc.symm) (hus.coprime_W j)
    rw [hqj, hc, Nat.totient_mul (Nat.coprime_of_squarefree_mul hsq)]
    unfold sqfreeWeight
    rw [ite_eq_left ⟨hsq.of_mul_right, hcW⟩]
    push_cast
    rw [mul_pow, div_pow, one_pow, one_div_mul_one_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => by positivity)
  have hinj : Set.InjOn q (S : Set (Fin n → ℕ)) := by
    intro u hu u' hu' huu
    obtain ⟨-, hdvd, -, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    obtain ⟨-, hdvd', -, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu')
    funext j
    have h1 : u j / v j = u' j / v j := congrFun huu j
    rw [← Nat.div_mul_cancel (hdvd j), h1, Nat.div_mul_cancel (hdvd' j)]
  have hone : (fun _ => 1 : Fin n → ℕ) ∈ tupleBox n M :=
    Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  have hsub : S.image q ⊆ (tupleBox n M).erase (fun _ => 1) := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨huB, hdvd, hne, -⟩ := Finset.mem_filter.mp hu
    have hu1 : ∀ j, 1 ≤ u j ∧ u j ≤ M := fun j =>
      Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp huB) j)
    refine Finset.mem_erase.mpr ⟨fun h => hne ?_, Fintype.mem_piFinset.mpr fun j => ?_⟩
    · funext j
      have h1 : u j / v j = 1 := congrFun h j
      rw [← Nat.div_mul_cancel (hdvd j), h1, one_mul]
    · refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hu1 j).1 (hdvd j)) (hv1 j).1, ?_⟩
      exact (Nat.div_le_self _ _).trans (hu1 j).2
  rw [← Finset.sum_image (f := fun c => ∏ j, sqfreeWeight W (c j) ^ 2) hinj]
  calc ∑ c ∈ S.image q, ∏ j, sqfreeWeight W (c j) ^ 2
      ≤ ∑ c ∈ (tupleBox n M).erase (fun _ => 1), ∏ j, sqfreeWeight W (c j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ =>
          Finset.prod_nonneg fun j _ => sq_nonneg _
    _ = ∑ c ∈ tupleBox n M, ∏ j, sqfreeWeight W (c j) ^ 2 - 1 := by
        rw [Finset.sum_erase_eq_sub hone]
        simp [sqfreeWeight_one]
    _ = (1 + sqfreeTotientSqTail W M) ^ n - 1 := by
        rw [sum_tupleBox_prod n M (fun u => sqfreeWeight W u ^ 2)]
        congr 2
        rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl,
          Finset.sum_eq_sum_Ico_succ_bot (by omega), sqfreeWeight_one, one_pow]
        rfl

/-- **The inner sum of `y^{(m)}`, estimated.** With `|y| ≤ B` supported on sieve tuples, and `v` a
sieve tuple in the box, `∏ φ(vⱼ)² · Z_{(v, 1)}` is within `B A_W(M) ((1 + T_W(M))^n - 1)` of
`∏ μ(vⱼ) ∑_{b ≤ M} y_{(v, b)} / φ(b)`. -/
private theorem abs_innerSum_mul_sub_le {W n M : ℕ} (m : Fin (n + 1))
    {y : (Fin (n + 1) → ℕ) → ℝ} {B : ℝ} (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r)
    (hB : ∀ r, |y r| ≤ B) {v : Fin n → ℕ} (hv : v ∈ tupleBox n M) (hvs : IsSieveTuple W v)
    (hM : 1 ≤ M) :
    |innerSum m M y (Fin.insertNth m 1 v) * ∏ j, (Nat.totient (v j) : ℝ) ^ 2 -
        (∏ j, ((ArithmeticFunction.moebius (v j) : ℤ) : ℝ)) * lineSum m M y v| ≤
      B * sqfreeTotientSum W M * ((1 + sqfreeTotientSqTail W M) ^ n - 1) := by
  classical
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hA0 : 0 ≤ sqfreeTotientSum W M := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  set A := sqfreeTotientSum W M with hA
  set f : (Fin n → ℕ) → ℝ := fun u =>
    (∏ j, ((ArithmeticFunction.moebius (u j) : ℤ) : ℝ) / (Nat.totient (u j) : ℝ) ^ 2) *
      lineSum m M y u with hf
  have hφ : ∀ j, (0 : ℝ) < Nat.totient (v j) := fun j => by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hvs.ne_zero j))
  set Φ := ∏ j, (Nat.totient (v j) : ℝ) ^ 2 with hΦ
  have hΦ0 : 0 < Φ := Finset.prod_pos fun j _ => pow_pos (hφ j) 2
  have h1 : innerSum m M y (Fin.insertNth m 1 v) = f v +
      ∑ u ∈ (tupleBox n M).erase v, if ∀ j, v j ∣ u j then f u else 0 := by
    rw [innerSum_insertNth_one, ← Finset.add_sum_erase _ _ hv]
    rw [ite_eq_left (fun j => dvd_rfl)]
  have h2 : f v * Φ = (∏ j, ((ArithmeticFunction.moebius (v j) : ℤ) : ℝ)) * lineSum m M y v := by
    simp only [hf]
    rw [Finset.prod_div_distrib, ← hΦ]
    field_simp
  have h3 : |∑ u ∈ (tupleBox n M).erase v, if ∀ j, v j ∣ u j then f u else 0| ≤
      B * A * ((∏ j, (1 : ℝ) / (Nat.totient (v j) : ℝ) ^ 2) *
        ((1 + sqfreeTotientSqTail W M) ^ n - 1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_multiples_inv_totient_sq_le (W := W) hv hM)
      (mul_nonneg hB0 hA0))
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hset : (tupleBox n M).filter (fun u => (∀ j, v j ∣ u j) ∧ u ≠ v ∧ IsSieveTuple W u) =
        ((tupleBox n M).erase v).filter (fun u => (∀ j, v j ∣ u j) ∧ IsSieveTuple W u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hset, Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hd : ∀ j, v j ∣ u j
    · rw [ite_eq_left hd]
      by_cases hus : IsSieveTuple W u
      · rw [ite_eq_left ⟨hd, hus⟩]
        simp only [hf]
        rw [abs_mul, mul_comm]
        refine mul_le_mul (abs_lineSum_le m M hy hB u) ?_ (abs_nonneg _) (mul_nonneg hB0 hA0)
        rw [Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
        rw [abs_div, abs_of_nonneg (sq_nonneg (Nat.totient (u j) : ℝ))]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have := ArithmeticFunction.abs_moebius_le_one (n := u j)
        exact_mod_cast this
      · rw [ite_eq_right (fun h => hus h.2)]
        simp only [hf]
        rw [lineSum_eq_zero m M hy hus, mul_zero, abs_zero]
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.1), abs_zero]
  have h4 : (∏ j, (1 : ℝ) / (Nat.totient (v j) : ℝ) ^ 2) * Φ = 1 := by
    rw [hΦ, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    have := (hφ j).ne'
    field_simp
  rw [h1, add_mul, h2, add_sub_cancel_left, abs_mul, abs_of_pos hΦ0]
  calc _ ≤ (B * A * ((∏ j, (1 : ℝ) / (Nat.totient (v j) : ℝ) ^ 2) *
        ((1 + sqfreeTotientSqTail W M) ^ n - 1))) * Φ := mul_le_mul_of_nonneg_right h3 hΦ0.le
    _ = B * A * ((1 + sqfreeTotientSqTail W M) ^ n - 1) *
        ((∏ j, (1 : ℝ) / (Nat.totient (v j) : ℝ) ^ 2) * Φ) := by ring
    _ = B * A * ((1 + sqfreeTotientSqTail W M) ^ n - 1) := by rw [h4, mul_one]

/-- **Primes dividing a number coprime to an even `W` are at least `3`.** -/
private theorem three_le_of_mem_primeFactors {W n p : ℕ} (hW2 : 2 ∣ W) (hn : Nat.Coprime n W)
    (hp : p ∈ n.primeFactors) : (3 : ℝ) ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (Nat.eq_one_of_dvd_coprimes hn (Nat.dvd_of_mem_primeFactors hp) hW2) (by norm_num)
  have h3 : 3 ≤ p := by have := hpp.two_le; omega
  exact_mod_cast h3

/-- **`g(n) n ≤ φ(n)²`** for squarefree odd `n`, where `g(n) = ∏_{p ∣ n} (p - 2)`. -/
private theorem prodPrimeFactors_sub_two_mul_self_le {W n : ℕ} (hW2 : 2 ∣ W) (hn : Squarefree n)
    (hnW : Nat.Coprime n W) :
    (∏ᵖ p ∣ n, ((p : ℝ) - 1 - 1)) * n ≤ (Nat.totient n : ℝ) ^ 2 := by
  conv_lhs => rw [← prodPrimeFactors_natCast hn]
  simp only [← prodPrimeFactors_sub_one hn, prodPrimeFactors_apply hn.ne_zero]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have := three_le_of_mem_primeFactors hW2 hnW hp
    exact mul_nonneg (by linarith) (by linarith)
  · nlinarith

/-- **`φ(n)³ ≤ g(n) n²`** for squarefree odd `n`, where `g(n) = ∏_{p ∣ n} (p - 2)`. -/
private theorem totient_pow_three_le {W n : ℕ} (hW2 : 2 ∣ W) (hn : Squarefree n)
    (hnW : Nat.Coprime n W) :
    (Nat.totient n : ℝ) ^ 3 ≤ (∏ᵖ p ∣ n, ((p : ℝ) - 1 - 1)) * (n : ℝ) ^ 2 := by
  conv_rhs => rw [← prodPrimeFactors_natCast hn]
  simp only [← prodPrimeFactors_sub_one hn, prodPrimeFactors_apply hn.ne_zero]
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have := three_le_of_mem_primeFactors hW2 hnW hp
    exact pow_nonneg (by linarith) 3
  · have := three_le_of_mem_primeFactors hW2 hnW hp
    nlinarith [mul_self_nonneg ((p : ℝ) - 3)]

/-- **`y^{(m)}` on tuples with `m`-th entry `1`.** -/
private theorem yCoeffTwo_insertNth_one {W n : ℕ} (m : Fin (n + 1)) (M : ℕ)
    (y : (Fin (n + 1) → ℕ) → ℝ) {v : Fin n → ℕ} (hv : IsSieveTuple W v) :
    yCoeffTwo W m M y (Fin.insertNth m 1 v) =
      (∏ j, (((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) *
        (∏ᵖ p ∣ v j, ((p : ℝ) - 1 - 1)) * v j)) *
        innerSum m M y (Fin.insertNth m 1 v) := by
  have hs : IsSieveTuple W (Fin.insertNth m 1 v : Fin (n + 1) → ℕ) :=
    hv.insertNth m squarefree_one (Nat.coprime_one_left W) (Nat.coprime_one_left _)
  unfold yCoeffTwo
  rw [ite_eq_left ⟨hs, by simp⟩, Fin.prod_univ_succAbove _ m]
  simp

/-- **Lower bound for one term of the diagonal sum.** -/
private theorem inv_totient_mul_le_sq_yCoeffTwo_div {W n M : ℕ} (hW2 : 2 ∣ W) (m : Fin (n + 1))
    {y : (Fin (n + 1) → ℕ) → ℝ} {B : ℝ} (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r)
    (hB : ∀ r, |y r| ≤ B) {v : Fin n → ℕ} (hv : v ∈ tupleBox n M) (hvs : IsSieveTuple W v)
    (hM : 1 ≤ M) :
    (∏ j, (1 : ℝ) / Nat.totient (v j)) * (lineSum m M y v ^ 2 -
        2 * (B * sqfreeTotientSum W M) ^ 2 * ((1 + sqfreeTotientSqTail W M) ^ n - 1)) ≤
      yCoeffTwo W m M y (Fin.insertNth m 1 v) ^ 2 /
        ∏ i, ∏ᵖ p ∣ (Fin.insertNth m 1 v : Fin (n + 1) → ℕ) i, ((p : ℝ) - 1 - 1) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hA0 : 0 ≤ sqfreeTotientSum W M := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  have hest := abs_innerSum_mul_sub_le m hy hB hv hvs hM
  have hls := abs_lineSum_le m M hy hB v
  have hT0 : 0 ≤ sqfreeTotientSqTail W M := Finset.sum_nonneg fun s _ => sq_nonneg _
  set A := sqfreeTotientSum W M with hA
  set τ := (1 + sqfreeTotientSqTail W M) ^ n - 1 with hτ
  have hτ0 : 0 ≤ τ := by
    have : 1 ≤ (1 + sqfreeTotientSqTail W M) ^ n := one_le_pow₀ (by linarith)
    linarith
  set Z := innerSum m M y (Fin.insertNth m 1 v) with hZ
  set ls := lineSum m M y v with hls'
  set s := ∏ j, ((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) with hs
  have hμ : ∀ j, ((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) ^ 2 = 1 := fun j => by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hvs.squarefree j)
  have hs2 : s ^ 2 = 1 := by
    rw [hs, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ => hμ j
  have hφ : ∀ j, (0 : ℝ) < Nat.totient (v j) := fun j => by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hvs.ne_zero j))
  have hG : ∀ j, 0 < ∏ᵖ p ∣ v j, ((p : ℝ) - 1 - 1) := fun j => by
    rw [prodPrimeFactors_apply (hvs.ne_zero j)]
    refine Finset.prod_pos fun p hp => ?_
    have := three_le_of_mem_primeFactors hW2 (hvs.coprime_W j) hp
    linarith
  have hv0 : ∀ j, (0 : ℝ) < v j := fun j => by
    exact_mod_cast Nat.pos_of_ne_zero (hvs.ne_zero j)
  set Φ := ∏ j, (Nat.totient (v j) : ℝ) ^ 2 with hΦ
  have hΦ0 : 0 < Φ := Finset.prod_pos fun j _ => pow_pos (hφ j) 2
  set U := Z * Φ with hU
  have hU2 : ls ^ 2 - 2 * (B * A) ^ 2 * τ ≤ U ^ 2 := by
    have hs1 : |s| = 1 := by
      have : |s| ^ 2 = 1 := by rw [sq_abs]; exact hs2
      nlinarith [abs_nonneg s]
    have h1 : U ^ 2 = ls ^ 2 + 2 * (s * ls) * (U - s * ls) + (U - s * ls) ^ 2 := by
      linear_combination ls ^ 2 * hs2
    have h2 : |2 * (s * ls) * (U - s * ls)| ≤ 2 * (B * A) ^ 2 * τ := by
      rw [abs_mul, abs_mul, abs_mul, hs1, one_mul, abs_two]
      calc 2 * |ls| * |U - s * ls| ≤ 2 * (B * A) * (B * A * τ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hls (by norm_num)) hest (abs_nonneg _)
              (by positivity)
        _ = 2 * (B * A) ^ 2 * τ := by ring
    have h3 := (abs_le.mp h2).1
    nlinarith [sq_nonneg (U - s * ls)]
  have hprodG : ∏ i, ∏ᵖ p ∣ (Fin.insertNth m 1 v : Fin (n + 1) → ℕ) i, ((p : ℝ) - 1 - 1) =
      ∏ j, ∏ᵖ p ∣ v j, ((p : ℝ) - 1 - 1) := by
    rw [Fin.prod_univ_succAbove _ m]
    simp
  have hexp : yCoeffTwo W m M y (Fin.insertNth m 1 v) ^ 2 /
      ∏ i, ∏ᵖ p ∣ (Fin.insertNth m 1 v : Fin (n + 1) → ℕ) i, ((p : ℝ) - 1 - 1) =
      (∏ j, ((∏ᵖ p ∣ v j, ((p : ℝ) - 1 - 1)) * (v j : ℝ) ^ 2 /
        (Nat.totient (v j) : ℝ) ^ 4)) * U ^ 2 := by
    rw [yCoeffTwo_insertNth_one m M y hvs, hprodG, hU, mul_pow, mul_pow, ← hZ,
      ← Finset.prod_pow, hΦ, ← Finset.prod_pow, mul_div_right_comm, ← Finset.prod_div_distrib]
    rw [mul_comm (Z ^ 2), ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := (hφ j).ne'
    have h2 := (hG j).ne'
    have h3 := hμ j
    field_simp
    linear_combination (v j : ℝ) ^ 2 * h3
  rw [hexp]
  have hle : ∏ j, (1 : ℝ) / Nat.totient (v j) ≤
      ∏ j, ((∏ᵖ p ∣ v j, ((p : ℝ) - 1 - 1)) * (v j : ℝ) ^ 2 /
        (Nat.totient (v j) : ℝ) ^ 4) := by
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    have h1 := totient_pow_three_le hW2 (hvs.squarefree j) (hvs.coprime_W j)
    have h2 := hφ j
    rw [div_le_div_iff₀ h2 (by positivity), one_mul]
    calc (Nat.totient (v j) : ℝ) ^ 4 = (Nat.totient (v j) : ℝ) ^ 3 * Nat.totient (v j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2.le
  have hw0 : 0 ≤ ∏ j, (1 : ℝ) / Nat.totient (v j) := Finset.prod_nonneg fun j _ => by positivity
  calc _ ≤ (∏ j, (1 : ℝ) / Nat.totient (v j)) * U ^ 2 := mul_le_mul_of_nonneg_left hU2 hw0
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg U)

/-- **Size of `y^{(m)}`.** -/
private theorem abs_yCoeffTwo_le {W n M : ℕ} (hW2 : 2 ∣ W) (m : Fin (n + 1))
    {y : (Fin (n + 1) → ℕ) → ℝ} {B : ℝ} (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r)
    (hB : ∀ r, |y r| ≤ B) (hM : 1 ≤ M) (r : Fin (n + 1) → ℕ) :
    |yCoeffTwo W m M y r| ≤ B * sqfreeTotientSum W M * (1 + sqfreeTotientSqTail W M) ^ n := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hA0 : 0 ≤ sqfreeTotientSum W M := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  have hT0 : 0 ≤ sqfreeTotientSqTail W M := Finset.sum_nonneg fun s _ => sq_nonneg _
  have hRHS : 0 ≤ B * sqfreeTotientSum W M * (1 + sqfreeTotientSqTail W M) ^ n := by positivity
  by_cases hr : IsSieveTuple W r ∧ r m = 1
  swap
  · unfold yCoeffTwo
    rw [ite_eq_right hr, abs_zero]; exact hRHS
  obtain ⟨hrs, hrm⟩ := hr
  set v := Fin.removeNth m r with hvdef
  have hrv : r = Fin.insertNth m 1 v := by
    have := Fin.insertNth_self_removeNth m r
    rw [hrm] at this
    exact this.symm
  have hvs : IsSieveTuple W v := by rw [hrv] at hrs; exact hrs.of_insertNth.1
  by_cases hrB : r ∈ tupleBox (n + 1) M
  swap
  · have : innerSum m M y r = 0 := by
      unfold innerSum
      refine Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hrB ?_
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hai := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp ha) i)
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hrs.ne_zero i),
        (Nat.le_of_dvd hai.1 (h i)).trans hai.2⟩
    unfold yCoeffTwo
    rw [ite_eq_left ⟨hrs, hrm⟩, this, mul_zero, abs_zero]; exact hRHS
  have hv : v ∈ tupleBox n M :=
    Fintype.mem_piFinset.mpr fun j => (Fintype.mem_piFinset.mp hrB) (m.succAbove j)
  have hest := abs_innerSum_mul_sub_le m hy hB hv hvs hM
  have hls := abs_lineSum_le m M hy hB v
  have hφ : ∀ j, (0 : ℝ) < Nat.totient (v j) := fun j => by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hvs.ne_zero j))
  have hG : ∀ j, 0 < ∏ᵖ p ∣ v j, ((p : ℝ) - 1 - 1) := fun j => by
    rw [prodPrimeFactors_apply (hvs.ne_zero j)]
    refine Finset.prod_pos fun p hp => ?_
    have := three_le_of_mem_primeFactors hW2 (hvs.coprime_W j) hp
    linarith
  have hμ : ∀ j, |((ArithmeticFunction.moebius (v j) : ℤ) : ℝ)| = 1 := fun j => by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (hvs.squarefree j)
  rw [hrv, yCoeffTwo_insertNth_one m M y hvs, abs_mul, Finset.abs_prod]
  set Z := innerSum m M y (Fin.insertNth m 1 v) with hZ
  set s := ∏ j, ((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) with hs
  have hs1 : |s| = 1 := by
    rw [hs, Finset.abs_prod]; exact Finset.prod_eq_one fun j _ => hμ j
  set Φ := ∏ j, (Nat.totient (v j) : ℝ) ^ 2 with hΦ
  have hΦ0 : 0 < Φ := Finset.prod_pos fun j _ => pow_pos (hφ j) 2
  have hU : |Z * Φ| ≤ B * sqfreeTotientSum W M * (1 + sqfreeTotientSqTail W M) ^ n := by
    have h1 : |Z * Φ| ≤ |Z * Φ - s * lineSum m M y v| + |s * lineSum m M y v| := by
      have := abs_add_le (Z * Φ - s * lineSum m M y v) (s * lineSum m M y v)
      rwa [sub_add_cancel] at this
    rw [abs_mul s, hs1, one_mul] at h1
    calc |Z * Φ| ≤ _ := h1
      _ ≤ B * sqfreeTotientSum W M * ((1 + sqfreeTotientSqTail W M) ^ n - 1) +
          B * sqfreeTotientSum W M := add_le_add hest hls
      _ = _ := by ring
  refine le_trans ?_ hU
  rw [abs_mul, abs_of_pos hΦ0, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
  rw [abs_mul, abs_mul, hμ j, one_mul, abs_of_pos (hG j), Nat.abs_cast]
  exact prodPrimeFactors_sub_two_mul_self_le hW2 (hvs.squarefree j) (hvs.coprime_W j)

/-- **`mainTermTwo` as the quadratic form dual to `y^{(m)}`.** -/
private theorem mainTermTwo_eq_sum_dualCoeff {W k : ℕ} (hW2 : 2 ∣ W) (F : (Fin k → ℝ) → ℝ) (R : ℝ)
    (m : Fin k) :
    mainTermTwo W F R m = ∑ d ∈ tupleBox k ⌊R⌋₊, ∑ e ∈ tupleBox k ⌊R⌋₊,
      (if CrossCoprime d e then
        dualCoeff W (fun p => (p : ℝ) - 1) ⌊R⌋₊ (yCoeffTwo W m ⌊R⌋₊ (yCoeff W F R)) d *
          dualCoeff W (fun p => (p : ℝ) - 1) ⌊R⌋₊ (yCoeffTwo W m ⌊R⌋₊ (yCoeff W F R)) e /
            ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), ((p : ℝ) - 1) else 0) := by
  unfold mainTermTwo
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  rw [dualCoeff_yCoeffTwo hW2 m _ (fun r => isSieveTuple_of_yCoeff_ne_zero),
    dualCoeff_yCoeffTwo hW2 m _ (fun r => isSieveTuple_of_yCoeff_ne_zero),
    ← lamCoeff_eq_dualCoeff, ← lamCoeff_eq_dualCoeff]
  by_cases hC : CrossCoprime d e
  swap
  · rw [ite_eq_right (fun h => hC h.2.2), ite_eq_right hC]
  rw [ite_eq_left hC]
  by_cases hdm : d m = 1
  swap
  · rw [ite_eq_right (fun h => hdm h.1), ite_eq_right hdm, zero_mul, zero_div]
  by_cases hem : e m = 1
  swap
  · rw [ite_eq_right (fun h => hem h.2.1), ite_eq_right hem, mul_zero, zero_div]
  rw [ite_eq_left ⟨hdm, hem, hC⟩, ite_eq_left hdm, ite_eq_left hem]
  by_cases hd : lamCoeff W F R d = 0
  · simp [hd]
  by_cases he : lamCoeff W F R e = 0
  · simp [he]
  have hds := isSieveTuple_of_lamCoeff_ne_zero hd
  have hes := isSieveTuple_of_lamCoeff_ne_zero he
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prodPrimeFactors_sub_one (squarefree_lcm (hds.squarefree i) (hes.squarefree i))]

/-- **Lower bound for `mainTermTwo` by line sums.** -/
private theorem mainTermTwo_ge_sum_lineSum {W n : ℕ} (hW2 : 2 ∣ W)
    (F : (Fin (n + 1) → ℝ) → ℝ) {B : ℝ} (hB : ∀ x, |F x| ≤ B) {R : ℝ} (hR : 1 ≤ R)
    (m : Fin (n + 1)) :
    ∑ v ∈ tupleBox n ⌊R⌋₊, (if IsSieveTuple W v then (∏ j, (1 : ℝ) / Nat.totient (v j)) *
        (lineSum m ⌊R⌋₊ (yCoeff W F R) v ^ 2 - 2 * (B * sqfreeTotientSum W ⌊R⌋₊) ^ 2 *
          ((1 + sqfreeTotientSqTail W ⌊R⌋₊) ^ n - 1)) else 0) -
      (B * sqfreeTotientSum W ⌊R⌋₊ * (1 + sqfreeTotientSqTail W ⌊R⌋₊) ^ n) ^ 2 *
        ((∑ u ∈ Finset.Icc 1 ⌊R⌋₊, dualWeight W (fun p => (p : ℝ) - 1) u) ^ n *
          ((1 + ∑ u ∈ Finset.Icc 2 ⌊R⌋₊, dualWeight W (fun p => (p : ℝ) - 1) u ^ 2) ^
            ((n + 1) * (n + 1)) - 1)) ≤
      mainTermTwo W F R m := by
  classical
  set M := ⌊R⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hR)
  have hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → (1 : ℝ) < (fun p : ℕ => (p : ℝ) - 1) p := by
    intro p hp hpW
    have hp2 : p ≠ 2 := by rintro rfl; exact hpW hW2
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast h3
    simp only
    linarith
  have hy : ∀ r, yCoeff W F R r ≠ 0 → IsSieveTuple W r := fun r => isSieveTuple_of_yCoeff_ne_zero
  have hyB := abs_yCoeff_le (W := W) hB R
  set y₂ := yCoeffTwo W m M (yCoeff W F R) with hy₂
  have hy₂s : ∀ r, y₂ r ≠ 0 → IsSieveTuple W r ∧ r m = 1 := by
    intro r hr
    by_contra h
    exact hr (ite_eq_right h)
  have hdiag := abs_sum_dualCoeff_mul_sub_diag_le (c := fun p : ℕ => (p : ℝ) - 1) hc M
    (Finset.univ.erase m) (y := y₂) (fun r hr => (hy₂s r hr).1)
    (fun r hr i hi => by
      have : i = m := by simpa using hi
      rw [this]; exact (hy₂s r hr).2) (abs_yCoeffTwo_le hW2 m hy hyB hM1)
  rw [mainTermTwo_eq_sum_dualCoeff hW2]
  rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at hdiag
  have hlow : ∑ v ∈ tupleBox n M, (if IsSieveTuple W v then (∏ j, (1 : ℝ) / Nat.totient (v j)) *
        (lineSum m M (yCoeff W F R) v ^ 2 - 2 * (B * sqfreeTotientSum W M) ^ 2 *
          ((1 + sqfreeTotientSqTail W M) ^ n - 1)) else 0) ≤
      ∑ r ∈ tupleBox (n + 1) M, y₂ r ^ 2 /
        ∏ i, ∏ᵖ p ∣ r i, ((p : ℝ) - 1 - 1) := by
    have hG0 : ∀ r, 0 ≤ y₂ r ^ 2 / ∏ i, ∏ᵖ p ∣ r i, ((p : ℝ) - 1 - 1) := by
      intro r
      by_cases hr : y₂ r = 0
      · simp [hr]
      · exact div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ =>
          ((hy₂s r hr).1.prodPrimeFactors_pos hc i).le)
    rw [sum_tupleBox_succ m]
    refine Finset.sum_le_sum fun v hv => ?_
    have hsingle := Finset.single_le_sum (f := fun b => y₂ (Fin.insertNth m b v) ^ 2 /
      ∏ i, ∏ᵖ p ∣ (Fin.insertNth m b v : Fin (n + 1) → ℕ) i, ((p : ℝ) - 1 - 1))
      (fun b _ => hG0 _) (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩ : 1 ∈ Finset.Icc 1 M)
    refine le_trans ?_ hsingle
    split_ifs with hvs
    · exact inv_totient_mul_le_sq_yCoeffTwo_div hW2 m hy hyB hv hvs hM1
    · exact hG0 _
  have h1 := (abs_le.mp hdiag).1
  linarith

/-- **Logarithms of a tuple with an inserted coordinate.** -/
private theorem log_insertNth_div {n : ℕ} (m : Fin (n + 1)) (b : ℕ) (v : Fin n → ℕ) (ℓ : ℝ) :
    (fun i => Real.log ((Fin.insertNth m b v : Fin (n + 1) → ℕ) i) / ℓ) =
      (Fin.insertNth m (Real.log b / ℓ) fun j => Real.log (v j) / ℓ : Fin (n + 1) → ℝ) := by
  funext i
  refine Fin.succAboveCases m ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.insertNth_apply_succAbove]

/-- The weighted sum of a profile over the lines in the direction `m`. -/
private noncomputable def profileLineSum (W : ℕ) {n : ℕ} (m : Fin (n + 1))
    (F : (Fin (n + 1) → ℝ) → ℝ) (R : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 1 ⌊R⌋₊, sqfreeWeight W b * F (Fin.insertNth m (Real.log b / Real.log R) y)

private theorem abs_profileLineSum_le (W : ℕ) {n : ℕ} (m : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
    {B : ℝ} (hB : ∀ x, |F x| ≤ B) (R : ℝ) (y : Fin n → ℝ) :
    |profileLineSum W m F R y| ≤ B * sqfreeTotientSum W ⌊R⌋₊ := by
  unfold profileLineSum sqfreeTotientSum
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_of_nonneg (sqfreeWeight_nonneg W b), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (sqfreeWeight_nonneg W b)

/-- **Dropping the coprimality of the coordinate `m`.** For a sieve tuple `v`, the line sum of
`y_r = F(log r / log R)` differs from the weighted sum of `F` on the line by at most
`B A_W(R) ∑_j ∑_{p ∣ vⱼ} 1/(p - 1)`. -/
private theorem abs_profileLineSum_sub_lineSum_le {W n : ℕ} (m : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℝ} {B : ℝ} (hB : ∀ x, |F x| ≤ B) (R : ℝ) {v : Fin n → ℕ}
    (hv : IsSieveTuple W v) :
    |profileLineSum W m F R (fun j => Real.log (v j) / Real.log R) -
        lineSum m ⌊R⌋₊ (yCoeff W F R) v| ≤
      B * sqfreeTotientSum W ⌊R⌋₊ * ∑ j, ∑ p ∈ (v j).primeFactors, 1 / ((p : ℝ) - 1) := by
  classical
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set M := ⌊R⌋₊ with hM
  have hpt : ∀ b ∈ Finset.Icc 1 M, |sqfreeWeight W b *
      F (Fin.insertNth m (Real.log b / Real.log R) fun j => Real.log (v j) / Real.log R) -
        yCoeff W F R (Fin.insertNth m b v) / Nat.totient b| ≤
      B * ∑ j, ∑ p ∈ (v j).primeFactors, if p ∣ b then sqfreeWeight W b else 0 := by
    intro b _
    have hnn : ∀ j, ∀ p ∈ (v j).primeFactors, 0 ≤ if p ∣ b then sqfreeWeight W b else 0 :=
      fun j p _ => by
        split_ifs
        · exact sqfreeWeight_nonneg W b
        · exact le_rfl
    have hS0 : 0 ≤ ∑ j, ∑ p ∈ (v j).primeFactors, if p ∣ b then sqfreeWeight W b else 0 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun p hp => hnn j p hp
    unfold yCoeff
    by_cases hs : IsSieveTuple W (Fin.insertNth m b v : Fin (n + 1) → ℕ)
    · have hb := hs.of_insertNth
      have hw : sqfreeWeight W b = 1 / Nat.totient b := by
        unfold sqfreeWeight; rw [ite_eq_left ⟨hb.2.1, hb.2.2.1⟩]
      rw [ite_eq_left hs, log_insertNth_div]
      have : sqfreeWeight W b * F (Fin.insertNth m (Real.log b / Real.log R) fun j =>
          Real.log (v j) / Real.log R) - F (Fin.insertNth m (Real.log b / Real.log R) fun j =>
          Real.log (v j) / Real.log R) / Nat.totient b = 0 := by rw [hw]; ring
      rw [this, abs_zero]
      exact mul_nonneg hB0 hS0
    · rw [ite_eq_right hs, zero_div, sub_zero, abs_mul, abs_of_nonneg (sqfreeWeight_nonneg W b),
        mul_comm]
      refine mul_le_mul (hB _) ?_ (sqfreeWeight_nonneg W b) hB0
      by_cases hw : sqfreeWeight W b = 0
      · rw [hw]; simp
      have hb : Squarefree b ∧ Nat.Coprime b W := by
        by_contra h
        exact hw (ite_eq_right h)
      have hnc : ¬ Nat.Coprime b (∏ j, v j) := fun h => hs (hv.insertNth m hb.1 hb.2 h)
      obtain ⟨p, hp, hpb, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      obtain ⟨j, -, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpv
      have hpmem : p ∈ (v j).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpj, hv.ne_zero j⟩
      have h1 := Finset.single_le_sum (f := fun p => if p ∣ b then sqfreeWeight W b else 0)
        (hnn j) hpmem
      rw [ite_eq_left hpb] at h1
      exact h1.trans (Finset.single_le_sum (f := fun j => ∑ p ∈ (v j).primeFactors,
        if p ∣ b then sqfreeWeight W b else 0) (fun j _ => Finset.sum_nonneg fun p hp => hnn j p hp)
        (Finset.mem_univ j))
  unfold profileLineSum lineSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← Finset.sum_filter, mul_one_div]
  exact sum_sqfreeWeight_dvd_le (Nat.prime_of_mem_primeFactors hp)

/-- **Mean of `∑_{p ∣ vⱼ} 1/(p - 1)`.** Over the sieve tuples `v` in the box,
`∑_v (∏ 1/φ(vⱼ)) ∑_j ∑_{p ∣ vⱼ} 1/(p - 1) ≤ n T_W(M) A_W(M)^n`. -/
private theorem sum_inv_totient_mul_sum_primeFactors_le (W n M : ℕ) :
    ∑ v ∈ tupleBox n M, (if IsSieveTuple W v then (∏ j, (1 : ℝ) / Nat.totient (v j)) *
        ∑ j, ∑ p ∈ (v j).primeFactors, 1 / ((p : ℝ) - 1) else 0) ≤
      n * sqfreeTotientSqTail W M * sqfreeTotientSum W M ^ n := by
  classical
  set A := sqfreeTotientSum W M with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  set Ps := (Finset.Icc 2 M).filter (fun p => p.Prime ∧ Nat.Coprime p W) with hPs
  have hpr : ∀ p ∈ Ps, (0 : ℝ) < (p : ℝ) - 1 := fun p hp => by
    rw [hPs, Finset.mem_filter] at hp
    have : (1 : ℝ) < p := by exact_mod_cast hp.2.1.one_lt
    linarith
  have hpt : ∀ v ∈ tupleBox n M, (if IsSieveTuple W v then (∏ j, (1 : ℝ) / Nat.totient (v j)) *
        ∑ j, ∑ p ∈ (v j).primeFactors, 1 / ((p : ℝ) - 1) else 0) ≤
      ∑ j, ∑ p ∈ Ps, 1 / ((p : ℝ) - 1) *
        ((∏ i, sqfreeWeight W (v i)) * if p ∣ v j then 1 else 0) := by
    intro v hv
    have hw0 : 0 ≤ ∏ i, sqfreeWeight W (v i) :=
      Finset.prod_nonneg fun i _ => sqfreeWeight_nonneg W _
    have hnn : ∀ j, ∀ p ∈ Ps, 0 ≤ 1 / ((p : ℝ) - 1) *
        ((∏ i, sqfreeWeight W (v i)) * if p ∣ v j then 1 else 0) := fun j p hp => by
      have := hpr p hp
      refine mul_nonneg (by positivity) (mul_nonneg hw0 ?_)
      split_ifs <;> norm_num
    split_ifs with hvs
    · have hweq : ∏ j, (1 : ℝ) / Nat.totient (v j) = ∏ i, sqfreeWeight W (v i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold sqfreeWeight
        rw [ite_eq_left ⟨hvs.squarefree i, hvs.coprime_W i⟩]
      rw [hweq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      have hsub : (v j).primeFactors ⊆ Ps := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hvj := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hv) j)
        rw [hPs, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hpp.two_le, (Nat.le_of_mem_primeFactors hp).trans hvj.2⟩, hpp,
          Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) (hvs.coprime_W j)⟩
      calc ∑ p ∈ (v j).primeFactors, (∏ i, sqfreeWeight W (v i)) * (1 / ((p : ℝ) - 1))
          = ∑ p ∈ (v j).primeFactors, 1 / ((p : ℝ) - 1) *
            ((∏ i, sqfreeWeight W (v i)) * if p ∣ v j then 1 else 0) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp)]
            ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn j p hp
    · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun p hp => hnn j p hp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hstep : ∀ j : Fin n, ∀ p ∈ Ps, ∑ v ∈ tupleBox n M, ((∏ i, sqfreeWeight W (v i)) *
      if p ∣ v j then (1 : ℝ) else 0) ≤ A ^ n / ((p : ℝ) - 1) := by
    intro j p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp0 := hpr p hp
    have h1 : ∀ v : Fin n → ℕ, (∏ i, sqfreeWeight W (v i)) * (if p ∣ v j then (1 : ℝ) else 0) =
        ∏ i, (sqfreeWeight W (v i) * if i = j then (if p ∣ v i then 1 else 0) else 1) := by
      intro v
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite_eq' Finset.univ j (fun i => if p ∣ v i then (1 : ℝ) else 0),
        ite_eq_left (Finset.mem_univ j)]
    simp_rw [h1]
    rw [tupleBox, ← Finset.prod_univ_sum (t := fun _ => Finset.Icc 1 M)
      (f := fun i b => sqfreeWeight W b * if i = j then (if p ∣ b then 1 else 0) else 1)]
    calc ∏ i, ∑ b ∈ Finset.Icc 1 M, sqfreeWeight W b *
          (if i = j then (if p ∣ b then 1 else 0) else 1)
        ≤ ∏ i, (A * if i = j then 1 / ((p : ℝ) - 1) else 1) := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun b _ =>
            mul_nonneg (sqfreeWeight_nonneg W b) (by split_ifs <;> norm_num)) fun i _ => ?_
          split_ifs
          · have h2 := sum_sqfreeWeight_dvd_le (W := W) (M := M) hpp
            rw [Finset.sum_filter] at h2
            rw [mul_one_div]
            refine le_trans (le_of_eq ?_) h2
            exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
          · simp only [mul_one]
            exact le_rfl
      _ = A ^ n / ((p : ℝ) - 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_ite_eq' Finset.univ j (fun _ => 1 / ((p : ℝ) - 1)),
            ite_eq_left (Finset.mem_univ j), mul_one_div]
  have hPsT : ∑ p ∈ Ps, (1 / ((p : ℝ) - 1)) ^ 2 ≤ sqfreeTotientSqTail W M :=
    sum_inv_sub_one_sq_le_sqfreeTotientSqTail W M
  calc ∑ j, ∑ v ∈ tupleBox n M, ∑ p ∈ Ps, 1 / ((p : ℝ) - 1) *
        ((∏ i, sqfreeWeight W (v i)) * if p ∣ v j then 1 else 0)
      ≤ ∑ _j : Fin n, ∑ p ∈ Ps, A ^ n * (1 / ((p : ℝ) - 1)) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← Finset.mul_sum]
        have hp0 := hpr p hp
        calc _ ≤ 1 / ((p : ℝ) - 1) * (A ^ n / ((p : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left (hstep j p hp) (by positivity)
          _ = A ^ n * (1 / ((p : ℝ) - 1)) ^ 2 := by ring
    _ = n * (A ^ n * ∑ p ∈ Ps, (1 / ((p : ℝ) - 1)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ n * (A ^ n * sqfreeTotientSqTail W M) := by gcongr
    _ = _ := by ring

/-- **Lower bound for `mainTermTwo` by sums of the profile over lines.** -/
private theorem mainTermTwo_ge_sum_profileLineSum {W n : ℕ} (hW2 : 2 ∣ W)
    (F : (Fin (n + 1) → ℝ) → ℝ) {B : ℝ} (hB : ∀ x, |F x| ≤ B) {R : ℝ} (hR : 1 ≤ R)
    (m : Fin (n + 1)) :
    ∑ v ∈ tupleBox n ⌊R⌋₊, (∏ j, sqfreeWeight W (v j)) *
        profileLineSum W m F R (fun j => Real.log (v j) / Real.log R) ^ 2 -
      (B * sqfreeTotientSum W ⌊R⌋₊) ^ 2 * sqfreeTotientSum W ⌊R⌋₊ ^ n *
        ((n * n + 2 * n) * sqfreeTotientSqTail W ⌊R⌋₊ +
          2 * ((1 + sqfreeTotientSqTail W ⌊R⌋₊) ^ n - 1)) -
      (B * sqfreeTotientSum W ⌊R⌋₊ * (1 + sqfreeTotientSqTail W ⌊R⌋₊) ^ n) ^ 2 *
        ((∑ u ∈ Finset.Icc 1 ⌊R⌋₊, dualWeight W (fun p => (p : ℝ) - 1) u) ^ n *
          ((1 + ∑ u ∈ Finset.Icc 2 ⌊R⌋₊, dualWeight W (fun p => (p : ℝ) - 1) u ^ 2) ^
            ((n + 1) * (n + 1)) - 1)) ≤
      mainTermTwo W F R m := by
  classical
  have hmain := mainTermTwo_ge_sum_lineSum hW2 F hB hR m
  have hU7a := abs_sum_yCoeff_sq_sub_le (k := n) W (profileLineSum W m F R)
    (abs_profileLineSum_le W m hB R) R
  have hρ := sum_inv_totient_mul_sum_primeFactors_le W n ⌊R⌋₊
  set M := ⌊R⌋₊ with hM
  set A := sqfreeTotientSum W M with hA
  set T := sqfreeTotientSqTail W M with hT
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun s _ => sq_nonneg _
  set τ := (1 + T) ^ n - 1 with hτ
  have hτ0 : 0 ≤ τ := by
    have : 1 ≤ (1 + T) ^ n := one_le_pow₀ (by linarith)
    linarith
  set t : (Fin n → ℕ) → (Fin n → ℝ) := fun v j => Real.log (v j) / Real.log R with ht
  set ρ : (Fin n → ℕ) → ℝ := fun v => ∑ j, ∑ p ∈ (v j).primeFactors, 1 / ((p : ℝ) - 1) with hρdef
  set Q := (B * A) ^ 2 with hQ
  have hpt : ∀ v ∈ tupleBox n M,
      yCoeff W (profileLineSum W m F R) R v ^ 2 / ∏ j, (Nat.totient (v j) : ℝ) -
        2 * Q * (if IsSieveTuple W v then (∏ j, (1 : ℝ) / Nat.totient (v j)) * ρ v else 0) -
        2 * Q * τ * ∏ j, sqfreeWeight W (v j) ≤
      if IsSieveTuple W v then (∏ j, (1 : ℝ) / Nat.totient (v j)) *
        (lineSum m M (yCoeff W F R) v ^ 2 - 2 * Q * τ) else 0 := by
    intro v _
    by_cases hvs : IsSieveTuple W v
    · rw [ite_eq_left hvs, ite_eq_left hvs]
      have hweq : ∏ j, sqfreeWeight W (v j) = ∏ j, (1 : ℝ) / Nat.totient (v j) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold sqfreeWeight
        rw [ite_eq_left ⟨hvs.squarefree i, hvs.coprime_W i⟩]
      have hw0 : 0 ≤ ∏ j, (1 : ℝ) / Nat.totient (v j) :=
        Finset.prod_nonneg fun j _ => by positivity
      have hy : yCoeff W (profileLineSum W m F R) R v = profileLineSum W m F R (t v) := by
        unfold yCoeff
        rw [ite_eq_left hvs]
      have h1 := abs_profileLineSum_sub_lineSum_le m hB R hvs
      have h2 := abs_profileLineSum_le W m hB R (t v)
      rw [← hM, ← hA] at h1 h2
      set f := profileLineSum W m F R (t v) with hf
      set ls := lineSum m M (yCoeff W F R) v with hls
      have hsq : f ^ 2 - 2 * Q * ρ v ≤ ls ^ 2 := by
        have h3 : |2 * f * (f - ls)| ≤ 2 * Q * ρ v := by
          rw [abs_mul, abs_mul, abs_two]
          calc 2 * |f| * |f - ls| ≤ 2 * (B * A) * (B * A * ρ v) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1 (abs_nonneg _) ?_
                exact mul_nonneg (by norm_num) (le_trans (abs_nonneg _) h2)
            _ = 2 * Q * ρ v := by rw [hQ]; ring
        have h4 := (abs_le.mp h3).2
        nlinarith [sq_nonneg (f - ls)]
      rw [hy, hweq]
      have h5 : f ^ 2 / ∏ j, (Nat.totient (v j) : ℝ) =
          (∏ j, (1 : ℝ) / Nat.totient (v j)) * f ^ 2 := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]; ring
      rw [h5]
      have h6 := mul_le_mul_of_nonneg_left hsq hw0
      linarith
    · rw [ite_eq_right hvs, ite_eq_right hvs]
      have hy : yCoeff W (profileLineSum W m F R) R v = 0 := by
        unfold yCoeff; rw [ite_eq_right hvs]
      rw [hy]
      have : 0 ≤ 2 * Q * τ * ∏ j, sqfreeWeight W (v j) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => sqfreeWeight_nonneg W _)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
        sub_zero, zero_sub]
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_tupleBox_prod n M (sqfreeWeight W)] at hsum
  have h7 := (abs_le.mp hU7a).1
  have h8 : 2 * Q * ∑ v ∈ tupleBox n M, (if IsSieveTuple W v then
      (∏ j, (1 : ℝ) / Nat.totient (v j)) * ρ v else 0) ≤ 2 * Q * (n * T * A ^ n) :=
    mul_le_mul_of_nonneg_left hρ (by positivity)
  have h9 : ∑ n ∈ Finset.Icc 1 M, sqfreeWeight W n = A := rfl
  rw [h9] at hsum
  have h10 : Q * A ^ n * ((n * n + 2 * n) * T + 2 * τ) =
      Q * (n * n) * T * A ^ n + 2 * Q * (n * T * A ^ n) + 2 * Q * τ * A ^ n := by ring
  rw [h10]
  linarith

/-- **The tail of `∑ 1/g(s)²` is small.** For `W = ∏_{p ≤ D₀} p` with `D₀ ≥ 5`,
`∑_{2 ≤ s ≤ M} 1/g(s)² ≤ 16/D₀` over squarefree `s` coprime to `W`, `g(s) = ∏_{p ∣ s} (p - 2)`. -/
private theorem sum_dualWeight_sq_primorial_le {D₀ : ℕ} (hD₀ : 5 ≤ D₀) (M : ℕ) :
    ∑ s ∈ Finset.Icc 2 M, dualWeight (primorial D₀) (fun p => (p : ℝ) - 1) s ^ 2 ≤ 16 / D₀ := by
  classical
  have hW2 : 2 ∣ primorial D₀ := (Nat.prime_two.dvd_primorial_iff).mpr (by omega)
  have hD' : (5 : ℝ) ≤ D₀ := by exact_mod_cast hD₀
  set x : ℕ → ℝ := fun p => 4 * (1 / ((p : ℝ) - 1) ^ 2) with hx
  have hx0 : ∀ p, 0 ≤ x p := fun p => by positivity
  have h1 := sum_rough_squarefree_prod_le D₀ M hx0
  have h2 : ∑ p ∈ (Finset.Icc 1 M).filter (fun p => p.Prime ∧ D₀ < p), x p ≤
      4 / ((D₀ : ℝ) - 1) := by
    rw [← Finset.mul_sum]
    have := sum_primes_inv_sub_one_sq_le (by omega : 2 ≤ D₀) M
    calc _ ≤ 4 * (1 / ((D₀ : ℝ) - 1)) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by ring
  have h3 : ∑ s ∈ Finset.Icc 2 M, dualWeight (primorial D₀) (fun p => (p : ℝ) - 1) s ^ 2 ≤
      ∑ s ∈ (Finset.Icc 2 M).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D₀)),
        ∏ p ∈ s.primeFactors, x p := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun s _ => ?_
    unfold dualWeight
    split_ifs with hs
    · rw [prodPrimeFactors_apply hs.1.ne_zero, div_pow, one_pow, ← Finset.prod_pow, one_div,
        ← Finset.prod_inv_distrib]
      refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
      · positivity
      · have h3 := three_le_of_mem_primeFactors hW2 hs.2 hp
        simp only [hx]
        rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (pow_pos (by linarith) 2)
          (pow_pos (by linarith) 2)]
        nlinarith
    · simp
  set E := ∑ p ∈ (Finset.Icc 1 M).filter (fun p => p.Prime ∧ D₀ < p), x p with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun p _ => hx0 p
  have hE1 : E ≤ 1 := h2.trans (by rw [div_le_one (by linarith)]; linarith)
  have h4 : Real.exp E - 1 ≤ 2 * E := by
    have := Real.abs_exp_sub_one_le (x := E) (by rw [abs_of_nonneg hE0]; exact hE1)
    rw [abs_of_nonneg hE0] at this
    exact (le_abs_self _).trans this
  calc _ ≤ _ := h3
    _ ≤ Real.exp E - 1 := h1
    _ ≤ 2 * E := h4
    _ ≤ 2 * (4 / ((D₀ : ℝ) - 1)) := by gcongr
    _ ≤ 16 / D₀ := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
        linarith

/-- **`∑ 1/g(u)` against `∑ 1/φ(u)`.** For `W` even, over squarefree `u ≤ M` coprime to `W`,
`∑ 1/g(u) ≤ (∑ 1/φ(u)) (1 + ∑_{u ≥ 2} 1/g(u)²)`, `g(u) = ∏_{p ∣ u} (p - 2)`. -/
private theorem sum_dualWeight_le {W : ℕ} (hW2 : 2 ∣ W) {M : ℕ} (hM : 1 ≤ M) :
    ∑ u ∈ Finset.Icc 1 M, dualWeight W (fun p => (p : ℝ) - 1) u ≤
      sqfreeTotientSum W M *
        (1 + ∑ u ∈ Finset.Icc 2 M, dualWeight W (fun p => (p : ℝ) - 1) u ^ 2) := by
  classical
  set wg : ℕ → ℝ := dualWeight W (fun p => (p : ℝ) - 1) with hwg
  have hwg0 : ∀ u, 0 ≤ wg u := by
    refine dualWeight_nonneg fun p hp hpW => ?_
    have hp2 : p ≠ 2 := by rintro rfl; exact hpW hW2
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast h3
    linarith
  have hA0 : 0 ≤ sqfreeTotientSum W M := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  have hle : ∀ u, sqfreeWeight W u ≤ wg u := by
    intro u
    simp only [hwg]
    unfold sqfreeWeight dualWeight
    split_ifs with hu
    · rw [← prodPrimeFactors_sub_one hu.1, prodPrimeFactors_apply hu.1.ne_zero,
        prodPrimeFactors_apply hu.1.ne_zero]
      have hpos : 0 < ∏ p ∈ u.primeFactors, ((p : ℝ) - 1 - 1) := Finset.prod_pos fun p hp => by
        have := three_le_of_mem_primeFactors hW2 hu.2 hp
        linarith
      refine one_div_le_one_div_of_le hpos ?_
      refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => by linarith
      have := three_le_of_mem_primeFactors hW2 hu.2 hp
      linarith
    · exact le_rfl
  have hexp : ∀ u ∈ Finset.Icc 1 M, wg u ≤
      ∑ d ∈ Finset.Icc 1 M, if d ∣ u then wg d * sqfreeWeight W u else 0 := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    by_cases hus : Squarefree u ∧ Nat.Coprime u W
    · have h1 : wg u = sqfreeWeight W u * ∏ p ∈ u.primeFactors, (1 + 1 / ((p : ℝ) - 1 - 1)) := by
        simp only [hwg]
        unfold dualWeight sqfreeWeight
        rw [ite_eq_left hus, ite_eq_left hus, ← prodPrimeFactors_sub_one hus.1,
          prodPrimeFactors_apply hus.1.ne_zero, prodPrimeFactors_apply hus.1.ne_zero,
          one_div, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have h3 := three_le_of_mem_primeFactors hW2 hus.2 hp
        have h4 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h5 : (p : ℝ) - 1 - 1 ≠ 0 := by linarith
        field_simp
        ring
      have h2 : ∏ p ∈ u.primeFactors, (1 + 1 / ((p : ℝ) - 1 - 1)) =
          ∑ S ∈ u.primeFactors.powerset, wg (∏ p ∈ S, p) := by
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mem_powerset] at hS
        have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
        have hdvd : ∏ p ∈ S, p ∣ u := Finset.prod_primes_dvd u (fun p hp => (hSp p hp).prime)
          fun p hp => Nat.dvd_of_mem_primeFactors (hS hp)
        simp only [hwg]
        unfold dualWeight
        rw [ite_eq_left ⟨hus.1.squarefree_of_dvd hdvd, Nat.Coprime.coprime_dvd_left hdvd hus.2⟩,
          prodPrimeFactors_apply (Finset.prod_ne_zero_iff.mpr fun p hp => (hSp p hp).ne_zero),
          Nat.primeFactors_prod hSp, Finset.prod_div_distrib, Finset.prod_const_one]
      have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p)
          (u.primeFactors.powerset : Set (Finset ℕ)) := by
        intro S hS S' hS' h
        rw [Finset.mem_coe, Finset.mem_powerset] at hS hS'
        have h3 : ∀ S : Finset ℕ, S ⊆ u.primeFactors → (∏ p ∈ S, p).primeFactors = S :=
          fun S hS => Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
        rw [← h3 S hS, ← h3 S' hS']
        exact congrArg Nat.primeFactors h
      rw [h1, h2, ← Finset.sum_image (f := wg) hinj, Finset.mul_sum, ← Finset.sum_filter]
      calc ∑ d ∈ u.primeFactors.powerset.image (fun S => ∏ p ∈ S, p), sqfreeWeight W u * wg d
          ≤ ∑ d ∈ (Finset.Icc 1 M).filter (fun d => d ∣ u), sqfreeWeight W u * wg d := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ =>
              mul_nonneg (sqfreeWeight_nonneg W u) (hwg0 d)
            intro d hd
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
            rw [Finset.mem_powerset] at hS
            have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
            have hdvd : ∏ p ∈ S, p ∣ u := Finset.prod_primes_dvd u (fun p hp => (hSp p hp).prime)
              fun p hp => Nat.dvd_of_mem_primeFactors (hS hp)
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨Finset.prod_pos fun p hp => (hSp p hp).pos,
              (Nat.le_of_dvd hu.1 hdvd).trans hu.2⟩, hdvd⟩
        _ = _ := Finset.sum_congr rfl fun d _ => mul_comm _ _
    · have : wg u = 0 := ite_eq_right hus
      rw [this]
      refine Finset.sum_nonneg fun d _ => ?_
      split_ifs
      · exact mul_nonneg (hwg0 d) (sqfreeWeight_nonneg W u)
      · exact le_rfl
  calc ∑ u ∈ Finset.Icc 1 M, wg u
      ≤ ∑ u ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M,
          (if d ∣ u then wg d * sqfreeWeight W u else 0) := Finset.sum_le_sum hexp
    _ = ∑ d ∈ Finset.Icc 1 M, wg d *
          ∑ u ∈ (Finset.Icc 1 M).filter (fun u => d ∣ u), sqfreeWeight W u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ d ∈ Finset.Icc 1 M, sqfreeTotientSum W M * wg d ^ 2 := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 := (Finset.mem_Icc.mp hd).1
        calc wg d * ∑ u ∈ (Finset.Icc 1 M).filter (fun u => d ∣ u), sqfreeWeight W u
            ≤ wg d * (sqfreeWeight W d * sqfreeTotientSum W M) :=
              mul_le_mul_of_nonneg_left (sum_sqfreeWeight_multiples_le hd1) (hwg0 d)
          _ ≤ wg d * (wg d * sqfreeTotientSum W M) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hle d) hA0) (hwg0 d)
          _ = sqfreeTotientSum W M * wg d ^ 2 := by ring
    _ = sqfreeTotientSum W M * (1 + ∑ u ∈ Finset.Icc 2 M, wg u ^ 2) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl,
          Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        have : wg 1 = 1 := dualWeight_one W _
        rw [this, one_pow]
        rfl

/-- **`J_k^{(m)}` through the marginal profile.** -/
private theorem maynardJ_eq_integral_marginal {n : ℕ} (m : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : IsLipschitzProfile (n + 1) F) :
    maynardJ (n + 1) m F = ∫ y in Set.Icc (0 : Fin n → ℝ) 1,
      (∫ t in (0 : ℝ)..1, F (Fin.insertNth m t y)) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := (hF.marginal m).exists_bound
  set F' : (Fin n → ℝ) → ℝ := fun y => ∫ t in (0 : ℝ)..1, F (Fin.insertNth m t y) with hF'
  have hmeas : Measurable fun x : Fin (n + 1) → ℝ => F' (Fin.removeNth m x) ^ 2 := by
    refine ((hF.marginal m).measurable.comp ?_).pow_const 2
    exact Measurable.of_eval fun j => measurable_pi_apply (m.succAbove j)
  have h1 := integral_integral_insertNth m hmeas (C := B ^ 2) fun x => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
  have h2 : maynardJ (n + 1) m F =
      ∫ x in Set.Icc (0 : Fin (n + 1) → ℝ) 1, F' (Fin.removeNth m x) ^ 2 := by
    unfold maynardJ
    refine congrArg _ (funext fun x => ?_)
    simp only [hF', Fin.insertNth_removeNth]
  rw [h2, ← h1]
  refine congrArg _ (funext fun y => ?_)
  simp [hF']

/-- **Lower bound for the sum of the profile over lines.** For a Lipschitz profile `F` and
`ε > 0`, eventually in `R`,
`(J_k^{(m)}(F) - ε) (φ(W)/W · log R)^{n+2} ≤ ∑_v (∏ μ(vⱼ)² 1_{(vⱼ, W) = 1} / φ(vⱼ)) f(v)²`, where
`f(v)` is the weighted sum of `F` over the line through `log v / log R`. -/
private theorem eventually_sum_profileLineSum_sq_ge {W : ℕ} (hW : 0 < W) {n : ℕ} (m : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℝ} (hF : IsLipschitzProfile (n + 1) F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, (maynardJ (n + 1) m F - ε) *
        ((Nat.totient W : ℝ) / W * Real.log R) ^ (n + 2) ≤
      ∑ v ∈ tupleBox n ⌊R⌋₊, (∏ j, sqfreeWeight W (v j)) *
        profileLineSum W m F R (fun j => Real.log (v j) / Real.log R) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := (hF.marginal m).exists_bound
  set F' : (Fin n → ℝ) → ℝ := fun y => ∫ t in (0 : ℝ)..1, F (Fin.insertNth m t y) with hF'
  obtain ⟨C, hC⟩ := exists_abs_sqfreeTotientSum_sub_le hW
  set c : ℝ := (Nat.totient W : ℝ) / W with hc
  have hc0 : 0 < c := by
    have h1 : 0 < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
    have h2 : (0 : ℝ) < W := by exact_mod_cast hW
    positivity
  obtain ⟨K, hK0, hK⟩ := exists_abs_sum_profile_insertNth_sub_le (sqfreeWeight W) hc0
    (fun M hM => hC M hM) hF m
  have hlim := tendsto_sum_prod_mul_profile (sqfreeWeight W) (sqfreeWeight_nonneg W) hc0
    (fun M hM => hC M hM) (fun y => F' y ^ 2) (hF.marginal m).sq
  rw [← maynardJ_eq_integral_marginal m hF] at hlim
  set J := maynardJ (n + 1) m F with hJ
  have hratio := (tendsto_sum_div_log hc0 (fun M hM => hC M hM)).pow n
  rw [one_pow] at hratio
  have hlog : Tendsto (fun R : ℝ => c * Real.log R) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc0
  filter_upwards [hlim.eventually (lt_mem_nhds (show J - ε / 2 < J by linarith)),
    hratio.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)), eventually_ge_atTop (2 : ℝ),
    hlog.eventually (eventually_ge_atTop (8 * B * K / ε)),
    hlog.eventually (eventually_gt_atTop 0)] with R h1 h2 hR h3 hcl
  set cl := c * Real.log R with hcl'
  set A := ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, sqfreeWeight W u with hA
  have hclp : 0 < cl ^ n := pow_pos hcl n
  rw [lt_div_iff₀ hclp] at h1
  rw [div_pow, div_lt_iff₀ hclp] at h2
  set t : (Fin n → ℕ) → (Fin n → ℝ) := fun v j => Real.log (v j) / Real.log R with ht
  have hpt : ∀ v ∈ tupleBox n ⌊R⌋₊, (∏ j, sqfreeWeight W (v j)) * (cl ^ 2 * F' (t v) ^ 2) -
      2 * cl * B * K * ∏ j, sqfreeWeight W (v j) ≤
      (∏ j, sqfreeWeight W (v j)) * profileLineSum W m F R (t v) ^ 2 := by
    intro v _
    have hw0 : 0 ≤ ∏ j, sqfreeWeight W (v j) :=
      Finset.prod_nonneg fun j _ => sqfreeWeight_nonneg W _
    have h4 := hK R hR (t v)
    change |profileLineSum W m F R (t v) - cl * F' (t v)| ≤ K at h4
    set f := profileLineSum W m F R (t v) with hf
    have h5 : |2 * (cl * F' (t v)) * (f - cl * F' (t v))| ≤ 2 * cl * B * K := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hcl]
      calc 2 * (cl * |F' (t v)|) * |f - cl * F' (t v)| ≤ 2 * (cl * B) * K := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hB _) hcl.le) (by norm_num)) h4 (abs_nonneg _)
              (by positivity)
        _ = 2 * cl * B * K := by ring
    have h6 := (abs_le.mp h5).1
    have h7 : cl ^ 2 * F' (t v) ^ 2 - 2 * cl * B * K ≤ f ^ 2 := by
      nlinarith [sq_nonneg (f - cl * F' (t v))]
    have h8 := mul_le_mul_of_nonneg_left h7 hw0
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_tupleBox_prod n ⌊R⌋₊ (sqfreeWeight W)] at hsum
  have h9 : ∑ v ∈ tupleBox n ⌊R⌋₊, (∏ j, sqfreeWeight W (v j)) * (cl ^ 2 * F' (t v) ^ 2) =
      cl ^ 2 * ∑ v ∈ tupleBox n ⌊R⌋₊, (∏ j, sqfreeWeight W (v j)) * F' (t v) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h9] at hsum
  refine le_trans ?_ hsum
  have h10 : cl ^ 2 * ((J - ε / 2) * cl ^ n) ≤
      cl ^ 2 * ∑ v ∈ tupleBox n ⌊R⌋₊, (∏ j, sqfreeWeight W (v j)) * F' (t v) ^ 2 :=
    mul_le_mul_of_nonneg_left h1.le (sq_nonneg _)
  have h11 : 2 * cl * B * K * A ^ n ≤ ε / 2 * cl ^ (n + 2) := by
    rw [div_le_iff₀ hε] at h3
    calc 2 * cl * B * K * A ^ n ≤ 2 * cl * B * K * (2 * cl ^ n) := by gcongr
      _ = (8 * B * K) * (cl * cl ^ n) / 2 := by ring
      _ ≤ (cl * ε) * (cl * cl ^ n) / 2 := by gcongr
      _ = ε / 2 * cl ^ (n + 2) := by ring
  have h12 : (J - ε) * cl ^ (n + 2) = cl ^ 2 * ((J - ε / 2) * cl ^ n) - ε / 2 * cl ^ (n + 2) := by
    ring
  rw [h12]
  linarith

/-- **Lower bound for the main term of the prime-weighted sum.** For a Lipschitz profile `F`, a
coordinate `m` and `ε > 0`, if `D₀` is large enough then, for `W = ∏_{p ≤ D₀} p` and all large `R`,
`(J_k^{(m)}(F) - ε) (φ(W)/W · log R)^{k+1}` is at most `mainTermTwo W F R m`. -/
theorem exists_mainTermTwo_ge {k : ℕ} (F : (Fin k → ℝ) → ℝ) (hF : IsLipschitzProfile k F)
    (m : Fin k) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀₀ : ℕ, ∀ D₀ ≥ D₀₀, ∀ᶠ R : ℝ in atTop,
      (maynardJ k m F - ε) *
          ((Nat.totient (primorial D₀) : ℝ) / primorial D₀ * Real.log R) ^ (k + 1) ≤
        mainTermTwo (primorial D₀) F R m := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := m.pos; omega⟩
  obtain ⟨B, hB0, hB⟩ := hF.exists_bound
  -- the error terms
  set err : ℝ → ℝ := fun x => B ^ 2 * 2 * ((n * n + 2 * n) * x + 2 * ((1 + x) ^ n - 1)) +
    B ^ 2 * 2 * ((1 + x) ^ (3 * n) * ((1 + x) ^ ((n + 1) * (n + 1)) - 1)) with herr
  have herr0 : Tendsto (fun D : ℕ => err (16 / (D : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ => (16 : ℝ) / D) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 16
    have h2 : Continuous err := by
      simp only [herr]
      fun_prop
    have h3 := (h2.tendsto 0).comp h1
    have h4 : err 0 = 0 := by simp [herr]
    rw [h4] at h3
    exact h3
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp
    (herr0.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  refine ⟨max D₁ 5, fun D₀ hD₀ => ?_⟩
  have hD₀1 : D₁ ≤ D₀ := le_trans (le_max_left _ _) hD₀
  have hD₀5 : 5 ≤ D₀ := le_trans (le_max_right _ _) hD₀
  have herrD := hD₁ D₀ hD₀1
  set W := primorial D₀ with hWdef
  have hW : 0 < W := primorial_pos D₀
  have hW2 : 2 ∣ W := (Nat.prime_two.dvd_primorial_iff).mpr (by omega)
  have hlow := eventually_sum_profileLineSum_sq_ge hW m hF (show 0 < ε / 2 by positivity)
  have hApow := eventually_sqfreeTotientSum_pow_le hW (n + 2)
  have hc0 : 0 < (Nat.totient W : ℝ) / W := by
    have h1 : 0 < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
    have h2 : (0 : ℝ) < W := by exact_mod_cast hW
    positivity
  filter_upwards [hlow, hApow, eventually_ge_atTop (2 : ℝ),
    (Real.tendsto_log_atTop.const_mul_atTop hc0).eventually (eventually_gt_atTop 0)]
    with R h1 h2 hR hcl
  set cl := (Nat.totient W : ℝ) / W * Real.log R with hcl'
  have hmain := mainTermTwo_ge_sum_profileLineSum hW2 F hB (show (1 : ℝ) ≤ R by linarith) m
  have hM1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hTg := sum_dualWeight_sq_primorial_le hD₀5 ⌊R⌋₊
  have hT := sqfreeTotientSqTail_primorial_le (by omega : 2 ≤ D₀) ⌊R⌋₊
  have hAg := sum_dualWeight_le hW2 hM1
  set M := ⌊R⌋₊ with hM
  set A := sqfreeTotientSum W M with hA
  set T := sqfreeTotientSqTail W M with hT'
  set Ag := ∑ u ∈ Finset.Icc 1 M, dualWeight W (fun p => (p : ℝ) - 1) u with hAg'
  set Tg := ∑ u ∈ Finset.Icc 2 M, dualWeight W (fun p => (p : ℝ) - 1) u ^ 2 with hTg'
  have hD₀r : (5 : ℝ) ≤ D₀ := by exact_mod_cast hD₀5
  set x : ℝ := 16 / (D₀ : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hTx : T ≤ x := hT.trans (by rw [hx]; gcongr; norm_num)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun s _ => sq_nonneg _
  have hTg0 : 0 ≤ Tg := Finset.sum_nonneg fun s _ => sq_nonneg _
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  have hAg0 : 0 ≤ Ag := by
    refine Finset.sum_nonneg fun u _ => dualWeight_nonneg (fun p hp hpW => ?_) u
    have hp2 : p ≠ 2 := by rintro rfl; exact hpW hW2
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast h3
    linarith
  have hcln : 0 < cl ^ (n + 2) := pow_pos hcl _
  -- first error
  have hpow1 : ∀ j : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ x → 0 ≤ (1 + s) ^ j - 1 ∧
      (1 + s) ^ j - 1 ≤ (1 + x) ^ j - 1 := by
    intro j s hs0 hsx
    have h3 : 1 ≤ (1 + s) ^ j := one_le_pow₀ (by linarith)
    have h4 : (1 + s) ^ j ≤ (1 + x) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
    exact ⟨by linarith, by linarith⟩
  have hE1 : (B * A) ^ 2 * A ^ n * ((n * n + 2 * n) * T + 2 * ((1 + T) ^ n - 1)) ≤
      B ^ 2 * 2 * ((n * n + 2 * n) * x + 2 * ((1 + x) ^ n - 1)) * cl ^ (n + 2) := by
    have h3 := hpow1 n T hT0 hTx
    calc (B * A) ^ 2 * A ^ n * ((n * n + 2 * n) * T + 2 * ((1 + T) ^ n - 1))
        = B ^ 2 * A ^ (n + 2) * ((n * n + 2 * n) * T + 2 * ((1 + T) ^ n - 1)) := by ring
      _ ≤ B ^ 2 * (2 * cl ^ (n + 2)) * ((n * n + 2 * n) * x + 2 * ((1 + x) ^ n - 1)) := by
          have h4 : 0 ≤ (n * n + 2 * n) * T + 2 * ((1 + T) ^ n - 1) :=
            add_nonneg (by positivity) (by linarith [h3.1])
          have h5 : (n * n + 2 * n) * T + 2 * ((1 + T) ^ n - 1) ≤
              (n * n + 2 * n) * x + 2 * ((1 + x) ^ n - 1) := by
            have : ((n : ℝ) * n + 2 * n) * T ≤ (n * n + 2 * n) * x := by gcongr
            linarith [h3.2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (sq_nonneg B)) h5 h4 (by positivity)
      _ = _ := by ring
  have hE2 : (B * A * (1 + T) ^ n) ^ 2 * (Ag ^ n * ((1 + Tg) ^ ((n + 1) * (n + 1)) - 1)) ≤
      B ^ 2 * 2 * ((1 + x) ^ (3 * n) * ((1 + x) ^ ((n + 1) * (n + 1)) - 1)) * cl ^ (n + 2) := by
    have h3 := hpow1 ((n + 1) * (n + 1)) Tg hTg0 hTg
    have h4 : Ag ^ n ≤ A ^ n * (1 + x) ^ n := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hAg0 (hAg.trans ?_) n
      exact mul_le_mul_of_nonneg_left (by linarith) hA0
    have h5 : (1 + T) ^ n ≤ (1 + x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h6 : 0 ≤ (1 + T) ^ n := by positivity
    calc (B * A * (1 + T) ^ n) ^ 2 * (Ag ^ n * ((1 + Tg) ^ ((n + 1) * (n + 1)) - 1))
        ≤ (B * A * (1 + x) ^ n) ^ 2 *
          ((A ^ n * (1 + x) ^ n) * ((1 + x) ^ ((n + 1) * (n + 1)) - 1)) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left h5 (by positivity)) 2)
            (mul_le_mul h4 h3.2 h3.1 (by positivity))
            (mul_nonneg (pow_nonneg hAg0 n) h3.1) (by positivity)
      _ = B ^ 2 * A ^ (n + 2) * ((1 + x) ^ (3 * n) * ((1 + x) ^ ((n + 1) * (n + 1)) - 1)) := by
          ring
      _ ≤ B ^ 2 * (2 * cl ^ (n + 2)) *
          ((1 + x) ^ (3 * n) * ((1 + x) ^ ((n + 1) * (n + 1)) - 1)) := by
          have h7 : 0 ≤ (1 + x) ^ ((n + 1) * (n + 1)) - 1 := h3.1.trans h3.2
          have h8 : 0 ≤ (1 + x) ^ (3 * n) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg B))
            (mul_nonneg h8 h7)
      _ = _ := by ring
  have hE : err x * cl ^ (n + 2) ≤ ε / 2 * cl ^ (n + 2) :=
    mul_le_mul_of_nonneg_right herrD.le hcln.le
  simp only [herr] at hE
  have hfin : (maynardJ (n + 1) m F - ε) * cl ^ (n + 2) =
      (maynardJ (n + 1) m F - ε / 2) * cl ^ (n + 2) - ε / 2 * cl ^ (n + 2) := by ring
  change (maynardJ (n + 1) m F - ε) * cl ^ (n + 2) ≤ _
  rw [hfin]
  refine le_trans ?_ hmain
  linarith

end MathlibExt.NumberTheory.MaynardSieve
