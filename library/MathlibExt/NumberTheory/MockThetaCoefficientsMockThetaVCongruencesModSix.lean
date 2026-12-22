/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.NumberTheory.MockThetaCoefficients
public import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductPDissection
public import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductCubePDissection
public import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree
import Mathlib.RingTheory.PowerSeries.WellKnown
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.NumberTheory.QuadraticForms.SqrtNeg2Count

/-!
# Congruences modulo six for the mock theta function `v(q)`

`MetaMathlibExt.mockThetaV_congruences_mod_six` follows by counting representations
by a square plus twice a square. The character sum weights both orders of each
factor pair equally. The Euler products select one of four sign choices.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

section Helpers

open SumSquares Finset

-- Modulo two, all factors except the last one in the denominator cancel.
open scoped Classical in
private lemma term_parity (m k : ℕ) :
    ((coeff m (X ^ ((k + 1) ^ 2) * (∏ i ∈ range k, (1 + X ^ (2 * i + 1))) *
      invOfUnit (∏ i ∈ range (k + 1), (1 - X ^ (2 * i + 1))) 1 : ℤ⟦X⟧) : ℤ) : ZMod 2) =
      if ∃ t, m = (k + 1) ^ 2 + (2 * k + 1) * t then 1 else 0 := by
  let φ := Int.castRingHom (ZMod 2)
  let D : ℤ⟦X⟧ := ∏ i ∈ range (k + 1), (1 - X ^ (2 * i + 1))
  let P : ℤ⟦X⟧ := ∏ i ∈ range k, (1 + X ^ (2 * i + 1))
  let G := expand (2 * k + 1) (by omega) (PowerSeries.mk 1 : (ZMod 2)⟦X⟧)
  have hG : G * (1 - X ^ (2 * k + 1)) = 1 := by
    simpa [G] using congrArg (expand (2 * k + 1) (by omega))
      (mk_one_mul_one_sub_eq_one (ZMod 2))
  have hd : PowerSeries.map φ D = PowerSeries.map φ P * (1 - X ^ (2 * k + 1)) := by
    have hn (F : (ZMod 2)⟦X⟧) : -F = F := by
      ext i
      rw [map_neg, CharTwo.neg_eq]
    simp [D, P, prod_range_succ, map_prod, sub_eq_add_neg, hn]
  have hi : D * invOfUnit D 1 = 1 := mul_invOfUnit _ _ (by simp [D, map_prod])
  have he : PowerSeries.map φ P * PowerSeries.map φ (invOfUnit D 1) = G := by
    calc
      _ = G * (PowerSeries.map φ D * PowerSeries.map φ (invOfUnit D 1)) := by
        rw [hd, ← mul_assoc, mul_left_comm G, hG, mul_one]
      _ = G := by rw [← map_mul, hi, map_one, mul_one]
  change φ (coeff m (X ^ ((k + 1) ^ 2) * P * invOfUnit D 1)) = _
  rw [← coeff_map, map_mul (PowerSeries.map φ), map_mul (PowerSeries.map φ), mul_assoc, he,
    map_pow (PowerSeries.map φ), map_X, coeff_X_pow_mul']
  by_cases h : (k + 1) ^ 2 ≤ m
  · rw [ite_eq_left h]
    unfold G
    rw [coeff_expand, coeff_mk]
    simp only [Pi.one_apply, dvd_iff_exists_eq_mul_right]
    congr 1
    exact propext (exists_congr fun t => by omega)
  · rw [ite_eq_right h]
    symm
    exact ite_eq_right (by rintro ⟨t, ht⟩; omega)

private lemma pair_residues {a b n : ℕ} (h : a * b = 24 * n + 19) :
    a % 2 = 1 ∧ b % 4 = (a + 2) % 4 ∧ ZMod.χ₈' a = ZMod.χ₈' b := by
  have hr : a % 8 * (b % 8) % 8 = 3 := by rw [← Nat.mul_mod, h]; omega
  rw [ZMod.χ₈'_nat_eq_if_mod_eight, ZMod.χ₈'_nat_eq_if_mod_eight]
  have aux : ∀ x y : Fin 8, x.val * y.val % 8 = 3 →
      x.val % 2 = 1 ∧ y.val % 4 = (x.val + 2) % 4 ∧
      ((x.val = 1 ∨ x.val = 3) ↔ (y.val = 1 ∨ y.val = 3)) := by decide
  have hh := aux ⟨a % 8, by omega⟩ ⟨b % 8, by omega⟩ hr
  dsimp only at hh
  constructor
  · omega
  constructor
  · omega
  split_ifs <;> omega

private lemma half_sum (n : ℕ) :
    divChiNeg2Sum (24 * n + 19) =
      2 * ∑ q ∈ (24 * n + 19).divisorsAntidiagonal with q.1 < q.2, ZMod.χ₈' q.1 := by
  let s := (24 * n + 19).divisorsAntidiagonal
  have he : (∑ q ∈ s with ¬q.1 < q.2, ZMod.χ₈' q.1) =
      ∑ q ∈ s with q.1 < q.2, ZMod.χ₈' q.1 := by
    apply sum_bij (fun q _ => q.swap)
    · intro q hq
      obtain ⟨hm, hl⟩ := mem_filter.mp hq
      have hr := pair_residues (Nat.mem_divisorsAntidiagonal.mp hm).1
      exact mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hm, by simp; omega⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · intro q hq
      obtain ⟨hm, hl⟩ := mem_filter.mp hq
      exact ⟨q.swap, mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hm,
        not_lt.mpr hl.le⟩, rfl⟩
    · intro q hq
      exact (pair_residues (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hq).1).1).2.2
  rw [divChiNeg2Sum, ← Nat.sum_divisorsAntidiagonal (fun a _ => ZMod.χ₈' a),
    ← sum_filter_add_sum_filter_not s (fun q => q.1 < q.2), he, two_mul]

-- A surviving term gives 4m - 1 = (2k + 1)(2k + 3 + 4t), with the smaller factor first.
private lemma mock_count (n : ℕ) :
    2 * coeff (6 * n + 5) mockThetaV ≡ divChiNeg2Sum (24 * n + 19) [ZMOD 4] := by
  classical
  rw [half_sum]
  suffices h : coeff (6 * n + 5) mockThetaV ≡
      ∑ q ∈ (24 * n + 19).divisorsAntidiagonal with q.1 < q.2, ZMod.χ₈' q.1 [ZMOD 2] by
    unfold Int.ModEq at *
    omega
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  rw [mockThetaV, coeff_mk, map_sum,
    Int.cast_sum, Int.cast_sum]
  simp_rw [term_parity]
  rw [← sum_filter]
  symm
  apply sum_bij (fun q _ => q.1 / 2)
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨hab, _⟩, hl⟩ := h
    obtain ⟨ha, hb, _⟩ := pair_residues hab
    let k := a / 2
    let t := (b - a - 2) / 4
    have ea : a = 2 * k + 1 := by dsimp [k]; omega
    have eb : b = 2 * k + 3 + 4 * t := by dsimp [t]; omega
    rw [ea, eb] at hab
    have em : 6 * n + 5 = (k + 1) ^ 2 + (2 * k + 1) * t := by linarith
    exact mem_filter.mpr ⟨mem_range.mpr (by change k < _; nlinarith), t, em⟩
  · rintro ⟨a, b⟩ h ⟨c, d⟩ g he
    simp only [mem_filter, Nat.mem_divisorsAntidiagonal] at h g
    have ha := (pair_residues h.1.1).1
    have hc := (pair_residues g.1.1).1
    dsimp at he
    have : a = c := by omega
    subst c
    rw [mul_left_cancel₀ (show a ≠ 0 by omega) (h.1.1.trans g.1.1.symm)]
  · intro k hk
    obtain ⟨_, t, ht⟩ := mem_filter.mp hk
    refine ⟨(2 * k + 1, 2 * k + 3 + 4 * t), ?_, by dsimp; omega⟩
    simp only [mem_filter, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨by linarith, by omega⟩, by omega⟩
  · intro q h
    have ho := (pair_residues (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp h).1).1).1
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, ho, ite_eq_right (show (1 : ℕ) ≠ 0 by decide)]
    split_ifs <;> decide

private def roots (a : ℤ) : Finset ℤ := (Icc (-a) a).filter fun x => x ^ 2 = a

private lemma mem_roots {a x : ℤ} : x ∈ roots a ↔ x ^ 2 = a := by
  rw [roots, mem_filter, mem_Icc, and_iff_right_of_imp]
  intro h
  constructor <;> nlinarith [sq_nonneg (2 * x + 1), sq_nonneg (2 * x - 1)]

private lemma roots_sq {a x : ℤ} (h : x ^ 2 = a) (ha : 0 < a) :
    (roots a).card = 2 := by
  have he : roots a = {x, -x} := by
    ext y
    rw [mem_roots, ← h, sq_eq_sq_iff_eq_or_eq_neg, mem_insert, mem_singleton]
  have hx : x ≠ -x := by
    intro heq
    rw [show x = 0 by omega] at h
    norm_num at h
    omega
  simp [he, hx]

private lemma first_count (a : ℕ) :
    ((roots (24 * a + 1)).card : ℤ) ≡ 2 * coeff a (𝔣 1) [ZMOD 4] := by
  rw [qEulerProduct_one]
  by_cases h : a ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [roots_sq (x := 6 * k - 1) (by linarith [two_mul_natCast_pentagonal k])
      (by positivity), coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    rcases (neg_one_pow_eq_or ℤ k.natAbs) with he | he <;> rw [he] <;> decide
  · have he : roots (24 * a + 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [mem_roots] at hx
      have hr : x % 6 = 1 ∨ x % 6 = 5 := by
        have hm : x % 6 * (x % 6) % 6 = 1 := by rw [← Int.mul_emod, ← sq, hx]; omega
        have hb : 0 ≤ x % 6 ∧ x % 6 < 6 := by omega
        generalize x % 6 = r at *
        obtain ⟨hl, hu⟩ := hb
        interval_cases r <;> norm_num at *
      apply h
      obtain ⟨k, hk⟩ : ∃ k : ℤ, x = 6 * k - 1 ∨ x = -(6 * k - 1) := by
        rcases hr with hr | hr
        · exact ⟨(1 - x) / 6, Or.inr (by omega)⟩
        · exact ⟨(x + 1) / 6, Or.inl (by omega)⟩
      refine ⟨k, ?_⟩
      apply Nat.cast_injective (R := ℤ)
      rcases hk with hk | hk <;> rw [hk] at hx <;> linarith [two_mul_natCast_pentagonal k]
    rw [he, coeff_pentagonalSeries_eq_zero ℤ h]
    decide

private lemma second_count (b : ℕ) :
    ((roots (12 * b + 9)).card : ℤ) ≡ 2 * coeff b (𝔣 6 ^ 3) [ZMOD 4] := by
  rw [qEulerProduct_eq_expand 6 (by decide), ← map_pow, pentagonalSeries_pow_three, coeff_expand]
  by_cases h : ∃ t : ℕ, b = 6 * (t + 1).choose 2
  · obtain ⟨t, rfl⟩ := h
    have ht := two_mul_choose_two_succ t
    have hi : (2 : ℤ) * ((t + 1).choose 2 : ℕ) = (t : ℤ) * (t + 1) := by exact_mod_cast ht
    rw [roots_sq (x := 6 * t + 3) (by push_cast; linarith) (by positivity),
      ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide : 0 < 6),
      coeff_jacobiCubeSeries_triangle]
    rcases (neg_one_pow_eq_or ℤ t) with he | he <;> rw [he] <;>
      unfold Int.ModEq <;> simp <;> omega
  · have he : roots (12 * b + 9) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [mem_roots] at hx
      have hs : (x.natAbs : ℤ) ^ 2 = 12 * b + 9 := by simpa using hx
      have hr : (x.natAbs : ℤ) % 6 = 3 := by
        have hm : (x.natAbs : ℤ) % 6 * ((x.natAbs : ℤ) % 6) % 6 = 3 := by
          rw [← Int.mul_emod, ← sq, hs]; omega
        have hb : 0 ≤ (x.natAbs : ℤ) % 6 ∧ (x.natAbs : ℤ) % 6 < 6 := by omega
        generalize (x.natAbs : ℤ) % 6 = r at *
        obtain ⟨hl, hu⟩ := hb
        interval_cases r <;> norm_num at *
      let t := x.natAbs / 6
      have ht : (x.natAbs : ℤ) = 6 * (t : ℤ) + 3 := by dsimp [t]; omega
      rw [ht] at hs
      apply h
      refine ⟨t, ?_⟩
      have hi : (2 : ℤ) * ((t + 1).choose 2 : ℕ) = (t : ℤ) * (t + 1) := by
        exact_mod_cast two_mul_choose_two_succ t
      apply Nat.cast_injective (R := ℤ)
      push_cast
      linarith
    rw [he]
    split_ifs with hb
    · rw [coeff_jacobiCubeSeries_eq_zero (fun t ht =>
        h ⟨t, by rw [ht, Nat.mul_div_cancel' hb]⟩)]
      decide
    · decide

-- Reduction modulo eight and three forces the two square residues separately.
private lemma split_norm {x y : ℤ} {n : ℕ} (h : x ^ 2 + 2 * y ^ 2 = 24 * n + 19) :
    ∃ a b : ℕ, a + b = n ∧ x ^ 2 = 24 * a + 1 ∧ y ^ 2 = 12 * b + 9 := by
  have aux (z : ℤ) (m : ℤ) : z ^ 2 % m = z % m * (z % m) % m := by
    rw [← Int.mul_emod, sq]
  have hx : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    rw [aux]
    have hl : 0 ≤ x % 8 := by omega
    have hu : x % 8 < 8 := by omega
    generalize x % 8 = r at *
    interval_cases r <;> norm_num
  have h3 (z : ℤ) : z ^ 2 % 3 = 0 ∨ z ^ 2 % 3 = 1 := by
    rw [aux]
    have hl : 0 ≤ z % 3 := by omega
    have hu : z % 3 < 3 := by omega
    generalize z % 3 = r at *
    interval_cases r <;> norm_num
  have hx3 := h3 x
  have hy3 := h3 y
  have := sq_nonneg x
  have := sq_nonneg y
  refine ⟨(x ^ 2).toNat / 24, (y ^ 2).toNat / 12, ?_⟩
  omega

private def block (q : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  roots (24 * q.1 + 1) ×ˢ roots (12 * q.2 + 9)

private lemma count_blocks (n : ℕ) :
    2 * divChiNeg2Sum (24 * n + 19) = ∑ q ∈ antidiagonal n, ((block q).card : ℤ) := by
  have hm (z : ℤ × ℤ) : z ∈ (antidiagonal n).biUnion block ↔
      z.1 ^ 2 + 2 * z.2 ^ 2 = ((24 * n + 19 : ℕ) : ℤ) := by
    simp only [mem_biUnion, mem_antidiagonal, block, mem_product, mem_roots,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · rintro ⟨⟨a, b⟩, rfl, hx, hy⟩
      simp only at hx hy ⊢
      rw [hx, hy, Nat.cast_add]
      ring
    · intro h
      obtain ⟨a, b, hab, hx, hy⟩ := split_norm h
      exact ⟨(a, b), hab, hx, hy⟩
  have hd : (antidiagonal n : Set (ℕ × ℕ)).PairwiseDisjoint block := by
    intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro z ha hb
    simp only [block, mem_product, mem_roots] at ha hb
    exact hab (Prod.ext (by omega) (by omega))
  have hc := x2_add_two_sq_count (24 * n + 19) (by omega)
  rw [Fintype.card_of_subtype _ hm, card_biUnion hd, Nat.cast_sum] at hc
  exact hc.symm

-- Each root count is known modulo four and is even, so their product is known modulo eight.
private lemma block_parity (q : ℕ × ℕ) :
    ((block q).card : ℤ) ≡ 4 * (coeff q.1 (𝔣 1) * coeff q.2 (𝔣 6 ^ 3)) [ZMOD 8] := by
  rw [block, card_product, Nat.cast_mul]
  obtain ⟨u, hu⟩ := Int.modEq_iff_add_fac.mp (first_count q.1).symm
  obtain ⟨v, hv⟩ := Int.modEq_iff_add_fac.mp (second_count q.2).symm
  rw [hu, hv]
  symm
  apply Int.modEq_iff_add_fac.mpr
  exact ⟨coeff q.1 (𝔣 1) * v + coeff q.2 (𝔣 6 ^ 3) * u + 2 * u * v, by ring⟩

private lemma euler_count (n : ℕ) :
    divChiNeg2Sum (24 * n + 19) ≡ 2 * coeff n (𝔣 1 * 𝔣 6 ^ 3) [ZMOD 4] := by
  have h : 2 * divChiNeg2Sum (24 * n + 19) ≡
      4 * coeff n (𝔣 1 * 𝔣 6 ^ 3) [ZMOD 8] := by
    rw [count_blocks, coeff_mul, mul_sum]
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
    rw [Int.cast_sum, Int.cast_sum]
    exact sum_congr rfl fun q _ => (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (block_parity q)
  unfold Int.ModEq at *
  omega

variable {p : ℕ} [Fact p.Prime]

private lemma inert_residue (hp : 5 ≤ p) (hleg : legendreSym p (-18) = -1) :
    p % 8 = 5 ∨ p % 8 = 7 := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at ho
  by_contra h
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr (by omega)
  apply ((legendreSym.eq_neg_one_iff p).mp hleg)
  refine ⟨3 * x, ?_⟩
  push_cast
  linear_combination 9 * hx

private lemma even_scale (hp : 5 ≤ p) (α : ℕ) : p ^ (2 * α) % 24 = 1 := by
  have hpr : p.Prime := Fact.out
  have ho := hpr.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at ho
  have h3 : ¬3 ∣ p := by rw [Nat.dvd_prime hpr]; omega
  have hs : p ^ 2 ≡ 1 [MOD 24] := by
    change p ^ 2 % 24 = 1
    rw [sq, Nat.mul_mod]
    have aux : ∀ i : Fin 24, i.val % 2 = 1 → i.val % 3 ≠ 0 →
        i.val * i.val % 24 = 1 := by decide
    exact aux ⟨p % 24, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  rw [pow_mul]
  change (p ^ 2) ^ α ≡ 1 [MOD 24]
  simpa only [one_pow] using hs.pow α

-- Extract the entire prime power since the original index may already be divisible by p.
private lemma scale_sum (hr : p % 8 = 5 ∨ p % 8 = 7) (α N : ℕ) (hN : N ≠ 0) :
    divChiNeg2Sum (p ^ (2 * α) * N) = divChiNeg2Sum N := by
  have hpr : p.Prime := Fact.out
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hpr.ne_one
  have hc := hpr.coprime_iff_not_dvd.mpr hm
  rw [← mul_assoc, ← pow_add, divChiNeg2Sum_mul_of_coprime (hc.pow_left _),
    divChiNeg2Sum_mul_of_coprime (hc.pow_left _), divChiNeg2Sum_prime_pow_inert hpr hr,
    divChiNeg2Sum_prime_pow_inert hpr hr]
  simp [Nat.even_iff]

private lemma progression (m P : ℕ) (hP : P % 24 = 1) :
    let k := 6 * m + (19 * P + 1) / 4
    coeff k mockThetaV ≡ 0 [ZMOD 3] ∧
    2 * coeff k mockThetaV ≡ divChiNeg2Sum (24 * m + 19 * P) [ZMOD 4] := by
  let r := m + 19 * (P / 24)
  have hk : 6 * m + (19 * P + 1) / 4 = 6 * r + 5 := by dsimp [r]; omega
  have he : 24 * m + 19 * P = 24 * r + 19 := by dsimp [r]; omega
  dsimp only
  rw [hk, he]
  exact ⟨mockThetaV_coeff_six_mul_add_five_mod_three r, mock_count r⟩

end Helpers

/-- **Infinite family of congruences modulo 6 for $v(q)$.** Let $P_v(n)$ be the coefficient of
$q^n$ in the eighth-order mock theta function $v(q)$, and for $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Let $p \ge 5$ be a prime whose Legendre symbol
$\left(\frac{-18}{p}\right)$ equals $-1$, and let $\alpha \ge 0$ be an integer. Then for every
$n \ge 0$, $P_v\bigl(6 p^{2\alpha} n + (19 p^{2\alpha} + 1)/4\bigr)$ is congruent modulo $6$ to
the coefficient of $q^n$ in $3 f_1 f_6^3$. Moreover, for every $n \ge 0$ and every $j$ with
$1 \le j \le p - 1$,
$P_v\bigl(6 p^{2\alpha+2} n + 6 p^{2\alpha+1} j + (19 p^{2\alpha+2} + 1)/4\bigr) \equiv 0 \pmod 6$.

The divisions by $4$ are exact since $p^2 \equiv 1 \pmod 8$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 2 (iii), Equations (23) and (24)
(`integers-2025-A72-thm-2`). -/
public theorem mockThetaV_congruences_mod_six (p α : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-18) = -1) :
    (∀ i, coeff (6 * p ^ (2 * α) * i + (19 * p ^ (2 * α) + 1) / 4) mockThetaV ≡
      coeff i (3 * 𝔣 1 * 𝔣 6 ^ 3) [ZMOD 6]) ∧
    ∀ j n, 1 ≤ j → j ≤ p - 1 →
      coeff (6 * p ^ (2 * α + 2) * n + 6 * p ^ (2 * α + 1) * j +
        (19 * p ^ (2 * α + 2) + 1) / 4) mockThetaV ≡ 0 [ZMOD 6]
    := by
  have hr := inert_residue hp hleg
  constructor
  · intro i
    obtain ⟨h3, h4⟩ := progression (p ^ (2 * α) * i) _ (even_scale hp α)
    rw [show 24 * (p ^ (2 * α) * i) + 19 * p ^ (2 * α) =
      p ^ (2 * α) * (24 * i + 19) by ring, scale_sum hr α _ (by omega)] at h4
    have he := euler_count i
    rw [mul_assoc 6, mul_assoc 3, coeff_ofNat_mul]
    unfold Int.ModEq at *
    omega
  · intro j n hj hjp
    have hpr : p.Prime := Fact.out
    have hnd : ¬p ∣ 24 * j := by
      intro h
      rcases hpr.dvd_mul.mp h with h | h
      · have h2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
        have h3 : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
        rw [show 24 = 2 ^ 3 * 3 by decide] at h
        exact (hpr.dvd_mul.mp h).elim (fun hd => h2 (hpr.dvd_of_dvd_pow hd)) h3
      · exact (Nat.le_of_dvd hj h).not_gt (by omega)
    have hc : p.Coprime (p * (24 * n + 19) + 24 * j) := by
      rw [hpr.coprime_iff_not_dvd, Nat.dvd_add_right (dvd_mul_right p (24 * n + 19))]
      exact hnd
    have hP : p ^ (2 * α + 2) % 24 = 1 := by
      rw [← show 2 * (α + 1) = 2 * α + 2 by ring]
      exact even_scale hp _
    obtain ⟨h3, h4⟩ := progression (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * j) _ hP
    rw [show 24 * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * j) + 19 * p ^ (2 * α + 2) =
        p ^ (2 * α + 1) * (p * (24 * n + 19) + 24 * j) by ring,
      SumSquares.divChiNeg2Sum_mul_of_coprime (hc.pow_left _),
      SumSquares.divChiNeg2Sum_prime_pow_inert hpr hr,
      ite_eq_right (by simp), zero_mul] at h4
    rw [mul_assoc 6, mul_assoc 6, ← mul_add]
    unfold Int.ModEq at *
    omega

end

end MetaMathlibExt
