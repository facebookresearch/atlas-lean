/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.Burgess.FourthAverage
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.LinearCombination

/-!
# The shift average in the Burgess argument

For prime multipliers excluding the prime divisors of the level, count
collisions of reduced shifts. Combine the second moment of the multiplicities
with the fourth moment of complete character sums.
-/

open Finset

namespace DirichletCharacter

variable {q : ℕ}

private noncomputable def shiftPoint (x : ZMod q) (a i : ℕ) :=
  (a : ZMod q)⁻¹ * (x + i)

private lemma shiftPoint_mul {a : ℕ} (ha : a.Coprime q) (x : ZMod q) (i : ℕ) :
    a * shiftPoint x a i = x + i := by
  rw [shiftPoint, ← mul_assoc, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr ha),
    one_mul]

private lemma collision_eq {a b H i j i' j' : ℕ} {x : ZMod q}
    (ha : a.Coprime q) (hb : b.Coprime q) (hab : a ≤ b) (hq : 2 * b * H < q)
    (hi : i < H) (hj : j < H) (hi' : i' < H) (hj' : j' < H)
    (h : shiftPoint x a i = shiftPoint x b j) (h' : shiftPoint x a i' = shiftPoint x b j') :
    b * i + a * j' = b * i' + a * j := by
  have he {u v} (hh : shiftPoint x a u = shiftPoint x b v) :
      (b : ZMod q) * (x + u) = a * (x + v) := by
    rw [← shiftPoint_mul ha x u, ← shiftPoint_mul hb x v, hh, mul_left_comm]
  have hc : b * i + a * j' ≡ b * i' + a * j [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    linear_combination he h - he h'
  have hlt {u v : ℕ} (hu : u < H) (hv : v < H) : b * u + a * v < q := by
    apply lt_of_le_of_lt _ hq
    rw [two_mul, add_mul]
    gcongr
  exact hc.eq_of_lt_of_lt (hlt hi hj') (hlt hi' hj)

private lemma collisions_lt (x : ZMod q) {a b H : ℕ} (ha : a.Prime) (hb : b.Prime)
    (haq : a.Coprime q) (hbq : b.Coprime q) (hab : a < b) (hq : 2 * b * H < q) :
    (∑ i ∈ range H, ∑ j ∈ range H,
      if shiftPoint x a i = shiftPoint x b j then 1 else 0) ≤ H / b + 1 := by
  rw [← sum_product', sum_boole, ← card_range (H / b + 1)]
  apply card_le_card_of_injOn (fun z => z.2 / b)
  · rintro ⟨i, j⟩ hz
    have hj := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj.le))
  rintro ⟨i, j⟩ h ⟨i', j'⟩ h' hd
  obtain ⟨hij, he⟩ := mem_filter.mp h
  obtain ⟨hij', he'⟩ := mem_filter.mp h'
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  obtain ⟨hi', hj'⟩ := mem_product.mp hij'
  have hl := collision_eq haq hbq hab.le hq (mem_range.mp hi) (mem_range.mp hj)
    (mem_range.mp hi') (mem_range.mp hj') he he'
  have hmod : a * j' ≡ a * j [MOD b] := by
    have hx : (↑(b * i + a * j') : ZMod b) = ↑(b * i' + a * j) := by rw [hl]
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hx
  have heq := hmod.cancel_left_of_coprime ((Nat.coprime_primes hb ha).mpr hab.ne').gcd_eq_one
  change j / b = j' / b at hd
  have hjj : j = j' := (Nat.mod_add_div j b).symm.trans
    (by rw [hd, show j % b = j' % b from heq.symm, Nat.mod_add_div])
  subst j'
  exact Prod.ext (Nat.mul_left_cancel hb.pos (Nat.add_right_cancel hl)) rfl

private lemma collisions_diag (x : ZMod q) {a H : ℕ} (ha : a.Coprime q) (h : H ≤ q) :
    (∑ i ∈ range H, ∑ j ∈ range H,
      if shiftPoint x a i = shiftPoint x a j then 1 else 0) ≤ H := by
  rw [← sum_product', sum_boole]
  apply le_trans _ (card_range H).le
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ hz => (mem_product.mp (mem_filter.mp hz).1).1
  have hd (i j : ℕ) (hi : i ∈ range H) (hj : j ∈ range H)
      (he : shiftPoint x a i = shiftPoint x a j) : i = j := by
    have hm := congrArg ((a : ZMod q) * ·) he
    rw [shiftPoint_mul ha, shiftPoint_mul ha, add_right_inj] at hm
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hm).eq_of_lt_of_lt
      ((mem_range.mp hi).trans_le h) ((mem_range.mp hj).trans_le h)
  rintro ⟨i, j⟩ h₁ ⟨i', j'⟩ h₂ he
  have h₁ := mem_filter.mp h₁
  have h₂ := mem_filter.mp h₂
  simp only [mem_product] at h₁ h₂
  exact Prod.ext he ((hd i j h₁.1.1 h₁.1.2 h₁.2).symm.trans
    (he.trans (hd i' j' h₂.1.1 h₂.1.2 h₂.2)))

private lemma collision_count (x : ZMod q) {H : ℕ} {P : Finset ℕ} (hH : H ≤ q)
    (hp : ∀ a ∈ P, a.Prime ∧ a.Coprime q ∧ a ≤ H ∧ 2 * a * H < q) :
    (∑ a ∈ P, ∑ b ∈ P, ∑ i ∈ range H, ∑ j ∈ range H,
      if shiftPoint x a i = shiftPoint x b j then 1 else 0) ≤ 5 * P.card * H := by
  let W (a b : ℕ) := if a < b then H / b + 1 else 0
  have hs : (∑ a ∈ P, ∑ b ∈ P, W a b) ≤ P.card * (2 * H) := by
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro b hb
    have hsub : P.filter (· < b) ⊆ range b := fun a ha => mem_range.mpr (mem_filter.mp ha).2
    have hc := (card_le_card hsub).trans_eq (card_range b)
    unfold W
    rw [← sum_filter, sum_const, smul_eq_mul]
    apply (Nat.mul_le_mul_right _ hc).trans
    rw [mul_add, mul_one, mul_comm b]
    have := (hp b hb).2.2.1
    have := Nat.div_mul_le_self H b
    omega
  have he (a b : ℕ) (ha : a ∈ P) (hb : b ∈ P) :
      (∑ i ∈ range H, ∑ j ∈ range H,
        if shiftPoint x a i = shiftPoint x b j then 1 else 0) ≤
      W a b + W b a + (if a = b then H else 0) := by
    obtain ⟨h₁, h₂, _, h₃⟩ := hp a ha
    obtain ⟨h₄, h₅, _, h₆⟩ := hp b hb
    rcases lt_trichotomy a b with h | rfl | h
    · simpa [W, h, h.not_gt, h.ne] using collisions_lt x h₁ h₄ h₂ h₅ h h₆
    · simpa [W] using collisions_diag x h₂ hH
    rw [sum_comm]
    simp only [W, ite_eq_right h.not_gt, ite_eq_left h, ite_eq_right h.ne', add_zero, zero_add]
    simpa only [eq_comm] using collisions_lt x h₄ h₁ h₅ h₂ h h₃
  apply (sum_le_sum (fun a ha => sum_le_sum (fun b hb => he a b ha hb))).trans
  have hd : (∑ a ∈ P, ∑ b ∈ P, if a = b then H else 0) = P.card * H := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a ha => by simp [ha]
  simp only [sum_add_distrib, hd]
  rw [sum_comm (f := fun a b => W b a)]
  linarith

variable [NeZero q]

/-- If `P` is a set of primes coprime to the level `q`, with each `a ≤ H` and
`2aH < q` and with `H ≤ q`, then the sum of squared multiplicities of the
residues `(x+i)/a`, for `0 ≤ i < H` and `a ∈ P`, is at most `5 |P| H`. -/
public theorem shift_energy_le (x : ZMod q) {H : ℕ} {P : Finset ℕ} (hH : H ≤ q)
    (hp : ∀ a ∈ P, a.Prime ∧ a.Coprime q ∧ a ≤ H ∧ 2 * a * H < q) :
    ∑ z : ZMod q, (((P ×ˢ range H).filter fun ai =>
      (ai.1 : ZMod q)⁻¹ * (x + ai.2) = z).card) ^ 2 ≤ 5 * P.card * H := by
  let S := P ×ˢ range H
  let g (ai : ℕ × ℕ) := shiftPoint x ai.1 ai.2
  let N (z : ZMod q) := #(S.filter fun ai => g ai = z)
  change ∑ z, N z ^ 2 ≤ _
  have hh : ∑ z, N z ^ 2 = ∑ ai ∈ S, N (g ai) := by
    rw [← sum_fiberwise S g (fun ai => N (g ai))]
    refine sum_congr rfl fun z _ => ?_
    rw [sq]
    exact (sum_const_nat (m := N z) (fun i hi => congrArg N (mem_filter.mp hi).2)).symm
  rw [hh, sum_product]
  refine le_trans ?_ (collision_count x hH hp)
  apply le_of_eq
  refine sum_congr rfl fun a _ => ?_
  simp only [N, S, card_filter, sum_product]
  rw [sum_comm]
  simp only [g, eq_comm]

private lemma weighted_fourth {ι : Type*} [Fintype ι] (n f : ι → ℝ) (hn : ∀ i, 0 ≤ n i) :
    (∑ i, n i * f i) ^ 4 ≤ (∑ i, n i) ^ 2 * (∑ i, n i ^ 2) * ∑ i, f i ^ 4 := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (n i))
    (fun i => Real.sqrt (n i) * f i)
  simp_rw [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hn _)] at hc
  have hd := sum_mul_sq_le_sq_mul_sq univ n (fun i => f i ^ 2)
  simp_rw [← pow_mul] at hd
  calc
    _ = ((∑ i, n i * f i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, n i) * ∑ i, n i * f i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hc _
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

private lemma moment_small {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {B : ℕ} (hB : B ^ 4 ≤ q) :
    (∑ z : ZMod q, ‖∑ i ∈ range B, χ (z + i)‖ ^ 4) ≤
      92 * q * (B : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ 6 := by
  let D := (q.divisors.card : ℝ)
  have h₁ : 1 ≤ D := by
    have : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, NeZero.ne _⟩
    unfold D
    exact_mod_cast (card_pos.mpr ⟨1, this⟩ : 1 ≤ q.divisors.card)
  have h₂ : 2 ^ q.primeFactors.card ≤ D := by
    unfold D
    rw [Nat.card_divisors (NeZero.ne q)]
    norm_cast
    rw [← prod_const]
    apply prod_le_prod
    intro p hp
    obtain ⟨hp, h, hq⟩ := Nat.mem_primeFactors.mp hp
    have := hp.factorization_pos_of_dvd hq h
    omega
  have h₃ : (6 : ℝ) ^ q.primeFactors.card ≤ D ^ 3 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h₂ 3)
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₄ : (B : ℝ) ^ 2 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by
    rw [← pow_mul]; exact_mod_cast hB)
  apply (hχ.fourth_moment_le B).trans
  change _ ≤ 92 * q * (B : ℝ) ^ 2 * D ^ 6
  calc
    _ ≤ 60 * q * (B : ℝ) ^ 2 * D ^ 6 +
        32 * D ^ 3 * Real.sqrt q * (Real.sqrt q * (B : ℝ) ^ 2) * D ^ 3 := by
      apply add_le_add
      · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)
      · rw [show (B : ℝ) ^ 4 = (B : ℝ) ^ 2 * (B : ℝ) ^ 2 by ring]
        gcongr
    _ = _ := by
      linear_combination 32 * D ^ 6 * (B : ℝ) ^ 2 * Real.sq_sqrt (Nat.cast_nonneg q)

/-- Let `χ` be primitive of positive level `q`, with `B⁴ ≤ q` and `H ≤ q`.
For primes `a ∈ P` coprime to `q` with `a ≤ H` and `2aH < q`, sum the
length-`H` character sums starting at `x + a*j` over `P` and `0 ≤ j < B`.
The fourth power of the absolute value is at most
`460 |P|³ H³ q B² τ(q)⁶`, where `τ` counts positive divisors. -/
public theorem IsPrimitive.norm_shift_sum_pow_four_le {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (x : ZMod q) {H B : ℕ} {P : Finset ℕ} (hH : H ≤ q)
    (hB : B ^ 4 ≤ q) (hp : ∀ a ∈ P, a.Prime ∧ a.Coprime q ∧ a ≤ H ∧ 2 * a * H < q) :
    ‖∑ a ∈ P, ∑ j ∈ range B, ∑ i ∈ range H, χ (x + a * j + i)‖ ^ 4 ≤
      460 * (P.card : ℝ) ^ 3 * H ^ 3 * q * B ^ 2 * (q.divisors.card : ℝ) ^ 6 := by
  let S := P ×ˢ range H
  let g (ai : ℕ × ℕ) := shiftPoint x ai.1 ai.2
  let N (z) : ℝ := ((S.filter fun ai => g ai = z).card : ℝ)
  let f (z : ZMod q) := ‖∑ j ∈ range B, χ (z + j)‖
  have hn (z) : 0 ≤ N z := Nat.cast_nonneg _
  have hmass : ∑ z, N z = (P.card : ℝ) * H := by
    simpa [N, S] using sum_fiberwise S g (fun _ => (1 : ℝ))
  have henergy : ∑ z, N z ^ 2 ≤ 5 * (P.card : ℝ) * H := by
    unfold N S g shiftPoint
    exact_mod_cast shift_energy_le x hH hp
  have hsum : ‖∑ a ∈ P, ∑ j ∈ range B, ∑ i ∈ range H, χ (x + a * j + i)‖ ≤ ∑ z, N z * f z := by
    have he : ∑ z, N z * f z = ∑ ai ∈ S, f (g ai) := by
      rw [← sum_fiberwise S g (fun ai => f (g ai))]
      apply sum_congr rfl
      intro z _
      unfold N
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun ai hai => congrArg f (mem_filter.mp hai).2.symm
    rw [he, sum_product]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro a ha
    rw [sum_comm]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    have hv (j : ℕ) : χ (x + a * j + i) = χ a * χ (shiftPoint x a i + j) := by
      rw [← map_mul, mul_add, shiftPoint_mul (hp a ha).2.1]
      congr 1
      ring
    simp only [hv, ← Finset.mul_sum, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hsum 4).trans
  apply (weighted_fourth N f hn).trans
  rw [hmass]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left henergy (sq_nonneg _))
    (moment_small hχ hB) (sum_nonneg fun _ _ => by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end DirichletCharacter
