/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.FiniteImage

/-!
# Divisibility from prime operators

For a prime factor coprime to six occurring once in the index, the integral Hecke
coefficient at the smaller index is the original coefficient. At level three times
a power of two, each such step lowers the degree bound modulo two.
On reaching the zero span we halve the form and restart with the uniform bound.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open ModularForm UpperHalfPlane CongruenceSubgroup PowerSeries

local notation "Z" => PowerSeries ℤ
local notation "liftQ" => PowerSeries.map (Int.castRingHom ℂ)
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 2))

variable {N : ℕ} [NeZero N] {k : ℤ}

omit [NeZero N] in
private theorem halve_form {ε : DirichletCharacter ℂ N}
    (f : ModularForm (Gamma1 N) k) (hf : HasNebentypus ε f)
    (a : Z) (ha : qExpansion 1 f = liftQ a) (h0 : red a = 0) :
    ∃ (g : ModularForm (Gamma1 N) k) (b : Z), HasNebentypus ε g ∧ qExpansion 1 g = liftQ b ∧
      ∀ n, coeff n a = 2 * coeff n b := by
  have h (n : ℕ) : (2 : ℤ) ∣ coeff n a := by
    have he := congrArg (coeff n) h0
    rw [coeff_map, Int.coe_castRingHom, map_zero] at he
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  let b := mk (fun n => coeff n a / 2)
  have he (n : ℕ) : coeff n a = 2 * coeff n b := by
    rw [show b = _ from rfl, coeff_mk, Int.mul_ediv_cancel' (h n)]
  refine ⟨(2 : ℂ)⁻¹ • f, b, (typeSubmodule N k ε).smul_mem _ hf, ?_, he⟩
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (by simp), ha]
  ext n
  rw [coeff_smul, coeff_map, coeff_map, he, map_mul, map_ofNat, smul_eq_mul,
    inv_mul_cancel_left₀ two_ne_zero]

private theorem remove_prime {n p : ℕ} {P : Finset ℕ} (hp : p ∈ P)
    (h : ∀ q ∈ P, Nat.Prime q ∧ q.Coprime 6 ∧ q ∣ n ∧ ¬q ^ 2 ∣ n) :
    ∃ m : ℕ, n = p * m ∧ ¬p ∣ m ∧
      ∀ q ∈ P.erase p, Nat.Prime q ∧ q.Coprime 6 ∧ q ∣ m ∧ ¬q ^ 2 ∣ m := by
  obtain ⟨hpp, _, ⟨m, rfl⟩, hn⟩ := h p hp
  refine ⟨m, rfl, fun hd => hn (by rw [sq]; exact mul_dvd_mul_left _ hd), ?_⟩
  intro q hq
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
  obtain ⟨hqp, h6, hqm, hs⟩ := h q hq
  exact ⟨hqp, h6, (hqp.dvd_mul.mp hqm).resolve_left
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp hd)),
    fun hd => hs (dvd_mul_of_dvd_right hd _)⟩

private theorem divide_blocks (hk : 0 < k) (ε : DirichletCharacter ℂ N)
    (hpN : ∀ p : ℕ, p.Prime → p.Coprime 6 → ¬p ∣ N ∧ (ε p = 1 ∨ ε p = -1))
    (B : ℕ) (hB : ∀ (f : ModularForm (Gamma1 N) k) (a : Z), HasNebentypus ε f →
      qExpansion 1 f = liftQ a → red a ∈ powerSpan levelThreeSeries B)
    (j : ℕ) (f : ModularForm (Gamma1 N) k) (a : Z) (hf : HasNebentypus ε f)
    (ha : qExpansion 1 f = liftQ a) (n : ℕ) (P : Finset ℕ) (hcard : j * B ≤ P.card)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime 6 ∧ p ∣ n ∧ ¬p ^ 2 ∣ n) :
    (2 : ℤ) ^ j ∣ coeff n a := by
  induction j generalizing f a n P with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at hcard
    suffices ∀ (r : ℕ) (g : ModularForm (Gamma1 N) k) (b : Z), HasNebentypus ε g →
        qExpansion 1 g = liftQ b → red b ∈ powerSpan levelThreeSeries r →
        ∀ (m : ℕ) (S : Finset ℕ), j * B + r ≤ S.card →
        (∀ p ∈ S, Nat.Prime p ∧ p.Coprime 6 ∧ p ∣ m ∧ ¬p ^ 2 ∣ m) →
        (2 : ℤ) ^ (j + 1) ∣ coeff m b from
      this B f a hf ha (hB f a hf ha) n P hcard hs
    intro r
    induction r with
    | zero =>
      intro g b hg hb hr m S hc hS
      have h0 : red b = 0 := by simpa [powerSpan] using hr
      obtain ⟨g', b', hg', hb', he⟩ := halve_form g hg b hb h0
      rw [he, pow_succ']
      exact mul_dvd_mul_left _ (ih g' b' hg' hb' m S (by simpa using hc) hS)
    | succ r step =>
      intro g b hg hb hr m S hc hS
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      obtain ⟨hpp, h6, _⟩ := hS p hp
      obtain ⟨q, hq, hpq, hrest⟩ := remove_prime hp hS
      obtain ⟨hn, hε⟩ := hpN p hpp h6
      obtain ⟨g', b', hg', hb', he, hi⟩ := integral_hecke hk g hg b hb hpp
        (Nat.coprime_two_right.mp (h6.of_dvd_right (by decide))) hn hε
      rw [hq, ← hi q hpq]
      exact step g' b' hg' hb' (he.symm ▸ heckeModTwo_powerSpan hpp h6 r hr) q (S.erase p)
        (by rw [Finset.card_erase_of_mem hp]; omega) hrest

/-- Let `M` be a power of two and `k` a positive integer given as a natural number.
For a weight-`k` form on `Γ₁(3M)` of character induced by an integer character, suppose
its integral width-one expansion reduces to one. There is a natural `B` such that
for every natural `j`, its coefficient at any index with at least `j * B` distinct
prime factors coprime to six occurring to exponent one is divisible by `2^j`. -/
public theorem simple_prime_divisibility {M k : ℕ} [NeZero M] (ht : ∃ t : ℕ, M = 2 ^ t)
    (hk : 0 < k) (ε : DirichletCharacter ℤ (3 * M))
    (F : ModularForm (Gamma1 (3 * M)) (k : ℤ))
    (hF : HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) F)
    (A : Z) (hA : qExpansion 1 F = liftQ A) (h1 : red A = 1) :
    ∃ B : ℕ, ∀ (j n : ℕ) (P : Finset ℕ), j * B ≤ P.card →
      (∀ p ∈ P, Nat.Prime p ∧ p.Coprime 6 ∧ p ∣ n ∧ ¬p ^ 2 ∣ n) →
      (2 : ℤ) ^ j ∣ coeff n A := by
  obtain ⟨B, hB⟩ := uniform_character_span ht ε F hF A hA h1
  refine ⟨B, fun j => divide_blocks (by exact_mod_cast hk) _ ?_ B hB j F A hF hA⟩
  intro p hp h6
  have hc : p.Coprime (3 * M) := by
    obtain ⟨t, rfl⟩ := ht
    exact (h6.of_dvd_right (by decide)).mul_right
      ((h6.of_dvd_right (by decide : 2 ∣ 6)).pow_right t)
  refine ⟨hp.coprime_iff_not_dvd.mp hc, ?_⟩
  have hu := ((ZMod.isUnit_iff_coprime _ _).mpr hc).map ε
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [MulChar.ringHomComp_apply, h]

end MetaMathlibExt.RegularOverpartitionDyadicDensity
