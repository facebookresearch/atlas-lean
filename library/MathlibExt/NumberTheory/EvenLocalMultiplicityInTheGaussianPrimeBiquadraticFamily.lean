/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib

/-! # Place counts in a family of biquadratic fields -/

namespace MetaMathlibExt

open Finset

private theorem intUnit {p : ℕ} [Fact p.Prime] (a : ℤ) (h : (a : ZMod p) ≠ 0) :
    IsUnit (a : ℤ_[p]) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]
  exact h

private theorem oddSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) (h : (a : ZMod p) ≠ 0) :
    IsSquare (a : ℚ_[p]) ↔ IsSquare (a : ZMod p) := by
  let u := (intUnit a h).unit
  have hu : (u : ℤ_[p]) = a := IsUnit.unit_spec _
  simpa only [zpow_zero, one_mul, hu, PadicInt.coe_intCast, map_intCast,
    show Even (0 : ℤ) by decide, true_and] using Padic.isSquare_zpow_mul_iff_of_ne_two hp 0 u

private theorem dySquare (a : ℤ) (h : (a : ZMod 2) ≠ 0) :
    IsSquare (a : ℚ_[2]) ↔ (a : ZMod 8) = 1 := by
  let u := (intUnit a h).unit
  have hu : (u : ℤ_[2]) = a := IsUnit.unit_spec _
  simpa only [zpow_zero, one_mul, hu, PadicInt.coe_intCast, map_intCast,
    show Even (0 : ℤ) by decide, true_and] using Padic.isSquare_two_zpow_mul_iff 0 u

private noncomputable def num (F : Type*) [Field F] (q : ℕ) : ℕ := by
  classical
    exact
    1 + (if IsSquare (-1 : F) then 1 else 0) + (if IsSquare (q : F) then 1 else 0) +
      (if IsSquare (-(q : F)) then 1 else 0)

private theorem dy (q : ℕ) (ho : q % 2 = 1) :
    num ℚ_[2] q = if q % 8 = 1 ∨ q % 8 = 7 then 2 else 1 := by
  classical
  have ne : (q : ZMod 2) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (by omega)
  have a := dySquare (-1) (by decide); have b := dySquare (q : ℤ) (by exact_mod_cast ne)
  have c := dySquare (-(q : ℤ)) (by push_cast; exact neg_ne_zero.mpr ne)
  push_cast at a b c
  have v := ZMod.val_natCast 8 q
  have eq : ((q : ZMod 8) = 1 ↔ q % 8 = 1) ∧ (-(q : ZMod 8) = 1 ↔ q % 8 = 7) := by
    rw [← v]
    exact (by decide : ∀ x : ZMod 8, (x = 1 ↔ x.val = 1) ∧ (-x = 1 ↔ x.val = 7)) _
  simp only [num, a, b, c, eq.1, eq.2, show (-1 : ZMod 8) ≠ 1 by decide, ite_false, add_zero]
  split_ifs <;> omega

private theorem ram (q : ℕ) [Fact q.Prime] (odd : q ≠ 2) :
    num ℚ_[q] q = if q % 4 = 1 then 2 else 1 := by
  classical
  have a := oddSquare odd (-1) (by simp); push_cast at a
  have B := Padic.isSquare_zpow_mul_iff_of_ne_two (p := q) odd 1 (1 : ℤ_[q]ˣ)
  have C := Padic.isSquare_zpow_mul_iff_of_ne_two (p := q) odd 1 (-1 : ℤ_[q]ˣ)
  have nb : ¬IsSquare (q : ℚ_[q]) := by simpa using B
  have nc : ¬IsSquare (-(q : ℚ_[q])) := by simpa using C
  have ho := (Fact.out (p := q.Prime)).eq_two_or_odd.resolve_left odd
  rw [num, ite_eq_right nb, ite_eq_right nc, a, FiniteField.isSquare_neg_one_iff, ZMod.card]
  split_ifs <;> omega

open Classical in
private theorem good (q p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hne : ¬p ∣ q) :
    num ℚ_[p] q = if IsSquare (-1 : ZMod p) ∧ IsSquare (q : ZMod p) then 4 else 2 := by
  classical
  have ne := (ZMod.natCast_eq_zero_iff q p).not.mpr hne
  have a := oddSquare hp (-1) (by simp)
  have b := oddSquare hp (q : ℤ) (by exact_mod_cast ne)
  have c := oddSquare hp (-(q : ℤ)) (by push_cast; exact neg_ne_zero.mpr ne)
  push_cast at a b c
  have mul :
    quadraticChar (ZMod p) (-(q : ZMod p)) =
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) q :=
    by rw [← map_mul, neg_one_mul]
  have A := quadraticChar_sq_one (F := ZMod p) (neg_ne_zero.mpr one_ne_zero)
  have B := quadraticChar_sq_one (F := ZMod p) ne
  simp only [num, a, b, c,
    ← quadraticChar_one_iff_isSquare (F := ZMod p) (neg_ne_zero.mpr one_ne_zero),
    ← quadraticChar_one_iff_isSquare ne,
    ← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr ne), mul]
  rcases sq_eq_one_iff.mp A with h | h <;> rcases sq_eq_one_iff.mp B with k | k <;>
    simp [h, k]

open Classical in
/-- **Even local multiplicities in Gaussian prime biquadratic fields**

For an odd prime q, every place of the rationals has an even number of extensions to the field
obtained by adjoining i and a square root of q exactly when q is one modulo eight. Use the
local Kummer comparison: the number is the number of trivial characters among the four local
quadratic characters, or equivalently the number of squares among 1, minus one, q and minus q,
counting the four entries separately. There are two complex places. At two, the number is two
for residues one and seven modulo eight and one otherwise. At q it is two for residue one
modulo four and one otherwise. Away from these primes it is four or two. For the surviving
residue class every finite product of signs repeated with these multiplicities is positive.

Source: Tim Dokchitser, [Notes on the parity conjecture](https://arxiv.org/pdf/1009.5389#page=37),
§8.2, pp. 37–38, treats q equal to seventeen. The prime classification is derived here. -/
public theorem even_local_multiplicity_in_the_gaussian_prime_biquadratic_family (q : ℕ)
    [Fact q.Prime] (hq : q ≠ 2) :
    let g (p : Nat.Primes) : ℕ := by
      letI primeAtGaussianBiquadratic : Fact p.val.Prime := ⟨p.prop⟩
      exact
        1 + (if IsSquare (-1 : ℚ_[p.val]) then 1 else 0) +
            (if IsSquare (q : ℚ_[p.val]) then 1 else 0) +
          (if IsSquare (-(q : ℚ_[p.val])) then 1 else 0)
    g ⟨2, Nat.prime_two⟩ = (if q % 8 = 1 ∨ q % 8 = 7 then 2 else 1) ∧
      g ⟨q, Fact.out⟩ = (if q % 4 = 1 then 2 else 1) ∧
        (∀ p : Nat.Primes,
            p.val ≠ 2 →
              p.val ≠ q →
                g p =
                  if IsSquare (-1 : ZMod p.val) ∧ IsSquare (q : ZMod p.val) then 4 else 2) ∧
          ((∀ p, Even (g p)) ↔ q % 8 = 1) ∧
            (q % 8 = 1 →
              ∀ (s : Finset Nat.Primes) (w : Nat.Primes → ℤˣ) (wInf : ℤˣ),
                wInf ^ 2 * (∏ p ∈ s, (w p) ^ (g p)) = 1) := by
  classical
  intro g
  have ho := (Fact.out (p := q.Prime)).eq_two_or_odd.resolve_left hq
  have D := dy q ho; have R := ram q hq
  change g ⟨2, Nat.prime_two⟩ = _ at D; change g ⟨q, Fact.out⟩ = _ at R
  have G (p : Nat.Primes) (h2 : p.val ≠ 2) (h : p.val ≠ q) :
    g p = (if IsSquare (-1 : ZMod p.val) ∧ IsSquare (q : ZMod p.val) then 4 else 2) := by
    let gaussianPrime : Fact p.val.Prime := ⟨p.prop⟩
    have hh := good q p.val h2 ((Nat.prime_dvd_prime_iff_eq p.prop Fact.out).not.mpr h)
    dsimp only [g]; unfold num at hh
    split_ifs at * <;> omega
  have E : (∀ p, Even (g p)) ↔ q % 8 = 1 := by
    constructor
    · intro h; have d := h ⟨2, Nat.prime_two⟩; have r := h ⟨q, Fact.out⟩
      rw [D] at d; rw [R] at r
      have dd : q % 8 = 1 ∨ q % 8 = 7 := by
        by_contra neg; rw [ite_eq_right neg] at d
        exact (by decide : ¬Even (1 : ℕ)) d
      have rr : q % 4 = 1 := by
        by_contra neg; rw [ite_eq_right neg] at r
        exact (by decide : ¬Even (1 : ℕ)) r
      omega
    · intro h p; by_cases e : p.val = 2
      · obtain rfl : p = ⟨2, Nat.prime_two⟩ := Subtype.ext e; rw [D, ite_eq_left (Or.inl h)];
        decide
      · by_cases f : p.val = q
        · obtain rfl : p = ⟨q, Fact.out⟩ := Subtype.ext f;
          rw [R, ite_eq_left (show q % 4 = 1 by omega)]; decide
        · rw [G p e f]; split_ifs <;> decide
  refine ⟨D, R, G, E, ?_⟩
  intro h s w wInf
  have sq (j : ℤˣ) : j ^ 2 = 1 := by rcases Int.units_eq_one_or j with rfl | rfl <;> decide
  rw [sq, one_mul]; apply prod_eq_one; intro p _
  obtain ⟨k, e⟩ := E.mpr h p
  rw [e, ← two_mul, pow_mul, sq, one_pow]

end MetaMathlibExt
