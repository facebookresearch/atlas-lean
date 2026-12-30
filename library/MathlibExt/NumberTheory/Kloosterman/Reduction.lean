/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.WeightValues
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

/-!
# Removing a common prime factor from an inverse phase

Let `p` be prime and `d ≥ 1`. For an injective complex additive character modulo
`p^(d + 1)` and natural coefficients `p * a` and `p * b`, restriction to multiples
of `p` gives an injective character modulo `p^d`. The original sum is `p` times
the sum for this character with coefficients `a` and `b`.
-/

namespace MetaMathlibExt.Kloosterman

open Finset

private theorem fiber_sum {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (φ : G →* H) (hφ : Function.Surjective φ) (f : H → ℂ) :
    (Fintype.card H : ℂ) * (∑ u, f (φ u)) = (Fintype.card G : ℂ) * ∑ v, f v := by
  calc
    _ = ∑ v : H, ∑ u : G, f (v * φ u) := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      refine sum_congr rfl fun v _ ↦ ?_
      obtain ⟨x, rfl⟩ := hφ v
      simpa only [Equiv.coe_mulLeft, map_mul] using
        (Equiv.sum_comp (Equiv.mulLeft x) (fun u ↦ f (φ u))).symm
    _ = _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_congr rfl fun u _ ↦ Equiv.sum_comp (Equiv.mulRight (φ u)) f

private theorem restrict_character {N p n : ℕ} [NeZero N] (he : N = p * n)
    (ψ : AddChar (ZMod N) ℂ) (hψ : Function.Injective ψ) :
    ∃ χ : AddChar (ZMod n) ℂ, Function.Injective χ ∧
      ∀ x : ZMod N, χ (ZMod.castHom (show n ∣ N from he ▸ dvd_mul_left n p) (ZMod n) x) =
        ψ (p * x) := by
  let f := (AddMonoidHom.mulLeft (p : ZMod N)).comp (Int.castAddHom (ZMod N))
  have hz : f n = 0 := by
    change (p : ZMod N) * ((n : ℤ) : ZMod N) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ← he, ZMod.natCast_self]
  let g := ZMod.lift n ⟨f, hz⟩
  have hg : Function.Injective g := by
    apply (ZMod.lift_injective n).mpr
    intro m hm
    have hp : p ≠ 0 := fun e ↦ NeZero.ne N (by simp [he, e])
    change (p : ZMod N) * (m : ZMod N) = 0 at hm
    rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, he,
      Nat.cast_mul] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mpr
      (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp) hm)
  refine ⟨ψ.compAddMonoidHom g, hψ.comp hg, fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, AddChar.compAddMonoidHom_apply, show g (z : ZMod n) = f z from
    ZMod.lift_coe n ⟨f, hz⟩ z]
  rfl

/-- Given a prime `p`, a positive integer `d`, and an injective additive character
modulo `p ^ (d + 1)`, removing a factor `p` from each of two natural coefficients
gives the complete sum modulo `p ^ d` for an injective character, multiplied by `p`. -/
public theorem complete_reduce {p d : ℕ} [Fact p.Prime] [NeZero d]
    (ψ : AddChar (ZMod (p ^ (d + 1))) ℂ) (hψ : Function.Injective ψ) (a b : ℕ) :
    ∃ χ : AddChar (ZMod (p ^ d)) ℂ, Function.Injective χ ∧
      complete ψ (p * a : ℕ) (p * b : ℕ) = p * complete χ a b := by
  have hp : p.Prime := Fact.out
  have hd := NeZero.pos d
  have dvd : p ^ d ∣ p ^ (d + 1) := pow_dvd_pow p d.le_succ
  obtain ⟨χ, hχ, he⟩ := restrict_character (pow_succ' p d) ψ hψ
  refine ⟨χ, hχ, ?_⟩
  let f (v : (ZMod (p ^ d))ˣ) := χ (a * (v : ZMod (p ^ d)) + b * (↑v⁻¹ : ZMod (p ^ d)))
  have hv (u : (ZMod (p ^ (d + 1)))ˣ) : f (ZMod.unitsMap dvd u) =
      ψ (↑(p * a : ℕ) * (u : ZMod (p ^ (d + 1))) + ↑(p * b : ℕ) * (↑u⁻¹ : ZMod (p ^ (d + 1)))) := by
    unfold f
    rw [← map_inv, ZMod.unitsMap_val, ZMod.unitsMap_val, ← ZMod.castHom_apply (h := dvd),
      ← ZMod.castHom_apply (h := dvd), ← map_natCast (ZMod.castHom dvd (ZMod (p ^ d))) a,
      ← map_natCast (ZMod.castHom dvd (ZMod (p ^ d))) b, ← map_mul, ← map_mul, ← map_add, he]
    push_cast
    ring_nf
  have hs := fiber_sum _ (ZMod.unitsMap_surjective dvd) f
  have hc : Fintype.card (ZMod (p ^ (d + 1)))ˣ = p * Fintype.card (ZMod (p ^ d))ˣ := by
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (Nat.succ_pos d), Nat.totient_prime_pow hp hd,
      Nat.succ_sub_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
  simp only [hv, hc, Nat.cast_mul] at hs
  rw [mul_comm (p : ℂ), mul_assoc] at hs
  have hn : (Fintype.card (ZMod (p ^ d))ˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Nat.cast_mul, Nat.cast_mul]
  exact mul_left_cancel₀ hn hs

end MetaMathlibExt.Kloosterman
