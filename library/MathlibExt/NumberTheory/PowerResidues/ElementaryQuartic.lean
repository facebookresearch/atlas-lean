/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Elementary quartic residue tests

## References

* Rasmus Frigaard Lemvig, [*Cubic and quartic reciprocity*](https://rasmusfl.github.io/Documents/project_revised.pdf), §4, Definition 4.1 and Proposition 4.5(i), p. 17; [*Quartic reciprocity*](https://en.wikipedia.org/wiki/Quartic_reciprocity#Gauss), section Gauss.
-/

namespace ZMod

/-- **Fourth powers of $-1$ and $-4$.** For an odd prime $p$, the class $-1$ is a fourth power
if and only if $p\equiv1\pmod8$, and $-4$ is a fourth power if and only if $p\equiv1\pmod4$.

Source: [*Quartic reciprocity*](https://en.wikipedia.org/wiki/Quartic_reciprocity#Gauss), section
Gauss, for the $-1$ criterion. The $-4$ criterion is derived here from $(1+i)^4=-4$ when $i^2=-1$.
-/
public theorem fourth_power_neg_one_neg_four {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ((∃ x : ZMod p, x ^ 4 = -1) ↔ p % 8 = 1) ∧ ((∃ x : ZMod p, x ^ 4 = -4) ↔ p % 4 = 1) := by
  have hp₀ := (Fact.out : p.Prime).one_lt
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have hchar : ringChar (ZMod p) ≠ 2 := (ringChar_zmod_n p).symm ▸ hp
  have hneg : (-1 : ZMod p) ≠ 1 := neg_one_eq_one_iff.not.mpr (by omega)
  have h2 := Ring.two_ne_zero hchar
  have hc : Nat.card (ZMod p)ˣ = p-1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  constructor
  · constructor
    · rintro ⟨x, hx⟩
      have hx₀ : x ≠ 0 := by rintro rfl; simp at hx
      have h8 : x^8 = 1 := by rw [show 8 = 4*2 from rfl, pow_mul, hx]; norm_num
      let u := Units.mk0 x hx₀
      have hO : orderOf u = 8 := orderOf_eq_prime_pow (p := 2) (n := 2)
        (fun h ↦ hneg (hx.symm.trans (congrArg Units.val h))) (Units.ext h8)
      have H := orderOf_dvd_natCard u; rw [hc,hO] at H; omega
    · intro h
      obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
      rw [hc] at hg
      let u := g^(orderOf g/8)
      have hu : orderOf u = 8 := orderOf_pow_orderOf_div (hg ▸ (by omega)) (hg ▸ (by omega))
      have h8 : (u.val^4)^2 = 1 := by
        rw [← pow_mul]; exact congrArg Units.val (hu ▸ pow_orderOf_eq_one u)
      have h4 : u.val^4 ≠ 1 := fun h ↦
        (by decide : ¬8 ∣ 4) (hu ▸ orderOf_dvd_of_pow_eq_one (Units.ext h))
      exact ⟨u, (sq_eq_one_iff.mp h8).resolve_left h4⟩
  · have hs := exists_sq_eq_neg_one_iff (p := p)
    constructor
    · rintro ⟨x, hx⟩
      have h : IsSquare (-1 : ZMod p) := ⟨x^2 / 2, by field_simp; linear_combination -hx⟩
      have := hs.mp h; obtain ⟨m, hm⟩ := hodd; omega
    · intro h
      obtain ⟨i, hi⟩ := hs.mpr (by omega)
      refine ⟨1+i, ?_⟩
      have H : i^2 = -1 := by simpa [pow_two] using hi.symm
      rw [show (1+i)^4 = ((1+i)^2)^2 by ring, show (1+i)^2 = 2*i by linear_combination H,
        mul_pow,H]; norm_num

/-- **Fourth powers at primes congruent to three modulo four.** At such a prime, a residue is
a fourth power exactly when it is a square. In particular, $2$ is a fourth power exactly when
$p\equiv7\pmod8$.

Source: [*Quartic reciprocity*](https://en.wikipedia.org/wiki/Quartic_reciprocity#Gauss), section
Gauss, for the equality of the two residue classes; the specialization uses the quadratic
supplement at $2$. -/
public theorem fourth_power_iff_square_of_three_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (∀ a : ZMod p, (∃ x, x^4=a) ↔ IsSquare a) ∧ ((∃ x : ZMod p, x^4=2) ↔ p % 8 = 7) := by
  have H (a : ZMod p) : (∃ x, x^4=a) ↔ IsSquare a := by
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x^2, by ring⟩
    · rintro ⟨y,rfl⟩; refine ⟨y^((p+1)/4), ?_⟩
      rw [← pow_mul, show (p+1)/4*4 = p+1 by omega, pow_succ, ZMod.pow_card]
  exact ⟨H, (H 2).trans <| (exists_sq_eq_two_iff (by omega)).trans (by omega)⟩

end ZMod
