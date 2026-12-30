/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoClosedSL.Lines
import MathlibExt.GroupTheory.SubgroupConjugates
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Conjugate subgroups of prime order

In `SL(2, ZMod 13)` the primes three, seven and thirteen occur just once in the group order.
A subgroup of order three or seven cannot be normalized by a group of order thirteen: the
latter would have to centralize it. After conjugation, an element of order three or seven
would then have square in the upper transvection subgroup of order thirteen. This gives lower
bounds on the number of conjugates needed to compare labels.
-/

open Matrix MulAction Subgroup
open scoped MatrixGroups

namespace MathlibExt.GroupTheory.TwoClosedSL

local notation "S" => SL(2, ZMod 13)

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- If `p` is prime and divides the order of a finite group just once, the Sylow order
`p ^ (Nat.card G).factorization p` is `p` by `Nat.Prime.pow_dvd_iff_le_factorization`. -/
public theorem sylow_order_of_sq_not_dvd (hp : p.Prime) (hd : p ∣ Nat.card G)
    (hn : ¬p ^ 2 ∣ Nat.card G) : p ^ (Nat.card G).factorization p = p := by
  have h1 := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hd
  have h2 := mt (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hn
  rw [show (Nat.card G).factorization p = 1 by omega, pow_one]

/-- In a finite group, two subgroups of order `p` are conjugate if `p` is prime and its square
does not divide the group order. This is Sylow conjugacy applied to `Sylow.ofCard`. -/
public theorem conjugate_of_card_prime (hp : p.Prime) (hn : ¬p ^ 2 ∣ Nat.card G)
    {P Q : Subgroup G} (hP : Nat.card P = p) (hQ : Nat.card Q = p) :
    ∃ g : G, P.map (MulAut.conj g).toMonoidHom = Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hs := sylow_order_of_sq_not_dvd hp (hP ▸ P.card_subgroup_dvd_card) hn
  obtain ⟨g, hg⟩ := exists_smul_eq G (Sylow.ofCard P (hP.trans hs.symm))
    (Sylow.ofCard Q (hQ.trans hs.symm))
  exact ⟨g, congrArg Sylow.toSubgroup hg⟩

/-- A subgroup of `SL(2, ZMod 13)` of order divisible by thirteen has a conjugate containing
all upper transvections. -/
public theorem exists_upper_le_conjugate {H : Subgroup S} (hd : 13 ∣ Nat.card H) :
    ∃ g : S, upper ≤ H.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨P, hP, hp⟩ := Sylow.exists_subgroup_card_pow_prime_le (p := 13) (n := 1)
    (by decide) H (by simpa using hd)
  obtain ⟨g, hg⟩ := conjugate_of_card_prime (p := 13) (by decide)
    (by rw [card_sl]; decide) (by simpa using hP) card_upper
  exact ⟨g, hg ▸ map_mono (f := (MulAut.conj g).toMonoidHom) hp⟩

/-- A proper subgroup of `SL(2, ZMod 13)` of order divisible by thirteen has order dividing
`156`, the order of a line stabilizer. -/
public theorem card_dvd_borel {H : Subgroup S} (ht : H ≠ ⊤) (hd : 13 ∣ Nat.card H) :
    Nat.card H ∣ 156 := by
  obtain ⟨g, hg⟩ := exists_upper_le_conjugate hd
  have hn : H.map (MulAut.conj g).toMonoidHom ≠ ⊤ := by
    intro he
    apply ht
    exact map_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective
      (he.trans (map_top_of_surjective _ (MulAut.conj g).surjective).symm)
  have h := card_dvd_of_le (le_borel_of_upper_le hg hn)
  rwa [card_borel, card_map_of_injective (MulAut.conj g).injective] at h

private theorem not_dvd_centralizer {H : Subgroup S} (hH : Nat.card H = p)
    (hp : p.Prime) (hn : ¬p ∣ 26) : ¬13 ∣ Nat.card (centralizer (H : Set S)) := by
  intro h
  obtain ⟨g, hg⟩ := exists_upper_le_conjugate h
  let f := (MulAut.conj g).toMonoidHom
  have hc : H.map f ≤ centralizer (upper : Set S) :=
    le_centralizer_iff.mpr (hg.trans (map_centralizer_le_centralizer_image _ f))
  have hcard : Nat.card (H.map f) = p :=
    (card_map_of_injective (f := f) (MulAut.conj g).injective).trans hH
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hcard.symm)
  have he := upper.orderOf_dvd_natCard (sq_mem_upper_of_centralizes (hc x.property))
  rw [card_upper] at he
  have hx26 : (x : S) ^ 26 = 1 := by
    rw [show 26 = 2 * 13 by decide, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp he
  exact hn ((Subgroup.orderOf_coe x).trans hx ▸ orderOf_dvd_of_pow_eq_one hx26)

private theorem not_dvd_normalizer {H : Subgroup S} (hH : Nat.card H = p)
    (hp : p = 3 ∨ p = 7) : ¬13 ∣ Nat.card (normalizer (H : Set S)) := by
  have prime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have : Fact p.Prime := ⟨prime⟩
  have : IsCyclic H := isCyclic_of_prime_card hH
  have hsmall := H.normalizerMonoidHom.range.card_subgroup_dvd_card
  rw [IsCyclic.card_mulAut, hH, Nat.totient_prime prime] at hsmall
  rw [← card_ker_mul_card_range H.normalizerMonoidHom, normalizerMonoidHom_ker,
    Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (H : Set S))).toEquiv]
  intro hd
  rcases (show Nat.Prime 13 by decide).dvd_mul.mp hd with h | h
  · exact not_dvd_centralizer hH prime (by rcases hp with rfl | rfl <;> decide) h
  · exact (show ¬13 ∣ p - 1 by rcases hp with rfl | rfl <;> decide) (h.trans hsmall)

private theorem index_dvd_thirteen {H : Subgroup S} (hH : Nat.card H = p)
    (hp : p = 3 ∨ p = 7) : 13 ∣ (normalizer (H : Set S)).index := by
  have h : 13 ∣ (normalizer (H : Set S)).index * Nat.card (normalizer (H : Set S)) := by
    rw [index_mul_card, card_sl]
    decide
  exact ((show Nat.Prime 13 by decide).dvd_mul.mp h).resolve_right (not_dvd_normalizer hH hp)

/-- A subgroup of order seven in `SL(2, ZMod 13)` has normalizer of index `78` and order `28`.
The index is also the Sylow count by `Sylow.card_eq_index_normalizer`. -/
public theorem seven_normalizer {H : Subgroup S} (hH : Nat.card H = 7) :
    (normalizer (H : Set S)).index = 78 ∧ Nat.card (normalizer (H : Set S)) = 28 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hs := sylow_order_of_sq_not_dvd (G := S) Nat.prime_seven
    (by rw [card_sl]; decide) (by rw [card_sl]; decide)
  have hm := card_sylow_modEq_one 7 S
  rw [Sylow.card_eq_index_normalizer (Sylow.ofCard H (hH.trans hs.symm))] at hm
  change (normalizer (H : Set S)).index ≡ 1 [MOD 7] at hm
  have ht := (normalizer (H : Set S)).index_mul_card
  rw [card_sl] at ht
  obtain ⟨j, hj⟩ := index_dvd_thirteen hH (.inr rfl)
  obtain ⟨k, hk⟩ := (dvd_of_eq hH.symm).trans (card_dvd_of_le (le_normalizer (H := H)))
  rw [hj, hk, mul_mul_mul_comm] at ht
  have prod : j * k = 24 := by omega
  have hd : j ∣ 24 := ⟨k, prod.symm⟩
  have hj' : j ≤ 24 := Nat.le_of_dvd (by decide) hd
  rw [hj] at hm
  have hn : ∀ a : Fin 25, a.val ∣ 24 → 13 * a.val ≡ 1 [MOD 7] → a.val = 6 := by decide
  have e : j = 6 := hn ⟨j, by omega⟩ hd hm
  subst j
  omega

/-- For an action of `SL(2, ZMod 13)`, if a point stabilizer has order `p` equal to three or
seven, there are more than `1 + 2 * (p - 1) ^ 2` distinct stabilizers on that orbit. -/
public theorem many_stabilizers {Ω : Type*} [MulAction S Ω] {x : Ω}
    (h : Nat.card (stabilizer S x) = p) (hp : p = 3 ∨ p = 7) :
    1 + 2 * (p - 1) ^ 2 < (Set.range fun g : S => stabilizer S (g • x)).ncard := by
  have he : (Set.range fun g : S => stabilizer S (g • x)) =
      (stabilizer S x).conjugateSubgroups := by
    simp_rw [stabilizer_smul_eq_stabilizer_map_conj]
    rfl
  rw [he, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (stabilizer S x).normalizerCosetsEquivConjugates, ← index_eq_card]
  rcases hp with rfl | rfl
  · exact lt_of_lt_of_le (by decide : 1 + 2 * (3 - 1) ^ 2 < 13)
      (Nat.le_of_dvd Subgroup.index_pos (index_dvd_thirteen h (.inl rfl)))
  · rw [(seven_normalizer h).1]
    decide

end MathlibExt.GroupTheory.TwoClosedSL
