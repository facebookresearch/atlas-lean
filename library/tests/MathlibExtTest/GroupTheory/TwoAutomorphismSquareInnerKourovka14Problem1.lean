/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.GroupTheory.TwoAutomorphismSquare.ThompsonSubgroup
import MathlibExt.GroupTheory.TwoAutomorphismSquareInnerKourovka14Problem1

/-!
# Tests for squares of 2-automorphisms that fix a Sylow 2-subgroup

We restate the theorem elementwise, check its two extreme cases (`2`-groups, and groups of odd
order, where the assumption on normal subgroups cannot be dropped), and compute the Thompson
subgroup of a commutative subgroup.
-/

namespace MathlibExtTest.GroupTheory.TwoAutomorphismSquareInnerKourovka14Problem1

open MathlibExt.GroupTheory.TwoAutomorphismSquareInnerKourovka14Problem1Wanted
open MathlibExt.GroupTheory.TwoAutomorphismSquare

example (G : Type) [Group G] [Finite G]
    (hO : ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥) (φ : MulAut G) (k : ℕ)
    (hφ : orderOf φ = 2 ^ k) (S : Sylow 2 G) (hS : ∀ s ∈ S, φ s = s) :
    ∃ g : G, ∀ a, φ (φ a) = g * a * g⁻¹ := by
  obtain ⟨g, hg⟩ := twoAutomorphismCentralizingSylowSquareInner_holds G hO φ ⟨k, hφ⟩ ⟨S, hS⟩
  exact ⟨g, fun a => by simpa [pow_two] using DFunLike.congr_fun hg a⟩

-- A `2`-group is its own Sylow `2`-subgroup, so only the identity satisfies the assumptions.
example (G : Type) [Group G] [Finite G] (hG : IsPGroup 2 G) (φ : MulAut G) (S : Sylow 2 G)
    (hS : ∀ s ∈ S, φ s = s) : φ = 1 := by
  have hS' : (S : Subgroup G) = ⊤ :=
    S.maximal_isPGroup.eq_of_le (hG.to_subgroup ⊤) le_top
  exact MulEquiv.ext fun a => hS a (show a ∈ (S : Subgroup G) by rw [hS']; exact Subgroup.mem_top a)

-- Doubling is an automorphism of order four of the cyclic group of order five. It fixes the trivial
-- Sylow `2`-subgroup, but its square is not inner: some assumption on normal subgroups is needed.
example : ¬ ∀ (G : Type) [Group G] [Finite G] (φ : MulAut G), (∃ k : ℕ, orderOf φ = 2 ^ k) →
    (∃ S : Sylow 2 G, ∀ s ∈ (S : Subgroup G), φ s = s) → ∃ g : G, φ ^ 2 = MulAut.conj g := by
  intro h
  let φ : MulAut (Multiplicative (ZMod 5)) :=
    (MulAutMultiplicative (ZMod 5)).symm (AddAut.mulLeft ⟨2, 3, by decide, by decide⟩)
  have hφ : ∀ a : ZMod 5, φ (.ofAdd a) = .ofAdd (2 * a) := fun _ => rfl
  have h4 : φ ^ 2 ^ 2 = 1 := MulEquiv.ext fun a => by
    change φ (φ (φ (φ (.ofAdd a.toAdd)))) = .ofAdd a.toAdd
    simp only [hφ]
    generalize a.toAdd = b
    revert b
    decide
  have h2 : (φ ^ 2) (.ofAdd 1) ≠ .ofAdd 1 := by
    change φ (φ (.ofAdd 1)) ≠ _
    simp only [hφ]
    decide
  obtain ⟨S⟩ : Nonempty (Sylow 2 (Multiplicative (ZMod 5))) := inferInstance
  have hS : (S : Subgroup (Multiplicative (ZMod 5))) = ⊥ := by
    rw [← Subgroup.card_eq_one]
    obtain ⟨n, hn⟩ := S.isPGroup.exists_card_eq
    have hd := Subgroup.card_subgroup_dvd_card (S : Subgroup (Multiplicative (ZMod 5)))
    rw [hn, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hd
    rw [hn]
    exact Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left n (by decide)) dvd_rfl hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h4)
  obtain ⟨g, hg⟩ := h _ φ ⟨k, hk⟩ ⟨S, fun s hs => by
    rw [hS, Subgroup.mem_bot] at hs
    rw [hs, map_one]⟩
  exact h2 (by rw [hg, MulAut.conj_apply, mul_inv_cancel_comm])

-- The Thompson subgroup of a commutative subgroup is the whole subgroup.
example {H : Type*} [Group H] [Finite H] (S : Subgroup H)
    (hS : S ≤ Subgroup.centralizer (S : Set H)) : thompson S = S :=
  le_antisymm (thompson_le S) (IsMaxAbelian.le_thompson
    ⟨le_rfl, hS, fun _ hB _ => Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hB)⟩)

end MathlibExtTest.GroupTheory.TwoAutomorphismSquareInnerKourovka14Problem1
