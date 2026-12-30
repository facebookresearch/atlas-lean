/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58
import Mathlib.Data.ZMod.Basic

/-!
# Tests for automorphisms of prime order with centralizer of finite rank

* The theorem gives the statement written out in full, with no local definition except `RankLE` and
  `fixedSubgroup`.
* Membership in `fixedSubgroup φ` is `φ x = x`, and the fixed subgroup of the identity is the whole
  group.
* The hypotheses hold for inversion on a group of order `3`, whose fixed subgroup has rank `0`.
* Under the theorem's hypotheses, when only the identity is fixed, the rank of the quotient is
  bounded in terms of `p` alone.
-/

open MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58Wanted

example : ∃ (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ), ∀ (G : Type) [Group G], Group.IsNilpotent G →
    (∀ x : G, IsOfFinOrder x) → ∀ (φ : G ≃* G) (p r : ℕ), p.Prime → orderOf φ = p →
      RankLE (fixedSubgroup φ) r →
      ∃ (N : Subgroup G) (_ : N.Normal), Subgroup.upperCentralSeries N (f p) = ⊤ ∧
        RankLE (G ⧸ N) (g r p) :=
  nilpotentByBoundedRankOfCentralizerRank_holds

example {G : Type*} [Group G] (φ : G ≃* G) (x : G) : x ∈ fixedSubgroup φ ↔ φ x = x := Iff.rfl

example (G : Type*) [Group G] : fixedSubgroup (MulEquiv.refl G) = ⊤ := by
  ext x
  exact iff_of_true rfl (Subgroup.mem_top x)

/-- A trivial subgroup has rank at most `0`. -/
private lemma rankLE_zero_of_eq_bot {G : Type*} [Group G] {H : Subgroup G} (h : H = ⊥) :
    RankLE H 0 := by
  subst h
  intro K _
  exact ⟨∅, le_rfl, Subsingleton.elim _ _⟩

/-- Inversion on the group of order `3`. -/
private def inversion : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) := MulEquiv.inv _

example : orderOf inversion = 2 ∧ RankLE (fixedSubgroup inversion) 0 := by
  refine ⟨orderOf_eq_prime (by ext x; exact inv_inv x) fun h => ?_, rankLE_zero_of_eq_bot ?_⟩
  · have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    revert h1
    decide
  · have h1 : ∀ x : Multiplicative (ZMod 3), x⁻¹ = x → x = 1 := by decide
    exact (Subgroup.eq_bot_iff_forall _).mpr fun x hx => h1 x hx

example : ∃ f g : ℕ → ℕ, ∀ (G : Type) [Group G], Group.IsNilpotent G →
    (∀ x : G, IsOfFinOrder x) → ∀ (φ : G ≃* G) (p : ℕ), p.Prime → orderOf φ = p →
      (∀ x : G, φ x = x → x = 1) →
      ∃ (N : Subgroup G) (_ : N.Normal), Subgroup.upperCentralSeries N (f p) = ⊤ ∧
        RankLE (G ⧸ N) (g p) := by
  obtain ⟨f, g, h⟩ := nilpotentByBoundedRankOfCentralizerRank_holds
  refine ⟨f, g 0, fun G _ hG ht φ p hp ho hfix => h G hG ht φ p 0 hp ho ?_⟩
  exact rankLE_zero_of_eq_bot ((Subgroup.eq_bot_iff_forall _).mpr fun x hx => hfix x hx)
