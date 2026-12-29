/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Prefixes
import Mathlib.Data.Nat.Prime.Basic

/-! # Power relations for three words at noncommuting pairs -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)
open scoped commutatorElement

local notation "F" => FreeGroup (Fin 2)

/-- The two power tests and the auxiliary word specifying the argument of the tests. -/
public structure Tests where
  /-- First test word, evaluating to `t` on `(1, t)`. -/
  left : FreeGroup (Fin 2)
  /-- Second test word, evaluating to `t` on `(1, t)`. -/
  right : FreeGroup (Fin 2)
  /-- Auxiliary word, trivial on commuting pairs. -/
  aux : FreeGroup (Fin 2)
  /-- The left test returns the second input when the first input is the identity. -/
  left_one : ∀ (G : Type) [Group G] (t : G), pairMap 1 t left = t
  /-- The right test returns the second input when the first input is the identity. -/
  right_one : ∀ (G : Type) [Group G] (t : G), pairMap 1 t right = t
  /-- The auxiliary word takes the value one on commuting pairs. -/
  aux_comm : ∀ (G : Type) [Group G] (x y : G), Commute x y → pairMap x y aux = 1

/-- The three power relations and noncommutation of the auxiliary value with the commutator. -/
@[expose] public def Tests.Coloured (u : Tests) (p q r : ℕ) {G : Type} [Group G] (x y : G) : Prop :=
  (pairMap x y u.left) ^ p = 1 ∧ (pairMap x y u.right) ^ q = 1 ∧
  (pairMap x y u.aux) ^ r = 1 ∧ ¬ Commute (pairMap x y u.aux) ⁅x, y⁆

/-- Nonabelian models of the colour conditions on all noncommuting pairs, for fixed exponents
`p, q` and arbitrarily large auxiliary primes. -/
@[expose] public def Tests.Models (u : Tests) (p q : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (r : ℕ) (_ : r.Prime) (_ : N < r) (G : Type) (_ : Group G),
    (∀ x y : G, ¬ Commute x y → u.Coloured p q r x y) ∧ ∃ a b : G, a * b ≠ b * a

private def testLaw (u : Tests) (p q : ℕ) (i : ℕ) (side : Bool) : F :=
  (pairMap (u.aux ^ (i + 1)) ⁅(.of 0 : F), .of 1⁆ (if side then u.left else u.right)) ^
    (if side then p else q)

private theorem eval_testLaw (u : Tests) {p q : ℕ} {G : Type} [Group G] (x y : G)
    (i : ℕ) (side : Bool) : pairMap x y (testLaw u p q i side) =
      (pairMap ((pairMap x y u.aux) ^ (i+1)) ⁅x, y⁆ (if side then u.left else u.right)) ^
        (if side then p else q) := by
  rw [testLaw, map_pow, ← MonoidHom.comp_apply, pairMap_after, map_pow,
    map_commutatorElement, pairMap_first, pairMap_second]

private theorem testLaw_prefix (u : Tests) {p q : ℕ} (h : u.Models p q) (N : ℕ) :
    ∃ (G : Type) (_ : Group G),
      (∀ i ≤ N, ∀ side x y, pairMap (G := G) x y (testLaw u p q i side) = 1) ∧
        ∃ a b : G, a * b ≠ b * a := by
  obtain ⟨r, hr, hN, G, _, hG, hn⟩ := h (N+1)
  refine ⟨G, inferInstance, ?_, hn⟩
  intro i hi side x y
  rw [eval_testLaw]
  by_cases hc : Commute x y
  · rw [u.aux_comm G x y hc, one_pow, commutatorElement_eq_one_iff_mul_comm.mpr hc.eq]
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, u.left_one, u.right_one, one_pow]
  · obtain ⟨_, _, hm, hnc⟩ := hG x y hc
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hm
    have hh := (Nat.coprime_of_lt_prime (n := i+1) (by omega) (by omega) hr).symm
    obtain ⟨m, he⟩ := exists_pow_eq_self_of_coprime (Nat.Coprime.of_dvd_right hd hh)
    have hs : ¬ Commute (pairMap x y u.aux ^ (i+1)) ⁅x, y⁆ := by
      intro H
      apply hnc
      simpa only [he] using H.pow_left m
    obtain ⟨h₁, h₂, _⟩ := hG _ _ hs
    cases side
    · exact h₂
    · exact h₁

private theorem testLaw_periodic (u : Tests) {p q : ℕ} (h : p.Coprime q) {G : Type} [Group G]
    (hG : IsMulTorsion G) (x y : G)
    (ht : ∀ i side, pairMap x y (testLaw u p q i side) = 1) : x * y = y * x := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hG (pairMap x y u.aux))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h₁ := ht i true
  have h₂ := ht i false
  simp only [eval_testLaw, he, Bool.false_eq_true, ↓reduceIte, u.left_one, u.right_one] at h₁ h₂
  have hd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h₁) (orderOf_dvd_iff_pow_eq_one.mpr h₂)
  rw [h.gcd_eq_one] at hd
  exact commutatorElement_eq_one_iff_mul_comm.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))

/-- With coprime test exponents, the coloured models give laws admitting a nonabelian group
but no nonabelian periodic group. -/
public theorem exists_laws_of_coloured {u : Tests} {p q : ℕ} (hc : p.Coprime q)
    (h : u.Models p q) :
    ∃ W : Set (FreeGroup ℕ), (∃ (G : Type) (_ : Group G),
      SatisfiesLaws W G ∧ ∃ x y : G, x * y ≠ y * x) ∧
      ∀ (H : Type) [Group H], IsMulTorsion H → SatisfiesLaws W H → ∀ x y : H, x * y = y * x := by
  let w : ℕ × Bool → FreeGroup ℕ := fun j => pairMap (.of 0) (.of 1) (testLaw u p q j.1 j.2)
  refine ⟨Set.range w, ?_, ?_⟩
  · obtain ⟨G, inst, hG, hn⟩ := model_of_prefixes (testLaw u p q) (testLaw_prefix u h)
    refine ⟨G, inst, ?_, hn⟩
    rintro _ ⟨⟨i, side⟩, rfl⟩ φ
    change φ (pairMap (.of 0) (.of 1) (testLaw u p q i side)) = 1
    rw [← MonoidHom.comp_apply, pairMap_after]
    exact hG i side _ _
  · intro G _ hG hw x y
    apply testLaw_periodic u hc hG x y
    intro i side
    have hm := hw _ ⟨(i, side), rfl⟩ (FreeGroup.lift fun j => if j = 0 then x else y)
    unfold w at hm
    rw [← MonoidHom.comp_apply, pairMap_after] at hm
    simpa using hm

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
