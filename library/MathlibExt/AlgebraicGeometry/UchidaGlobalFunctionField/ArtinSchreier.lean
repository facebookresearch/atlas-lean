/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Artin–Schreier roots in the maximal ideal of a valuation subring

Let `K'` be a separably closed field of prime characteristic `p` and `B` a valuation subring of
`K'`. For a nonzero `c` with `B.valuation c < 1`, the equation `y ^ p - y = c` has a root `y₀`
with `B.valuation y₀ < 1`, and every ring automorphism of `K'` preserving `B` and fixing `c` fixes
`y₀`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open Polynomial

variable {K' : Type*} [Field K'] (p : ℕ) [hp : Fact p.Prime] [CharP K' p]

-- In prime characteristic `p`, `y ^ p - y` is the product of the `y - i` over `i : ZMod p`.
theorem prod_sub_castHom_eq (y : K') :
    ∏ i : ZMod p, (y - ZMod.castHom (dvd_refl p) K' i) = y ^ p - y := by
  have hp1 : 1 < p := hp.out.one_lt
  have hm : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp1)
  have hr : (X ^ p - X : (ZMod p)[X]).roots = (Finset.univ : Finset (ZMod p)).val := by
    have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rwa [ZMod.card] at this
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    (by rw [hr, natDegree_X_pow_sub_X hp1, Finset.card_val, Finset.card_univ, ZMod.card])
  rw [hr, ← Finset.prod_eq_multiset_prod] at hfac
  have := congrArg (fun P : (ZMod p)[X] => (P.map (ZMod.castHom (dvd_refl p) K')).eval y) hfac
  simpa [Polynomial.map_prod, Polynomial.eval_prod] using this

-- In a separably closed field of prime characteristic `p`, for `c ≠ 0` in the maximal ideal of `B`,
-- some root of `y ^ p - y = c` in the maximal ideal is fixed by every ring automorphism that
-- preserves `B` and fixes `c`.
theorem exists_artinSchreier_root_fixed [IsSepClosed K'] (B : ValuationSubring K') {c : K'}
    (hc0 : c ≠ 0) (hc : B.valuation c < 1) :
    ∃ y₀ : K', y₀ ^ p - y₀ = c ∧ B.valuation y₀ < 1 ∧
      ∀ g : K' ≃+* K', (∀ x, g x ∈ B ↔ x ∈ B) → g c = c → g y₀ = y₀ := by
  have hp1 : 1 < p := hp.out.one_lt
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  -- a root of `X ^ p - X - c`
  set P : K'[X] := X ^ p - X - C c with hP
  have hder : derivative P = -1 := by
    simp [hP, derivative_X_pow]
  have hsep : P.Separable := by
    rw [Polynomial.Separable, hder]
    exact isCoprime_one_right.neg_right
  have hdeg : P.degree ≠ 0 := by
    rw [hP, degree_sub_C (by rw [degree_X_pow_sub_X hp1]; exact_mod_cast hp.out.pos),
      degree_X_pow_sub_X hp1]
    exact_mod_cast hp.out.ne_zero
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root P hdeg hsep
  have hyc : y ^ p - y = c := by
    have := hy.eq_zero
    simp only [hP, eval_sub, eval_pow, eval_X, eval_C] at this
    linear_combination this
  have hcB : c ∈ B := (B.valuation_le_one_iff c).mp hc.le
  -- `y ∈ B`
  have hyB : y ∈ B := by
    by_contra hyB
    have hyinv : y⁻¹ ∈ B := (B.mem_or_inv_mem y).resolve_left hyB
    have hy0 : y ≠ 0 := by rintro rfl; exact hyB (zero_mem _)
    have hid : y = y⁻¹ ^ q + c * y⁻¹ ^ (q + 1) := by
      rw [← hyc, hq, inv_pow, inv_pow]
      have hyq : y ^ q ≠ 0 := pow_ne_zero _ hy0
      field_simp
      ring
    exact hyB (hid ▸ add_mem (pow_mem hyinv _) (mul_mem hcB (pow_mem hyinv _)))
  -- some `y - i` is a nonunit of `B`
  have hprod := prod_sub_castHom_eq p y
  rw [hyc] at hprod
  have hmemi : ∀ i : ZMod p, y - ZMod.castHom (dvd_refl p) K' i ∈ B := fun i =>
    sub_mem hyB (by simpa using natCast_mem B (ZMod.val i))
  obtain ⟨i, hi⟩ : ∃ i : ZMod p, ¬ (B.valuation (y - ZMod.castHom (dvd_refl p) K' i) = 1) := by
    by_contra hall
    push Not at hall
    have : B.valuation c = 1 := by
      rw [← hprod, map_prod]
      exact Finset.prod_eq_one fun i _ => hall i
    exact hc.ne this
  set y₀ := y - ZMod.castHom (dvd_refl p) K' i with hy₀
  have hy₀lt : B.valuation y₀ < 1 :=
    lt_of_le_of_ne ((B.valuation_le_one_iff y₀).mpr (hmemi i)) hi
  have hy₀eq : y₀ ^ p - y₀ = c := by
    rw [hy₀, sub_pow_char, ← map_pow, ZMod.pow_card, ← hyc]
    ring
  refine ⟨y₀, hy₀eq, hy₀lt, fun g hg hgc => ?_⟩
  have key : ∀ x : K', B.valuation x < 1 → x ≠ 0 → x⁻¹ ∉ B := by
    intro x hx hx0 hinv
    have h1 : B.valuation x⁻¹ ≤ 1 := (B.valuation_le_one_iff _).mpr hinv
    have h2 : B.valuation x * B.valuation x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have h3 : B.valuation x * B.valuation x⁻¹ ≤ B.valuation x := mul_le_of_le_one_right' h1
    rw [h2] at h3
    exact absurd hx (not_lt.mpr h3)
  have hy₀0 : y₀ ≠ 0 := by
    intro h
    rw [h, zero_pow hp.out.ne_zero, sub_zero] at hy₀eq
    exact hc0 hy₀eq.symm
  have hy₀B : y₀ ∈ B := (B.valuation_le_one_iff y₀).mp hy₀lt.le
  have hgB : g y₀ ∈ B := (hg y₀).mpr hy₀B
  have hgy₀lt : B.valuation (g y₀) < 1 := by
    refine lt_of_le_of_ne ((B.valuation_le_one_iff _).mpr hgB) (fun h => ?_)
    have : (g y₀)⁻¹ ∈ B := by
      rw [← B.valuation_le_one_iff, map_inv₀, h, inv_one]
    rw [← map_inv₀, hg] at this
    exact key y₀ hy₀lt hy₀0 this
  set d := g y₀ - y₀ with hd
  have hdB : d ∈ B := sub_mem hgB hy₀B
  have hdlt : B.valuation d < 1 :=
    lt_of_le_of_lt (B.valuation.map_sub _ _) (max_lt hgy₀lt hy₀lt)
  have hdp : d ^ p = d := by
    have h1 : g y₀ ^ p - g y₀ = c := by rw [← map_pow, ← map_sub, hy₀eq, hgc]
    rw [hd, sub_pow_char]
    linear_combination h1 - hy₀eq
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  apply key d hdlt hd0
  have hd1 : d ^ (q + 1) = 1 := by
    rw [hq, pow_succ'] at hdp
    exact mul_left_cancel₀ hd0 (by rw [hdp, mul_one])
  have hdq : d⁻¹ = d ^ q := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hd1])).symm
  rw [hdq]
  exact pow_mem hdB q

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
