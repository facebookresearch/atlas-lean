/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteUnitaryGroupOrder
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum

/-! Check both signs in the product on an actual Hermitian plane in characteristic two. -/

noncomputable section

private abbrev K := GaloisField 2 2
private abbrev V := K × K

private def line : K →ₗ[K] (K → K) where
  toFun x y := x * y ^ 2
  map_add' x y := by ext; simp [add_mul]
  map_smul' a x := by ext; simp [mul_assoc]

private lemma fourth (a : K) : (a ^ 2) ^ 2 = a := by
  let := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := (Fintype.card_eq_nat_card).trans (GaloisField.card 2 2 (by decide))
  rw [← pow_mul, show 2 * 2 = 4 by decide, ← hc]; exact FiniteField.pow_card a

private lemma lineHerm (x y : K) : line y x = line x y ^ 2 := by
  change y * x ^ 2 = (x * y ^ 2) ^ 2
  rw [mul_pow, fourth, mul_comm]

private def plane : V →ₗ[K] (V → K) where
  toFun x y := line x.1 y.1 + line x.2 y.2
  map_add' x y := by ext; simp; abel
  map_smul' a x := by ext; simp [line, mul_add, mul_assoc]

private lemma planeHerm (x y : V) : plane y x = plane x y ^ 2 := by
  change line y.1 x.1 + line y.2 x.2 = (line x.1 y.1 + line x.2 y.2) ^ 2
  rw [add_pow_char, lineHerm x.1 y.1, lineHerm x.2 y.2]

private lemma planeNondeg (x : V) (hx : ∀ y, plane x y = 0) : x = 0 := by
  exact Prod.ext (by simpa [plane, line] using hx (1, 0))
    (by simpa [plane, line] using hx (0, 1))

example : Nat.card {g : K ≃ₗ[K] K // ∀ x y, line (g x) (g y) = line x y} = 3 := by
  have h := (MetaMathlibExt.card_finiteUnitaryGroup 2 Nat.prime_two.isPrimePow
    (GaloisField.card 2 2 (by decide)) (by simp) line lineHerm
    (fun x hx ↦ by simpa [line] using hx 1)).1
  norm_num [Finset.prod_Icc_succ_top] at h
  exact_mod_cast h

example : let n := Nat.card {g : V ≃ₗ[K] V // ∀ x y, plane (g x) (g y) = plane x y}
    n = 18 ∧ (n : ℚ) / 16 = 9 / 8 := by
  have h := MetaMathlibExt.card_finiteUnitaryGroup 2 Nat.prime_two.isPrimePow
    (GaloisField.card 2 2 (by decide)) (by simp [V, Module.finrank_prod]) plane planeHerm planeNondeg
  have hd : Module.finrank K V = 2 := by simp [V, Module.finrank_prod]
  rw [hd] at h
  norm_num [Finset.prod_Icc_succ_top, -Prod.forall] at h
  exact ⟨by exact_mod_cast h.1, by linarith [h.2]⟩

-- Among the five lines in the standard Hermitian plane over F₄, two are nondegenerate.
private noncomputable abbrev regularCount (k : ℕ) := Nat.card {S : Submodule K V //
  Module.finrank K S = k ∧ ∀ x ∈ S, (∀ y ∈ S, plane x y = 0) → x = 0}

private theorem regularCount_eq (k : ℕ) (hk : k ≤ 2) :
    let U := fun j : ℕ => (2 : ℤ) ^ (j * (j - 1) / 2) *
      ∏ i ∈ Finset.Icc 1 j, ((2 : ℤ) ^ i - (-1) ^ i)
    (regularCount k : ℤ) = U 2 / (U k * U (2 - k)) := by
  have hd : Module.finrank K V = 2 := by simp [V, Module.finrank_prod]
  have e := MetaMathlibExt.natCard_nondegenerate_hermitian_subspaces 2 Nat.prime_two.isPrimePow
    (GaloisField.card 2 2 (by decide)) plane planeHerm planeNondeg k (hk.trans hd.ge)
  dsimp only at e
  rwa [hd] at e

example : regularCount 0 = 1 ∧ regularCount 1 = 2 ∧ regularCount 2 = 1 := by
  have h₀ := regularCount_eq 0 (by decide)
  have h₁ := regularCount_eq 1 (by decide)
  have h₂ := regularCount_eq 2 (by decide)
  norm_num [Finset.prod_Icc_succ_top] at h₀ h₁ h₂
  omega
