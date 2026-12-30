/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Polynomial.DedekindMertens
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Ring

/-!
# Testing the degree bound in the Dedekind–Mertens formula

Take the coefficient ring $R = \mathbb{Z}[\sqrt{-5}][x,y]$, and form $f=x+yX$ and
$g=x-yX$ in a third variable. The mixed term $xy$ belongs to $c(f)c(g)$ but not
$c(fg)$. Multiplication by one copy of $c(f)$ restores equality.
-/

open Polynomial Ideal

private abbrev R := Polynomial (Polynomial (Zsqrtd (-5)))

local notation "x" => (C X : R)
local notation "y" => (X : R)
local notation "f" => (C x + monomial 1 y)
local notation "g" => (C x + monomial 1 (-y))

private theorem product_form : f * g = C (x ^ 2) - monomial 2 (y ^ 2) := by
  simp only [← C_mul_X_pow_eq_monomial, pow_one, map_neg, map_pow]
  ring

private theorem content_difference {S : Type*} [instS : CommRing S] (a b : S) (n : ℕ) (hn : n ≠ 0) :
    (C a - monomial n b).contentIdeal = span {a, b} := by
  let p := C a - monomial n b
  have h₀ : p.coeff 0 = a := by simp [p, coeff_monomial, hn]
  have hₙ : p.coeff n = -b := by simp [p, coeff_C, coeff_monomial, hn]
  change p.contentIdeal = _
  apply le_antisymm
  · rw [contentIdeal_def, span_le]
    intro r hr
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hr
    by_cases hi : i = 0
    · subst i
      exact h₀ ▸ subset_span (Set.mem_insert _ _)
    by_cases hj : n = i
    · subst i
      rw [hₙ, SetLike.mem_coe]
      exact neg_mem (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simp [p, coeff_monomial, coeff_C, hi, hj]
  · rw [span_le]
    intro r hr
    rcases Set.mem_insert_iff.mp hr with h | h
    · simpa only [h, ← h₀, SetLike.mem_coe] using p.coeff_mem_contentIdeal 0
    · rw [Set.mem_singleton_iff.mp h, ← neg_neg b, ← hₙ, SetLike.mem_coe]
      exact neg_mem (p.coeff_mem_contentIdeal n)

-- Neither generator of the product content contributes a term of bidegree (1, 1).
private theorem mixed_not_mem : x * y ∉ contentIdeal (f * g) := by
  rw [product_form, content_difference _ _ 2 (by decide)]
  intro hxy
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hxy
  have hcoeff := congrArg (fun p : R ↦ (p.coeff 1).coeff 1) hab
  simp only [← map_pow, coeff_add, coeff_mul_C, coeff_mul_X_pow', coeff_mul_X,
    coeff_C_zero, coeff_X_one, Nat.not_ofNat_le_one, ↓reduceIte, add_zero] at hcoeff
  exact zero_ne_one hcoeff

private theorem strict_product : contentIdeal (f * g) < contentIdeal f * contentIdeal g := by
  refine lt_iff_le_not_ge.mpr ⟨contentIdeal_mul_le_mul_contentIdeal f g, ?_⟩
  intro h
  apply mixed_not_mem
  apply h
  have hf : y ∈ contentIdeal f := by simpa [coeff_monomial] using coeff_mem_contentIdeal f 1
  have hg : x ∈ contentIdeal g := by simpa [coeff_monomial] using coeff_mem_contentIdeal g 0
  simpa only [mul_comm] using Ideal.mul_mem_mul hf hg

private theorem corrected_product :
    span {x, y} * span {x ^ 2, y ^ 2} = (span {x, y} : Ideal R) ^ 3 := by
  have hf : contentIdeal f = span {x, y} := by
    simpa only [map_neg, sub_neg_eq_add, span_pair_neg] using
      content_difference x (-y) 1 one_ne_zero
  have hg : contentIdeal g = span {x, y} := by
    simpa only [map_neg, sub_eq_add_neg] using content_difference x y 1 one_ne_zero
  have hdeg : natDegree g ≤ 1 := natDegree_add_le_of_degree_le (by simp) (natDegree_monomial_le _)
  have h := contentIdeal_dedekindMertens f g 1 hdeg
  rw [product_form, content_difference _ _ 2 (by decide), hf, hg, pow_one, ← pow_succ] at h
  exact h

private theorem constant_factor : contentIdeal (f * C x) = contentIdeal f * span {x} := by
  simpa using contentIdeal_dedekindMertens f (C x) 0 (by simp)
