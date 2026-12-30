/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Uniformly chosen forbidden residues

Choose one residue independently and uniformly at every modulus in a finite set
of positive moduli. The probability of avoiding them all factors using the
number of distinct residues represented by the test set at each modulus.
-/

open Finset
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

/-- One forbidden residue for each member of the finite set of moduli `S`. -/
public abbrev Draw (S : Finset ℕ) := ∀ p : S, Fin p.val

/-- The fraction of draws surviving a single test point when every modulus is positive. -/
@[expose] public def survival (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - 1 / (p : ℝ))

variable {S : Finset ℕ}

/-- Indicator that none of the members of `T` hits a forbidden residue in `a`. -/
@[expose] public def avoids (a : Draw S) (T : Finset ℕ) : ℝ :=
  if ∀ p : S, (a p).val ∉ T.image (· % p.val) then 1 else 0

/-- A draw avoids the empty set. -/
@[simp] public lemma avoids_empty (a : Draw S) : avoids a ∅ = 1 := by simp [avoids]

/-- The avoidance indicator lies in the closed unit interval. -/
public lemma avoids_bounds (a : Draw S) (T : Finset ℕ) :
    0 ≤ avoids a T ∧ avoids a T ≤ 1 := by
  unfold avoids
  split <;> norm_num

/-- Avoidance of a union is the product of the two indicators, even for
overlapping sets. -/
public lemma avoids_union (a : Draw S) (U V : Finset ℕ) :
    avoids a (U ∪ V) = avoids a U * avoids a V := by
  simp only [avoids, image_union, mem_union, not_or, forall_and]
  split_ifs <;> grind

/-- For a singleton, avoidance is one exactly when each chosen residue differs
from the remainder of the test point. -/
public lemma avoids_singleton (a : Draw S) (n : ℕ) :
    avoids a {n} = if ∀ p : S, (a p).val ≠ n % p.val then 1 else 0 := by
  simp [avoids]

private lemma count_misses (T : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ u : Fin p, if u.val ∉ T.image (· % p) then (1 : ℝ) else 0) =
      (p : ℝ) - (T.image (· % p)).card := by
  have hs : T.image (· % p) ⊆ range p := by
    intro n hn
    obtain ⟨m, -, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have h := card_le_card hs
  rw [card_range] at h
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ∉ T.image (· % p) then (1 : ℝ) else 0),
    sum_boole]
  rw [show {u ∈ range p | u ∉ T.image (· % p)} = range p \ T.image (· % p) by
    ext; simp, card_sdiff_of_subset hs, card_range, Nat.cast_sub h]

/-- For positive moduli, the probability of avoiding a finite set is the product
over the moduli of one minus the fraction of residues the set occupies. -/
public theorem expect_avoids (hS : ∀ p ∈ S, 0 < p) (T : Finset ℕ) :
    𝔼 a : Draw S, avoids a T =
      ∏ p ∈ S, (1 - (T.image (· % p)).card / (p : ℝ)) := by
  let f (p : S) (u : Fin p.val) := if u.val ∉ T.image (· % p.val) then (1 : ℝ) else 0
  have he (a : Draw S) : avoids a T = ∏ p : S, f p (a p) := by
    simp only [avoids, f, Fintype.prod_boole]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum f, Fintype.card_pi, Nat.cast_prod,
    ← prod_div_distrib, prod_subtype S (fun _ => Iff.rfl)]
  apply prod_congr rfl
  intro p _
  have hp := hS _ p.property
  unfold f
  rw [count_misses T hp, Fintype.card_fin, sub_div, div_self (by positivity)]

/-- With positive moduli each singleton has avoidance probability `survival S`. -/
public lemma expect_avoids_singleton (hS : ∀ p ∈ S, 0 < p) (n : ℕ) :
    𝔼 a : Draw S, avoids a {n} = survival S := by
  simp [expect_avoids hS, survival]

/-- When every modulus exceeds one, the single-point survival product lies in `(0,1]`. -/
public theorem survival_bounds (hS : ∀ p ∈ S, 1 < p) :
    0 < survival S ∧ survival S ≤ 1 := by
  have h (p : ℕ) (hp : p ∈ S) : 0 < 1 - 1 / (p : ℝ) := by
    have hp' : 1 < (p : ℝ) := by exact_mod_cast hS p hp
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp')
  exact ⟨prod_pos h, prod_le_one₀ (fun p hp => (h p hp).le)
    (fun p _ => sub_le_self _ (by positivity))⟩

end

end MathlibExt.NumberTheory.GapCover
