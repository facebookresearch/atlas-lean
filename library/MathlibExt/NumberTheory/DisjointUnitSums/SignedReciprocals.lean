/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.SlopeExpansion
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic.Ring

/-!
# Collecting signed reciprocal sums

In a prime field, keep the positive and negative terms of signed reciprocal
sums as two multisets of denominators. Their sizes bound each multiplicity.
When these sums cover the field with uniform size bounds, translating all
the sums by the same amount gives a cover with nonnegative coefficients.
-/

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {P Q : Finset ℕ} {r s : ℕ} {x y : ZMod p}

private def Terms (P : Finset ℕ) (r : ℕ) (x : ZMod p) :=
  ∃ m : Multiset ℕ, m.toFinset ⊆ P ∧ m.card = r ∧ (m.map fun n : ℕ => (n : ZMod p)⁻¹).sum = x

private theorem Terms.add (hx : Terms P r x) (hy : Terms P s y) : Terms P (r + s) (x + y) := by
  obtain ⟨m, hm, rfl, rfl⟩ := hx
  obtain ⟨n, hn, rfl, rfl⟩ := hy
  exact ⟨m + n, by simpa using union_subset hm hn, by simp, by simp⟩

private theorem Terms.mul (hx : Terms P r x) (hy : Terms Q s y) :
    Terms (P * Q) (r * s) (x * y) := by
  obtain ⟨m, hm, rfl, rfl⟩ := hx
  obtain ⟨n, hn, rfl, rfl⟩ := hy
  refine ⟨(m ×ˢ n).map fun z => z.1 * z.2, ?_, by simp [Multiset.card_product], ?_⟩
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ha)
    obtain ⟨hu, hv⟩ := Multiset.mem_product.mp hz
    exact mul_mem_mul (hm (Multiset.mem_toFinset.mpr hu)) (hn (Multiset.mem_toFinset.mpr hv))
  · change (((Multiset.product m n).map (fun z => z.1 * z.2)).map
      fun a : ℕ => (a : ZMod p)⁻¹).sum = _
    simp only [Multiset.product, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
      Function.comp_def, Nat.cast_mul, mul_inv, Multiset.sum_map_mul_left,
      Multiset.sum_map_mul_right]

private def Balanced (P : Finset ℕ) (r : ℕ) (x : ZMod p) :=
  ∃ a b : ZMod p, Terms P r a ∧ Terms P r b ∧ a - b = x

private theorem Balanced.add (hx : Balanced P r x) (hy : Balanced P s y) :
    Balanced P (r + s) (x + y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, rfl⟩ := hy
  exact ⟨_, _, ha.add hc, hb.add hd, by ring⟩

private theorem Balanced.mul (hx : Balanced P r x) (hy : Balanced Q s y) :
    Balanced (P * Q) (r * s + r * s) (x * y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, rfl⟩ := hy
  exact ⟨_, _, (ha.mul hc).add (hb.mul hd), (ha.mul hd).add (hb.mul hc), by ring⟩

private theorem Balanced.enlarge (hx : Balanced P r x) (h : P ⊆ Q) : Balanced Q r x := by
  obtain ⟨a, b, ⟨m, hm, h₁⟩, ⟨n, hn, h₂⟩, e⟩ := hx
  exact ⟨a, b, ⟨m, hm.trans h, h₁⟩, ⟨n, hn.trans h, h₂⟩, e⟩

private theorem Terms.coeff (hx : Terms P r x) :
    ∃ f : ℕ → ℕ, (∀ n, f n ≤ r) ∧ ∑ n ∈ P, (f n : ZMod p) * (n : ZMod p)⁻¹ = x := by
  obtain ⟨m, hm, rfl, rfl⟩ := hx
  refine ⟨fun n => m.count n, fun n => Multiset.count_le_card n m, ?_⟩
  rw [sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine (sum_subset hm fun n _ h => ?_).symm
  simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr h)]

private theorem translate (h : ∀ a : ZMod p, Balanced P r a) (x : ZMod p) :
    ∃ f : ℕ → ℕ, (∀ n, f n ≤ 2 * r) ∧ ∑ n ∈ P, (f n : ZMod p) * (n : ZMod p)⁻¹ = x := by
  obtain ⟨a, b, ha, hb, he⟩ := h (x - ∑ n ∈ P, (r : ZMod p) * (n : ZMod p)⁻¹)
  obtain ⟨f, hf, hfa⟩ := ha.coeff
  obtain ⟨g, hg, hgb⟩ := hb.coeff
  refine ⟨fun n => f n + r - g n, fun n => by dsimp; have := hf n; omega, ?_⟩
  have heq (n : ℕ) := Nat.cast_sub (R := ZMod p) ((hg n).trans (Nat.le_add_left r (f n)))
  simp only [heq,
    Nat.cast_add, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, hfa, hgb]
  rw [add_sub_right_comm, he, sub_add_cancel]

@[expose] public section

/-- The set of sums in `ZMod p` of inverses of the elements of each `r`-element subset of `P`,
with the inverse of zero taken to be zero. -/
def seeds (p r : ℕ) (P : Finset ℕ) :=
  (P.powersetCard r).image fun S : Finset ℕ => ∑ n ∈ S, (n : ZMod p)⁻¹

/-- The set of all products of two or four elements of `P`, allowing repetition. -/
def products (P : Finset ℕ) := (P * P) * (P * P) ∪ P * P

/-- The natural number `3r²`, counting three blocks of `r²` terms each. -/
def width (r : ℕ) := r * r + r * r + r * r

/-- The natural number `2(k² + k² + k + k)` with `k = 3r²`, used to bound the coefficients of the
reciprocal sums. -/
def budget (r : ℕ) :=
  let k := width r
  2 * (k * k + k * k + k + k)

end

private theorem balanced_triple (hx : x ∈ tripleDifference (seeds p r P)) :
    Balanced (P * P) (width r) x := by
  let B := seeds p r P
  have hB {a} (h : a ∈ B) : Terms P r a := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp h
    obtain ⟨hP, hr⟩ := mem_powersetCard.mp hS
    exact ⟨S.val, by simpa, hr, rfl⟩
  have hD {d} (h : d ∈ B * B - B * B) : Balanced (P * P) (r * r) d := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp h
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp ha
    obtain ⟨w, hw, z, hz, rfl⟩ := mem_mul.mp hb
    exact ⟨_, _, (hB hu).mul (hB hv), (hB hw).mul (hB hz), rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp ha
  exact ((hD hu).add (hD hv)).add (hD hb)

/-- Let `p` be prime and `b` the size of `seeds p r P`. If `1 < b`, `2 b² ≤ p`, and `16 p³ < b⁸`,
then for every residue `x` modulo `p` there is a function `f : ℕ → ℕ` bounded above by `budget r`
such that the sum of `f n` times the inverse of `n` over `products P` is `x`, taking the inverse
of zero to be zero. -/
public theorem coefficient_cover (hb : 1 < (seeds p r P).card)
    (hs : 2 * (seeds p r P).card ^ 2 ≤ p) (hl : 16 * p ^ 3 < (seeds p r P).card ^ 8)
    (x : ZMod p) :
    ∃ f : ℕ → ℕ, (∀ n, f n ≤ budget r) ∧
      ∑ n ∈ products P, (f n : ZMod p) * (n : ZMod p)⁻¹ = x := by
  let C := tripleDifference (seeds p r P)
  apply translate
  intro a
  have ha : a ∈ C * C + C + C := by
    rw [show C * C + C + C = univ from tripleDifference_cover _ hb hs hl]
    exact mem_univ _
  obtain ⟨b, hb, w, hw, rfl⟩ := mem_add.mp ha
  obtain ⟨c, hc, z, hz, rfl⟩ := mem_add.mp hb
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hc
  have h := ((balanced_triple hu).mul (balanced_triple hv)).enlarge
    (subset_union_left (s₂ := P * P))
  exact (h.add ((balanced_triple hz).enlarge subset_union_right)).add
    ((balanced_triple hw).enlarge subset_union_right)

end MathlibExt.NumberTheory.DisjointUnitSums
