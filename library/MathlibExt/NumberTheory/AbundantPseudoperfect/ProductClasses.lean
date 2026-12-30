/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbundantPseudoperfect.TailMerge
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Products of fixed numbers of distinct primes

Prime factors recover the subset used in a product. Distinct subsets
therefore give distinct summands, and different cardinalities give
disjoint sets of summands.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

/-- Products of the `k`-element subsets of `P`. -/
@[expose] public def layer (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P.powersetCard k).image fun Q ↦ ∏ q ∈ Q, q

variable {P Q : Finset ℕ} {k X Y v : ℕ}

/-- If every member of `P` is prime, products identify subsets of `P` by
`Nat.primeFactors_prod`. -/
public lemma prod_injective (hp : ∀ p ∈ P, Nat.Prime p)
    {R : Finset ℕ} (hq : Q ⊆ P) (hr : R ⊆ P)
    (he : (∏ q ∈ Q, q) = ∏ r ∈ R, r) : Q = R := by
  have h := congrArg Nat.primeFactors he
  rwa [Nat.primeFactors_prod (fun q h ↦ hp q (hq h)),
    Nat.primeFactors_prod (fun r h ↦ hp r (hr h))] at h

/-- The products of `k` distinct elements of a prime set are counted by the
binomial coefficient. -/
public theorem card_layer (hp : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    (layer P k).card = P.card.choose k := by
  unfold layer
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
  exact fun _ h _ h' ↦ prod_injective hp (Finset.mem_powersetCard.mp h).1
    (Finset.mem_powersetCard.mp h').1

/-- For a prime set, each product in layer `k` has exactly `k` distinct prime factors. -/
public lemma layer_rank (hp : ∀ p ∈ P, Nat.Prime p) (hv : v ∈ layer P k) :
    v.primeFactors.card = k := by
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hQ
  rw [Nat.primeFactors_prod fun q hq ↦ hp q (hs hq), hc]

/-- If `k` is smaller than the size of the prime set, all products in the
`k`th layer are proper divisors of the whole product. -/
public theorem layer_proper (hp : ∀ p ∈ P, Nat.Prime p) (hk : k < P.card) :
    layer P k ⊆ (∏ p ∈ P, p).properDivisors := by
  intro v hv
  have hvk := layer_rank hp hv
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hs, -⟩ := Finset.mem_powersetCard.mp hQ
  have hd := Finset.prod_dvd_prod_of_subset Q P (fun x ↦ x) hs
  refine Nat.mem_properDivisors.mpr ⟨hd, lt_of_le_of_ne
    (Nat.le_of_dvd (Finset.prod_pos fun p h ↦ (hp p h).pos) hd) ?_⟩
  intro he
  rw [he, Nat.primeFactors_prod hp] at hvk
  omega

/-- The products of `k` elements of `P ⊆ [X,Y]` lie in `[X^k,Y^k]`. -/
public theorem layer_bounds (hP : ∀ p ∈ P, X ≤ p ∧ p ≤ Y) (hv : v ∈ layer P k) :
    X ^ k ≤ v ∧ v ≤ Y ^ k := by
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hQ
  rw [← hc, ← Finset.prod_const, ← Finset.prod_const]
  exact ⟨Finset.prod_le_prod fun q hq ↦ (hP q (hs hq)).1,
    Finset.prod_le_prod fun q hq ↦ (hP q (hs hq)).2⟩

/-- The first layer is the original set. -/
public theorem layer_one (P : Finset ℕ) : layer P 1 = P := by
  ext p
  simp [layer, Finset.card_eq_one]

/-- For a set of primes, dividing the product by each prime gives
members of the layer one below the full size. -/
public lemma quotients_subset_layer (hp : ∀ p ∈ P, Nat.Prime p) :
    P.image ((∏ p ∈ P, p) / ·) ⊆ layer P (P.card - 1) := by
  intro v hv
  obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨P.erase p, Finset.mem_powersetCard.mpr
    ⟨Finset.erase_subset .., Finset.card_erase_of_mem h⟩,
    Nat.eq_div_of_mul_eq_left (hp p h).ne_zero (Finset.prod_erase_mul _ _ h)⟩

end MathlibExt.NumberTheory.AbundantPseudoperfect
