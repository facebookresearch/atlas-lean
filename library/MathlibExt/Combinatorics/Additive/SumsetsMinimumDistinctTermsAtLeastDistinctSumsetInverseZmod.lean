/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumset
public import MathlibExt.Combinatorics.Additive.NathansonRestrictedSumset
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
public import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTerms
public import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsDiasDaSilvaHamidoune
public import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetCardGeInt
public import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsPlagneMinNsmulCard
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring

/-!
# Inverse theorem for sums with at least `r` distinct terms modulo a prime

This file proves `MetaMathlibExt.atLeastDistinctSumset_inverse_zmod`: if `p` is prime,
`A ⊆ ℤ/pℤ` has `k ≥ 2` elements, `1 ≤ r ≤ k`, `h ≥ r + 2`, and the set `h^{(≥ r)} A` of sums of
`h` elements of `A` with at least `r` distinct terms has exactly `h(k - 1) - r(r - 1) + 1 ≤ p - 2`
elements, then `A` is an arithmetic progression of length `k`.

The proof writes `h^{(≥ r)} A = (h - r) A + r^∧ A`. The Cauchy–Davenport theorem, its iterated
form and the Dias da Silva–Hamidoune theorem then force `|(h - r) A| = (h - r)(k - 1) + 1`, and
Vosper's theorem for iterated sumsets turns this into an arithmetic progression.

## Main statements

* `MetaMathlibExt.atLeastDistinctSumset_inverse_zmod`

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 11 (`integers-2025-A12-thm-11`).
-/

namespace MetaMathlibExt

@[expose] public section

open scoped Pointwise

section Helpers

/-- The arithmetic identities splitting the target size across `(h - r) A + r^∧ A`. -/
private theorem card_split_identities (k r m : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    (r + m) * (k - 1) - r * (r - 1) = m * (k - 1) + r * (k - r) ∧
      r * k - r ^ 2 = r * (k - r) ∧ m * k - m = m * (k - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = s + 1 + j := ⟨k - (s + 1), by omega⟩
  have h1 : s + 1 + j - 1 = s + j := by omega
  have h2 : s + 1 - 1 = s := by omega
  have h3 : s + 1 + j - (s + 1) = j := by omega
  rw [h1, h2, h3]
  refine ⟨Nat.sub_eq_of_eq_add (by ring), Nat.sub_eq_of_eq_add (by ring),
    Nat.sub_eq_of_eq_add (by ring)⟩

/-- The restricted sumset `r^∧ A` is nonempty when `r ≤ |A|`. -/
private theorem restrictedSumset_nonempty {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (r : ℕ) (hrk : r ≤ A.card) : (restrictedSumset r A).Nonempty := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hrk
  refine ⟨∑ a ∈ B, a, ?_⟩
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_powersetCard]
  exact ⟨B, ⟨hBA, hB⟩, rfl⟩

end Helpers

/-- **Inverse theorem for sums with at least $r$ distinct terms modulo a prime.** Let $p$ be a
prime, let $A \subseteq \mathbb{Z}/p\mathbb{Z}$ be a set with $|A| = k \ge 2$, and let $r, h$ be
natural numbers with $1 \le r \le k$ and $h \ge r + 2$. Write $h^{(\ge r)}A$ for the set of sums
of $h$ elements of $A$, repetitions allowed, in which at least $r$ distinct elements occur. If
$|h^{(\ge r)}A| = h(k - 1) - r(r - 1) + 1$ and $h(k - 1) - r(r - 1) + 1 \le p - 2$, then $A$ is
an arithmetic progression of length $k$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 11 (`integers-2025-A12-thm-11`). -/
public theorem atLeastDistinctSumset_inverse_zmod {p : ℕ} (hp : p.Prime)
    (A : Finset (ZMod p)) (hk : 2 ≤ A.card) (r h : ℕ) (hr : 1 ≤ r) (hrk : r ≤ A.card)
    (hh : r + 2 ≤ h)
    (hcard : (atLeastDistinctSumset h r A).card = h * (A.card - 1) - r * (r - 1) + 1)
    (hsmall : h * (A.card - 1) - r * (r - 1) + 1 ≤ p - 2) :
    (A : Set (ZMod p)).IsAPOfLength A.card
    := by
  obtain ⟨m, rfl⟩ : ∃ m, h = r + m := ⟨h - r, by omega⟩
  have hm : 2 ≤ m := by omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e1, e2, e3⟩ := card_split_identities A.card r m hr hrk
  rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset A r (r + m) hr hrk (by omega),
    Nat.add_sub_cancel_left, e1] at hcard
  rw [e1] at hsmall
  -- Lower bounds for both summands and for their sum.
  have hB := cauchy_davenport_nsmul hp A hA m (by omega)
  have hC := dias_da_silva_hamidoune hp A hA r hr hrk
  have hS := ZMod.cauchy_davenport hp (hA.nsmul (n := m)) (restrictedSumset_nonempty A r hrk)
  rw [e3] at hB
  rw [e2] at hC
  -- Equality forces the iterated sumset to be minimal.
  have hBeq : (m • A).card = m * (A.card - 1) + 1 := by omega
  exact vosper_nsmul hp A hk m hm (by rw [e3]; exact hBeq) (by rw [e3]; omega)

end

end MetaMathlibExt
