/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen

/-!
# Locally integer polynomial functions on cofinite sets of positive integers

A function on a cofinite subset of the positive integers is locally integer polynomial if
it is locally integer polynomial on a cofinite neighbourhood of each point. The finite-cover
argument follows `lip_sheaf_cofinite_int` in
`MathlibExt/Algebra/LocallyIntegerPolynomialCircuitCoeffDen.lean`, using positive tails of
arithmetic progressions for the two-set gluing hypothesis.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 4 (`integers-2025-A41-cor-4`).
-/

namespace MetaMathlibExt

/-- **Locally integer polynomial functions on cofinite sets of positive integers.** Let
$\mathbb{N}^+ = \{n \in \mathbb{Z} : n > 0\}$, let $U \subseteq \mathbb{N}^+$ with
$\mathbb{N}^+ \setminus U$ finite, let $f : \mathbb{Z} \to \mathbb{Z}$, and for
$S \subseteq \mathbb{Z}$ write $\mathrm{LIP}(S)$ for the ring of locally integer polynomial (LIP)
functions $S \to \mathbb{Z}$. Then the restriction of $f$ to $U$ lies in $\mathrm{LIP}(U)$ if and
only if every $a \in U$ lies in some $W \subseteq U$ with $\mathbb{N}^+ \setminus W$ finite such
that the restriction of $f$ to $W$ lies in $\mathrm{LIP}(W)$.

In the cofinite topology on $\mathbb{N}^+$ the nonempty open sets are the subsets with finite
complement, so this says that a function which is LIP on an open neighbourhood of each point of
a nonempty open set $U$ is LIP on $U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 4 (`integers-2025-A41-cor-4`). -/
public theorem lip_sheaf_cofinite_nat (U : Set ℤ) (hUS : U ⊆ {n | 0 < n})
    (hU : ({n : ℤ | 0 < n} \ U).Finite) (f : ℤ → ℤ) :
    (∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧ ({n : ℤ | 0 < n} \ W).Finite ∧
      W.domRestrict f ∈ lipSubring W) ↔ U.domRestrict f ∈ lipSubring U := by
  refine lip_sheaf_of_infinite_progression_intersections
    (fun W ↦ ({n : ℤ | 0 < n} \ W).Finite) hU f ?_
  intro A B hA hB a ha b _ hab
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hinj : Function.Injective (fun n : ℕ => a + (b - a) ^ 2 * (n : ℤ)) := by
    intro i j hij
    exact Nat.cast_injective (mul_left_cancel₀ (pow_ne_zero 2 hd) (add_left_cancel hij))
  refine ((Set.infinite_range_of_injective hinj).sdiff (hA.union hB)).mono ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  have hpos : 0 < a + (b - a) ^ 2 * (n : ℤ) :=
    lt_add_of_pos_of_le (hUS ha) (mul_nonneg (sq_nonneg (b - a)) (Nat.cast_nonneg n))
  have hmem := not_or.mp hn
  refine ⟨⟨?_, ?_⟩, (b - a) * (n : ℤ), ?_⟩
  · exact Classical.byContradiction fun hv => hmem.1 ⟨hpos, hv⟩
  · exact Classical.byContradiction fun hw => hmem.2 ⟨hpos, hw⟩
  · ring

end MetaMathlibExt
