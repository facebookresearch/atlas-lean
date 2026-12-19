/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# M-convex sets meet boxes in M-convex sets

A box in $\mathbb{N}^n$ is a product $I_1 \times \cdots \times I_n$ of intervals of $\mathbb{N}$,
encoded here as order-connected sets. The exchange step of an M-convex set moves one unit from a
coordinate where the first vector is larger to one where it is smaller, so each changed coordinate
stays between the two vectors' coordinates and the step stays in the box.

## References

* P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, the proof of Lemma 2.8
  (p. 10).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted

namespace LorentzianPolynomials

open Finsupp

/-- **M-convex sets meet boxes in M-convex sets.** Let $n$ be a natural number, let
$J \subseteq \mathbb{N}^n$ be M-convex, and let $I_1, \dots, I_n$ be intervals of $\mathbb{N}$,
that is, order-connected sets of natural numbers (possibly empty or unbounded). Then
$J \cap (I_1 \times \cdots \times I_n)$ is M-convex. The empty set counts as M-convex.

Source: P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, the proof of
Lemma 2.8 (p. 10), where it is stated without proof. -/
theorem isMConvex_inter_box {n : ℕ} {J : Set (Fin n →₀ ℕ)} (hJ : IsMConvex J)
    (I : Fin n → Set ℕ) (hI : ∀ i, (I i).OrdConnected) :
    IsMConvex (J ∩ {α | ∀ i, α i ∈ I i}) := by
  intro α hα β hβ i hi
  obtain ⟨j, hj, hmem⟩ := hJ α hα.1 β hβ.1 i hi
  refine ⟨j, hj, hmem, fun k => ?_⟩
  have hij : i ≠ j := by
    rintro rfl
    exact absurd hj (not_lt.mpr hi.le)
  by_cases hki : k = i
  · subst hki
    have hval : (α - Finsupp.single k 1 + Finsupp.single j 1 : Fin n →₀ ℕ) k = α k - 1 := by
      simp [hij]
    rw [hval]
    exact (hI k).out (hβ.2 k) (hα.2 k) ⟨by omega, by omega⟩
  · by_cases hkj : k = j
    · subst hkj
      have hval : (α - Finsupp.single i 1 + Finsupp.single k 1 : Fin n →₀ ℕ) k = α k + 1 := by
        simp [hij]
      rw [hval]
      exact (hI k).out (hα.2 k) (hβ.2 k) ⟨by omega, by omega⟩
    · have hval : (α - Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) k = α k := by
        simp [Ne.symm hki, Ne.symm hkj]
      rw [hval]
      exact hα.2 k

end LorentzianPolynomials

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted
