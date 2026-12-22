/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumExistsIsLeastNLagrangeSpectrumNMarkoffSpectrum

open MetaMathlibExt

-- For `n = 6` the infima of the two spectra coincide, since both are attained at one point.
example : sInf (nLagrangeSpectrum 6) = sInf (nMarkoffSpectrum 6) := by
  obtain ⟨α, hL, hM⟩ := exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum 6 (by omega)
  rw [hL.csInf_eq, hM.csInf_eq]

-- The Lagrange conjunct for `n = 6`: some irrational attains the minimum, and the minimum
-- bounds every finite value of the $6$-Lagrange approximability.
example : ∃ α : ℝ, (∃ ξ : ℝ, Irrational ξ ∧ nLagrangeApproximability 6 ξ = α) ∧
    ∀ ξ : ℝ, Irrational ξ → ∀ β : ℝ, nLagrangeApproximability 6 ξ = β → α ≤ β := by
  obtain ⟨α, hL, -⟩ := exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum 6 (by omega)
  exact ⟨α, hL.1, fun ξ hξ β hβ => hL.2 ⟨ξ, hξ, hβ⟩⟩

-- The Markoff conjunct for `n = 12`: a pair of distinct irrationals attains the minimum, and the
-- minimum bounds every finite value of the $12$-Markoff approximability.
example : ∃ α : ℝ,
    (∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧ nMarkoffApproximability 12 ξ ξ' = α) ∧
    ∀ ξ ξ' : ℝ, Irrational ξ → Irrational ξ' → ξ ≠ ξ' → ∀ β : ℝ,
      nMarkoffApproximability 12 ξ ξ' = β → α ≤ β := by
  obtain ⟨α, -, hM⟩ := exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum 12 (by omega)
  exact ⟨α, hM.1, fun ξ ξ' hξ hξ' hne β hβ => hM.2 ⟨ξ, ξ', hξ, hξ', hne, hβ⟩⟩

-- The common minimum lies in both spectra: an irrational realizes it as a $4$-Lagrange value
-- and a pair of distinct irrationals realizes it as a $4$-Markoff value.
example : ∃ α : ℝ, α ∈ nLagrangeSpectrum 4 ∩ nMarkoffSpectrum 4 ∧
    ∀ β ∈ nLagrangeSpectrum 4 ∪ nMarkoffSpectrum 4, α ≤ β := by
  obtain ⟨α, hL, hM⟩ := exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum 4 (by omega)
  exact ⟨α, ⟨hL.1, hM.1⟩, fun β hβ => hβ.elim (fun h => hL.2 h) (fun h => hM.2 h)⟩

-- Any least element of the $n$-Lagrange spectrum is automatically least in the $n$-Markoff
-- spectrum, because least elements are unique.
example (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : IsLeast (nLagrangeSpectrum n) α) :
    IsLeast (nMarkoffSpectrum n) α := by
  obtain ⟨β, hL, hM⟩ := exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum n hn
  rwa [hα.unique hL]

-- Combined with the divisibility inclusion `M₆ ⊆ M₁`, the classical minimum is at most the
-- minimum for `n = 6`, for both spectra.
example : ∃ α β : ℝ, IsLeast (nLagrangeSpectrum 1) α ∧ IsLeast (nMarkoffSpectrum 1) α ∧
    IsLeast (nLagrangeSpectrum 6) β ∧ IsLeast (nMarkoffSpectrum 6) β ∧ α ≤ β := by
  obtain ⟨α, hL1, hM1⟩ := exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum 1 le_rfl
  obtain ⟨β, hL6, hM6⟩ := exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum 6 (by omega)
  exact ⟨α, β, hL1, hM1, hL6, hM6,
    hM1.2 ((nSpectrum_subset_of_dvd 1 6 le_rfl (one_dvd 6) (by omega)).2.2 hM6.1)⟩
