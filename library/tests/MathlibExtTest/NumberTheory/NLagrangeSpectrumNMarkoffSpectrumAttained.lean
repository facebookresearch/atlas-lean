/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumNMarkoffSpectrumAttained
import Mathlib.Tactic.Positivity

open MetaMathlibExt

-- A linear form `s - t ξ` with `(s, t) ≠ 0` never vanishes at an irrational `ξ`.
private theorem linear_ne_zero {ξ : ℝ} (hξ : Irrational ξ) {s t : ℤ} (hst : (s, t) ≠ 0) :
    (s : ℝ) - t * ξ ≠ 0 := by
  intro h
  by_cases ht : t = 0
  · subst ht
    have hs : s = 0 := by simpa using h
    exact hst (by rw [hs]; rfl)
  · exact (irrational_intCast_mul_iff.mpr ⟨ht, hξ⟩).ne_int s (by linarith)

-- Every element of the `n`-Markoff spectrum is the value of an attained summand, so it is
-- strictly positive.
example (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : α ∈ nMarkoffSpectrum n) : 0 < α := by
  obtain ⟨ξ, ξ', hξ, hξ', hne, -, s, t, hst, hval⟩ := nMarkoffSpectrum_attained n hn α hα
  rw [← EReal.coe_injective hval]
  have hg : (0 : ℝ) < Int.gcd t n :=
    by exact_mod_cast Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (by omega : n ≠ 0))
  have hd : 0 < |ξ - ξ'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h1 := abs_pos.mpr (linear_ne_zero hξ hst)
  have h2 := abs_pos.mpr (linear_ne_zero hξ' hst)
  positivity

-- The supremum defining `μ_n(ξ, ξ')` is a maximum: the attained summand dominates every other
-- summand.
example (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : α ∈ nMarkoffSpectrum n) :
    ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧ ∃ s t : ℤ, (s, t) ≠ 0 ∧
      ∀ s' t' : ℤ, (s', t') ≠ 0 →
        (Int.gcd t' n : ℝ) * |ξ - ξ'| / (|(s' : ℝ) - t' * ξ| * |(s' : ℝ) - t' * ξ'|) ≤
          (Int.gcd t n : ℝ) * |ξ - ξ'| / (|(s : ℝ) - t * ξ| * |(s : ℝ) - t * ξ'|) := by
  obtain ⟨ξ, ξ', hξ, hξ', hne, hμ, s, t, hst, hval⟩ := nMarkoffSpectrum_attained n hn α hα
  refine ⟨ξ, ξ', hξ, hξ', hne, s, t, hst, fun s' t' h => ?_⟩
  have hle := le_iSup (fun st : {p : ℤ × ℤ // p ≠ 0} =>
    ((((Int.gcd st.1.2 n : ℝ) * |ξ - ξ'| /
      (|(st.1.1 : ℝ) - st.1.2 * ξ| * |(st.1.1 : ℝ) - st.1.2 * ξ'|)) : ℝ) : EReal))
    ⟨(s', t'), h⟩
  change _ ≤ nMarkoffApproximability n ξ ξ' at hle
  rw [hμ, ← hval] at hle
  exact_mod_cast hle

-- For `n = 6`, an element of `M_6` lies in `M_1`, where the weight `gcd(t, 1)` is `1`: the
-- classical Markoff supremum is attained by a pair of distinct irrationals.
example (α : ℝ) (hα : α ∈ nMarkoffSpectrum 6) :
    ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧ nMarkoffApproximability 1 ξ ξ' = α ∧
      ∃ s t : ℤ, (s, t) ≠ 0 ∧
        ((|ξ - ξ'| / (|(s : ℝ) - t * ξ| * |(s : ℝ) - t * ξ'|) : ℝ) : EReal) = α := by
  have h1 := (nSpectrum_subset_of_dvd 1 6 le_rfl (one_dvd 6) (by norm_num)).2.2 hα
  obtain ⟨ξ, ξ', hξ, hξ', hne, hμ, s, t, hst, hval⟩ := nMarkoffSpectrum_attained 1 le_rfl α h1
  exact ⟨ξ, ξ', hξ, hξ', hne, hμ, s, t, hst, by simpa using hval⟩

-- For `n = 6`, the same element also lies in `M_2` and `M_3`, and each of these
-- intermediate spectra attains it with its own weight `gcd(t, d)`.
example (α : ℝ) (hα : α ∈ nMarkoffSpectrum 6) :
    ∀ d ∈ ({2, 3} : Finset ℕ), ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧
      nMarkoffApproximability d ξ ξ' = α ∧ ∃ s t : ℤ, (s, t) ≠ 0 ∧
        (((Int.gcd t d : ℝ) * |ξ - ξ'| /
          (|(s : ℝ) - t * ξ| * |(s : ℝ) - t * ξ'|) : ℝ) : EReal) = α := by
  intro d hd
  have hd' : 1 ≤ d ∧ d ∣ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> norm_num
  exact nMarkoffSpectrum_attained d hd'.1 α
    ((nSpectrum_subset_of_dvd d 6 hd'.1 hd'.2 (by norm_num)).1.2 hα)
