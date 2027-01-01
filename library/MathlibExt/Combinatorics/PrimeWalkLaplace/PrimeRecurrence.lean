/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.FiniteSpectrum
import MathlibExt.Combinatorics.PrimeWalkLaplace.ShiftedObstruction
import Mathlib.Tactic

/-!
# Recurrence at shifted prime distances

If arbitrarily long intervals have subsets of fixed positive relative size missing all
differences of one of the forms `p - 1` or `p + 1`, the finite spectra solve every
finite collection of the corresponding moment equations. Compactness gives a single
probability satisfying them all, contradicting the obstruction for shifted primes.
-/

open Finset MeasureTheory

namespace MathlibExt.Combinatorics.PrimeWalk

private lemma closed_moment (e p : ℕ) (c : ℝ) :
    IsClosed {μ : ProbabilityMeasure Circle | ∫ z, wave e p z ∂μ = c} :=
  isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨wave e p, continuous_wave e p⟩ : C(Circle, ℝ))) continuous_const

/-- Fix a positive integer `D` and choose `e = 0` or `e = 2`. For every sufficiently
large `N`, any subset `A` of `{0,...,N-1}` with `N ≤ D |A|` contains a pair
`x, x + (p + e - 1)` for some prime `p`. -/
public theorem shifted_pair {D e : ℕ} (hD : 0 < D) (he : e = 0 ∨ e = 2) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ A : Finset ℕ, A ⊆ range N → N ≤ D * A.card →
      ∃ p : ℕ, p.Prime ∧ ∃ x ∈ A, x + (p + e - 1) ∈ A := by
  by_contra! h
  let c := -1 / (2 * (D : ℝ) - 1)
  let F (p : {p : ℕ // p.Prime}) :=
    {μ : ProbabilityMeasure Circle | ∫ z, wave e p.val z ∂μ = c}
  have hf (s : Finset {p : ℕ // p.Prime}) :
      (Set.univ ∩ ⋂ p ∈ s, F p).Nonempty := by
    let d (p : {p : ℕ // p.Prime}) := p.val + e - 1
    obtain ⟨N, hN, A, hA, hd, hn⟩ := h (s.sup d + 1)
    obtain ⟨μ, hμ⟩ := finite_spectrum hD (by omega) hA hd
    refine ⟨μ, Set.mem_univ _, Set.mem_iInter₂.mpr fun p hp => ?_⟩
    exact hμ e p.val (lt_of_le_of_lt (le_sup (f := d) hp) hN) (hn p p.property)
  obtain ⟨μ, _, hm⟩ := isCompact_univ.inter_iInter_nonempty F
    (fun p => closed_moment e p c) hf
  have hμ (p : ℕ) (hp : p.Prime) : ∫ z, wave e p z ∂μ = c :=
    Set.mem_iInter.mp hm ⟨p, hp⟩
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hc : c < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  exact hc.not_ge (shifted_moment_nonneg he hμ)

end MathlibExt.Combinatorics.PrimeWalk
