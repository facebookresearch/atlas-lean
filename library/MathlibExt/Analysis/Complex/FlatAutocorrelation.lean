/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum.BigOperators

/-!
# Finitely supported sequences with trivial autocorrelation

A finitely supported unit-norm sequence `v : ℤ → ℂ` whose aperiodic autocorrelations
`∑ i, v i * conj (v (i + d))` vanish for all shifts `d > 0` is a single spike: some `v k` has
`|v k| ^ 2 = 1` and all other entries vanish. For the largest shift `d = max s - min s` the
autocorrelation is the single product `v (min s) * conj (v (max s))`, which is nonzero unless the
support is a single point.

## Main results

* `Complex.exists_single_of_autocorrelation_eq_zero`
-/

@[expose] public section

namespace Complex

/-- If `v` has nonzero support exactly the finite set `s`, `∑ i ∈ s, normSq (v i) = 1`, and
`∑ i ∈ s, v i * star (v (i + d)) = 0` for every `d > 0`, then `v` is a unit spike at some `k`. -/
theorem exists_single_of_autocorrelation_eq_zero
    (v : ℤ → ℂ)
    (s : Finset ℤ)
    (hsupport : ∀ i : ℤ, v i ≠ 0 ↔ i ∈ s)
    (hnorm : (∑ i ∈ s, Complex.normSq (v i)) = 1)
    (hflat : ∀ d : ℤ, d > 0 →
      (∑ i ∈ s, v i * star (v (i + d))) = 0) :
    ∃ k : ℤ, Complex.normSq (v k) = 1 ∧
      ∀ i : ℤ, i ≠ k → v i = 0 := by
  classical
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hnorm
    norm_num at hnorm
  let a : ℤ := s.min' hs
  let b : ℤ := s.max' hs
  have ha : a ∈ s := by
    dsimp [a]
    exact Finset.min'_mem s hs
  have hb : b ∈ s := by
    dsimp [b]
    exact Finset.max'_mem s hs
  have hab : a ≤ b := by
    simpa [a] using (Finset.min'_le s b hb)
  have hab_eq : a = b := by
    by_contra hne
    have hablt : b > a := by
      omega
    have hdpos : b - a > 0 := by
      omega
    have hsum :
        (∑ i ∈ s, v i * star (v (i + (b - a)))) =
          v a * star (v b) := by
      calc
        (∑ i ∈ s, v i * star (v (i + (b - a)))) =
            v a * star (v (a + (b - a))) := by
          apply Finset.sum_eq_single a
          · intro i hi hia
            have hai : a ≤ i := by
              simpa [a] using (Finset.min'_le s i hi)
            have hialt : i > a := by
              omega
            have hbig : i + (b - a) > b := by
              omega
            have hnot : i + (b - a) ∉ s := by
              intro himem
              have hle : i + (b - a) ≤ b := by
                simpa [b] using
                  (Finset.le_max' s (i + (b - a)) himem)
              omega
            have hvzero : v (i + (b - a)) = 0 := by
              by_contra hn
              exact hnot ((hsupport _).mp hn)
            simp [hvzero]
          · simp [ha]
        _ = v a * star (v b) := by
          have heq : a + (b - a) = b := by
            omega
          rw [heq]
    have hzero :
        (∑ i ∈ s, v i * star (v (i + (b - a)))) = 0 :=
      hflat (b - a) hdpos
    have hprod : v a * star (v b) = 0 := by
      calc
        v a * star (v b) =
            (∑ i ∈ s, v i * star (v (i + (b - a)))) :=
          hsum.symm
        _ = 0 := hzero
    have hva : v a ≠ 0 := (hsupport a).mpr ha
    have hvb : v b ≠ 0 := (hsupport b).mpr hb
    have hcvb : star (v b) ≠ 0 := by
      intro hc
      apply hvb
      have hc' := congrArg (star : ℂ → ℂ) hc
      simpa using hc'
    exact (mul_ne_zero hva hcvb) hprod
  have hs_single : s = {a} := by
    ext i
    constructor
    · intro hi
      have hai : a ≤ i := by
        simpa [a] using (Finset.min'_le s i hi)
      have hib : i ≤ b := by
        simpa [b] using (Finset.le_max' s i hi)
      have hia : i = a := by
        omega
      simpa using hia
    · intro hi
      have hia : i = a := by
        simpa using hi
      subst i
      exact ha
  have hna : Complex.normSq (v a) = 1 := by
    rw [hs_single] at hnorm
    simpa using hnorm
  refine ⟨a, hna, ?_⟩
  intro i hia
  by_contra hvi
  have hi : i ∈ s := (hsupport i).mp hvi
  rw [hs_single] at hi
  have hia' : i = a := by
    simpa using hi
  exact hia hia'

end Complex
