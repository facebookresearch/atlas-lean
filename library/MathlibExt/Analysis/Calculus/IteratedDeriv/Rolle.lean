/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Iterated Rolle's theorem

Copied from a prior formalization in
`FormalizedPapers/Analysis/DickeSeelmannVeselic2022/HermiteUncertainty/Main.lean`.
See Dicke, Seelmann, and Veselić,
*Uncertainty principle for Hermite functions and null-controllability with sensor sets of
decaying density* ([arXiv:2201.11703](https://arxiv.org/abs/2201.11703)).
-/

public section

open scoped ContDiff

/-- Start with $f^{(0)} = f$. At each step use the ordinary derivative where it exists and zero
everywhere else. If a real function $f$ vanishes at $n + 1$ strictly increasing points
$x_0 < \dots < x_n$, and its derivatives $f^{(k)}$ with $k + 1 < n$ are continuous on
$[x_0, x_n]$, then its $n$th derivative vanishes somewhere in $[x_0, x_n]$. No hypothesis is
needed on $f^{(n-1)}$ or outside $[x_0, x_n]$: where $f^{(n-1)}$ is not differentiable (at a
discontinuity or a corner), its derivative is $0$ by this convention.

The smooth case of the source (Dicke, Seelmann and Veselić) is the special case $f \in C^\infty$.
-/
theorem exists_iteratedDeriv_eq_zero_of_zeros (n : ℕ) (f : ℝ → ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hz : ∀ i, f (x i) = 0)
    (hf : ∀ k, k + 1 < n → ContinuousOn (iteratedDeriv k f) (Set.Icc (x 0) (x (Fin.last n)))) :
    ∃ y ∈ Set.Icc (x 0) (x (Fin.last n)), iteratedDeriv n f y = 0 := by
  induction n generalizing f with
  | zero =>
    exact ⟨x 0, ⟨le_rfl, le_rfl⟩, hz 0⟩
  | succ n ih =>
    by_cases hc : ContinuousOn f (Set.Icc (x 0) (x (Fin.last (n + 1))))
    · have hh (i : Fin (n + 1)) :
          ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv f y = 0 := by
        apply exists_deriv_eq_zero (hx (Fin.castSucc_lt_succ (i := i)))
          (hc.mono (Set.Icc_subset_Icc (hx.monotone (Fin.zero_le _))
            (hx.monotone (Fin.le_last _))))
        rw [hz, hz]
      choose y hy hy0 using hh
      have hym : StrictMono y := by
        intro i j hij
        calc
          y i < x i.succ := (hy i).2
          _ ≤ x j.castSucc := hx.monotone (by exact_mod_cast hij)
          _ < y j := (hy j).1
      have hy0' : x 0 ≤ y 0 := by simpa using (hy 0).1.le
      have hyl : y (Fin.last n) ≤ x (Fin.last (n + 1)) := by
        simpa using (hy (Fin.last n)).2.le
      obtain ⟨z, hz, hz0⟩ := ih (deriv f) y hym hy0 (fun k hk => by
        have := hf (k + 1) (by omega)
        rw [iteratedDeriv_succ'] at this
        exact this.mono (Set.Icc_subset_Icc hy0' hyl))
      refine ⟨z, ⟨le_trans hy0' hz.1, le_trans hz.2 hyl⟩, ?_⟩
      simpa only [iteratedDeriv_succ'] using hz0
    · -- A discontinuity is only possible when `n = 0`, where the junk value of `deriv` is zero.
      have hn : n = 0 := by
        by_contra hn
        exact hc (by simpa using hf 0 (by omega))
      subst hn
      obtain ⟨c, hcI, hcc⟩ : ∃ c ∈ Set.Icc (x 0) (x (Fin.last (0 + 1))),
          ¬ ContinuousWithinAt f (Set.Icc (x 0) (x (Fin.last (0 + 1)))) c := by
        by_contra h
        push Not at h
        exact hc h
      refine ⟨c, hcI, ?_⟩
      rw [iteratedDeriv_one]
      exact deriv_zero_of_not_differentiableAt
        (fun hd => hcc hd.continuousAt.continuousWithinAt)
