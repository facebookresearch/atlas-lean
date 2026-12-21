/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.MichaelisMentenWindowUniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for Michaelis–Menten window uniqueness

A moving affine solution with nonzero rates, negative total enzyme and negative initial
concentrations constrains an arbitrary competing solution on a positive-length window.
Tests include an interior time, the right endpoint, a singleton window, and distinct initial
substrates giving distinct solutions.

## References

G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies
in Mathematics 140, American Mathematical Society (2012), Theorem 2.2 and the opening uniqueness
argument of Section 2.6, pp. 38 and 50–51 in the author's preliminary version,
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf.
Model: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady state
approximation of the Michaelis–Menten reaction mechanism at low enzyme concentrations",
Nonlinear Analysis: Real World Applications 78 (2024), 104088,
https://doi.org/10.1016/j.nonrwa.2024.104088; arXiv:2305.12602v2, Section 1, Eq. (1).
-/

namespace DomainsTest.Biology.Dynamics.MichaelisMentenWindowUniqueness

open MathlibExt.Biology.Dynamics.MichaelisMenten
open WantedExt.Biology.MichaelisMentenWindowUniquenessWanted

private lemma affine_solution (s₀ t₁ : ℝ) :
    IsSolutionOn (-1) (-2) 2 (-3) t₁ (fun t => s₀ + 6 * t) (fun _ => -3) where
  hasDerivAt_substrate t _ := by
    convert ((hasDerivAt_id t).const_mul 6).const_add s₀ using 1 <;> norm_num [substrateRate]
  hasDerivAt_complex t _ := by
    simpa [complexRate] using hasDerivAt_const t (-3 : ℝ)

example (s c : ℝ → ℝ) (h : IsSolutionOn (-1) (-2) 2 (-3) 1 s c)
    (hs : s 0 = -4) (hc : c 0 = -3) :
    s (1 / 2) = -1 ∧ c (1 / 2) = -3 := by
  have heq := eq_of_initial (-1) (-2) 2 (-3) 1 (by norm_num)
    s c (fun t => -4 + 6 * t) (fun _ => -3) h (affine_solution (-4) 1)
    (by simpa using hs) hc (1 / 2) (by norm_num)
  norm_num at heq
  exact heq

example (s c : ℝ → ℝ) (h : IsSolutionOn (-1) (-2) 2 (-3) 1 s c)
    (hs : s 0 = -4) (hc : c 0 = -3) : s 1 = 2 ∧ c 1 = -3 := by
  have heq := eq_of_initial (-1) (-2) 2 (-3) 1 (by norm_num)
    s c (fun t => -4 + 6 * t) (fun _ => -3) h (affine_solution (-4) 1)
    (by simpa using hs) hc 1 (by norm_num)
  norm_num at heq
  exact heq

example (s c : ℝ → ℝ) (h : IsSolutionOn (-1) (-2) 2 (-3) 0 s c)
    (hs : s 0 = -4) (hc : c 0 = -3) :
    ∀ t ∈ Set.Icc (0 : ℝ) 0, s t = -4 + 6 * t ∧ c t = -3 := by
  exact eq_of_initial (-1) (-2) 2 (-3) 0 le_rfl
    s c (fun t => -4 + 6 * t) (fun _ => -3) h (affine_solution (-4) 0)
    (by simpa using hs) hc

example : ∃ s c s' c' : ℝ → ℝ,
    IsSolutionOn (-1) (-2) 2 (-3) 1 s c ∧
    IsSolutionOn (-1) (-2) 2 (-3) 1 s' c' ∧ c 0 = c' 0 ∧ s 1 ≠ s' 1 := by
  refine ⟨fun t => -4 + 6 * t, fun _ => -3, fun t => -5 + 6 * t, fun _ => -3,
    affine_solution (-4) 1, affine_solution (-5) 1, rfl, ?_⟩
  norm_num

end DomainsTest.Biology.Dynamics.MichaelisMentenWindowUniqueness
