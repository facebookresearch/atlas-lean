/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AMR 22, Problem 6010
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem6010Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-6010`), CC BY 4.0. -/
-- Exterior of the closed unit disk in ℂ
/-- The exterior `{z | 1 < ‖z‖}` of the closed unit disc in `ℂ`. -/
def exterior : Set ℂ := {z : ℂ | 1 < ‖z‖}

-- Σ : analytic and univalent on |z|>1 with Laurent normalization
-- F(z) = z + Σ_{n=1}∞ b_n z^{-n}
-- encoded as F(z) - z = Σ_{n=0}∞ b_n * (z⁻¹)^{n+1}
/-- `f` is in the class `Σ` as encoded: analytic and injective on `exterior`, with
`f z - z = ∑ b n * z⁻¹ ^ (n + 1)` on `exterior` for some coefficients `b`, so no constant term
is allowed. Values of `f` off `exterior` are unconstrained. -/
def IsSigma (f : ℂ → ℂ) : Prop :=
  AnalyticOn ℂ f exterior ∧
  Set.InjOn f exterior ∧
  ∃ b : ℕ → ℂ, ∀ z ∈ exterior, HasSum (fun n : ℕ => b n * ((z⁻¹) ^ (n + 1))) (f z - z)

-- Convex in Σ : F ∈ Σ and the complement of F({|z|>1}) is convex in ℂ
-- convexity is the usual affine convexity over ℝ: segment joining any two points stays in the set
/-- `f` is convex in `Σ`: `IsSigma f` holds and the complement of `f '' exterior` is convex over
`ℝ` in `ℂ`. -/
def IsConvexInSigma (f : ℂ → ℂ) : Prop :=
  IsSigma f ∧ Convex ℝ (Set.compl (f '' exterior))

-- Problem 6.10: stability of convexity in Σ under convex combinations
-- For every pair of convex functions F, G in Σ and every real λ with 0 < λ < 1,
-- the function H(z)= λ F(z) + (1-λ) G(z) is convex in Σ.
/-- Problem 6.10 as encoded: for all `F`, `G` convex in `Σ` and every real `lam` with
`0 < lam < 1`, the combination `lam * F + (1 - lam) * G` is convex in `Σ`. -/
def conjecture : Prop :=
  ∀ (F G : ℂ → ℂ), IsConvexInSigma F → IsConvexInSigma G →
    ∀ (lam : ℝ), 0 < lam → lam < 1 →
      IsConvexInSigma (fun z => (lam : ℂ) * F z + ((1 - lam : ℝ) : ℂ) * G z)

-- Carried source audit `UM-02306010-Q001` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): Guo-Hu's explicit zero-constant examples in Theorem 1.2 refute the registered
target directly: F and G are convex in Sigma, but their combination with lambda = 3/5 is not
convex. Hayman-Lingham Problem 6.10 text matches the Lean statement (Update 6.10, 2018: no
progress). Evidence is an unrefereed preprint, but the counterexample is explicit and its key
inequality was independently checked numerically. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Y. Guo, X. Hu, A Counterexample
to a Problem of Pommerenke on Convex Functions in the Class Sigma, arXiv:2609.04279 (3 Sep
2026), https://arxiv.org/abs/2609.04279; W. K. Hayman, E. F. Lingham, Research Problems in
Function Theory (2018), Problem 6.10 and Update 6.10, https://arxiv.org/abs/1809.07200. Moved
from `OpenConjectures/Analysis/AMR22Problem6010`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.AMR22Problem6010Wanted
