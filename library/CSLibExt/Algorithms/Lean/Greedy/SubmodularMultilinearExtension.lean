/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
public import MathlibExt.Combinatorics.SetFunction.MultilinearExtension

/-!
# Multilinear extension in submodular optimization

We specialize the interpolation and derivative formulas for general set functions to the
same diminishing-returns predicate used for maximum coverage.
-/

public section

namespace Cslib.Algorithms.Lean.Submodularity

open Finset Function MeasureTheory MvPolynomial MaxNTimesCoverage
open MathlibExt.Probability.Combinatorics.RandomSubset MetaMathlibExt.SetFunction
open scoped ContDiff unitInterval

/-- **Multilinear extension of a submodular function.** For a real submodular function `f` on
subsets of a finite set `E`, the multilinear extension is the unique polynomial of degree at most
one per variable taking each subset indicator to its value under `f`. It is smooth on real
coordinate space. On the closed unit cube its value is the expectation of `f` on a subset `R`
with independent membership probabilities `p i`, equivalently the sum over subsets weighted by
the products of inclusion and exclusion probabilities. Its partial derivative in coordinate `i`
is the expected difference between `f` on `R` with `i` inserted and with `i` removed.
The submodularity hypothesis specifies the optimization setting; the formulas are derived here
from identities valid for all real set functions, so the proof does not need `_hf`.

Source: [G. Calinescu, C. Chekuri, M. Pál and J. Vondrák, *Maximizing a monotone submodular
function subject to a matroid constraint* (§3.1) (not read; unverified)][calinescu2011maximizing].
-/
theorem multilinearExtension_of_isSubmodular {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (_hf : IsSubmodular f) :
    let F := multilinearExtension f
    (∀ i, F.degreeOf i ≤ 1) ∧
    (∀ S : Finset E, eval (fun i => if i ∈ S then 1 else 0) F = f S) ∧
    (∀ P : MvPolynomial E ℝ, (∀ i, P.degreeOf i ≤ 1) →
      (∀ S : Finset E, eval (fun i => if i ∈ S then 1 else 0) P = f S) → P = F) ∧
    ContDiff ℝ ∞ (fun x => eval x F) ∧
    ∀ p : E → I, let x := fun i => (p i : ℝ)
      eval x F = (∫ b, f (univ.filter fun i => b i) ∂randomSubsetLaw p) ∧
      eval x F = (∑ S : Finset E, f S * (∏ i ∈ S, x i) * ∏ i ∈ Sᶜ, (1 - x i)) ∧
      ∀ i, HasDerivAt (fun t => eval (update x i t) F)
        (∫ b, f (insert i (univ.filter fun j => b j)) - f ((univ.filter fun j => b j).erase i)
          ∂randomSubsetLaw p) (x i) :=
  ⟨degreeOf_multilinearExtension_le f, eval_multilinearExtension_indicator f,
    multilinearExtension_unique f, contDiff_multilinearExtension f, fun p =>
      ⟨eval_multilinearExtension_eq_integral f p, eval_multilinearExtension f _,
        hasDerivAt_multilinearExtension f p⟩⟩

end Cslib.Algorithms.Lean.Submodularity
