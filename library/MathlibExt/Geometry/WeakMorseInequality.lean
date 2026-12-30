/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Geometry/WeakMorseInequality.lean` (leanprover/lean-eval), problem `weak_morse_inequality`
at commit 38361be884302c7edce1908c4aef8296eb2cb27e (not read; unverified).
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The attribution applies to the theorem statement. The proof is new.
-/

module

public import MathlibExt.Geometry.MorseTheorySharedDefs
import MathlibExt.Geometry.Manifold.MorseInequalities.Homology
import MathlibExt.Geometry.MorseInequalities

/-!
# Weak Morse inequalities

For a Morse function on a compact Hausdorff smooth manifold without boundary modelled on a
finite-dimensional real normed space, the number of critical points of index `k` is at least
the `k`-th real Betti number.

## References

* [M. Morse, *The Calculus of Variations in the Large*
  (Ch. VI, Cor. 1.1, p. 144; mod 2 coefficients)][morse1934calculus]
* O. Knill, *Some Fundamental Theorems in Mathematics* (§40, p. 17) (not read; unverified).
-/

open MathlibExt.Geometry.Manifold.MorseInequalities (altSum_succ)
open MathlibExt.Geometry.MorseTheoryShared
open MathlibExt.Geometry.MorseInequalitiesWanted.Geometry.MorseInequalities
open scoped ContDiff

private theorem alternatingPartialSum_succ (a : ℕ → ℕ) (k : ℕ) :
    alternatingPartialSum a (k + 1) = a (k + 1) - alternatingPartialSum a k :=
  altSum_succ (fun j => (a j : ℤ)) k

namespace MathlibExt.Geometry.WeakMorseInequalityWanted.Geometry.WeakMorseInequality

set_option linter.dupNamespace false in
/-- **Weak Morse inequalities.** Let $M$ be a compact Hausdorff smooth ($C^\infty$) manifold
without boundary, modelled on a finite-dimensional real normed space, and let
$f \colon M \to \mathbb{R}$ be a Morse function, that is, a smooth function with finitely many
critical points, all of them non-degenerate. Then for every $k \in \mathbb{N}$ the $k$-th Betti
number of $M$, the real dimension of the singular homology $H_k(M; \mathbb{R})$, is at most the
number of critical points of $f$ of Morse index $k$.

Source: M. Morse, The Calculus of Variations in the Large, AMS Colloq. Publ. 18 (1934). Listed as
§40 additional statement in O. Knill, Some Fundamental Theorems in Mathematics
(not read; unverified). Via
leanprover/lean-eval@38361be, problem `weak_morse_inequality`. -/
public theorem weak_morse_inequality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (_hf : IsMorseFunction I f) (k : ℕ) :
    bettiNumber M k ≤ morseCount I f k := by
  cases k with
  | zero => simpa [alternatingPartialSum] using morse_inequality f _hf 0
  | succ k =>
    simpa [alternatingPartialSum_succ] using
      add_le_add (morse_inequality f _hf (k + 1)) (morse_inequality f _hf k)

end MathlibExt.Geometry.WeakMorseInequalityWanted.Geometry.WeakMorseInequality
