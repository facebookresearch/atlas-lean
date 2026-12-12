/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StoerWagner.WordRAM
public import Batteries.Util.ProofWanted

/-! # The uniform word-RAM compilation and instruction bound for Stoer–Wagner -/

namespace Cslib.Algorithms.Lean.Graph.StoerWagner

/-- **Stoer–Wagner in cubic word-RAM time.** A single deterministic finite program and a
constant work for every symmetric nonnegative integer matrix with `n ≥ 2`. At every word
size that addresses the input matrix and holds its total weight, the program halts in
at most `C * (n+1)^3` instructions and returns both the minimum value and an attaining
nontrivial cut on the original vertices. The program has no word-size input or external oracle.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§2–4;
E. Demaine, *Advanced Data Structures*, MIT 6.851, Spring 2012, Lecture 11, §§2.1–2.2.

The exact uniform word-RAM instruction bound for the dense matrix strategy is derived here
as a formal target. The cut/contraction proofs, no-wrap cut bound and scan-visit estimate
are proved separately; they do not provide the instruction-level implementation. -/
public theorem_wanted stoer_wagner_word_ram :
    ∃ (P : MatrixRAM.Program) (C : ℕ), MatrixRAM.SolvesWithin P C

end Cslib.Algorithms.Lean.Graph.StoerWagner
