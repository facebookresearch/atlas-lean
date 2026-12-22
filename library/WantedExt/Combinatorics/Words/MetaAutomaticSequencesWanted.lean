/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorseFactors
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.BalancedDyadicNestedEventuallyPeriodic
public import MathlibExt.Combinatorics.Words.BalancedNestedXor
public import MathlibExt.Combinatorics.Words.CobhamUniformMorphism
public import MathlibExt.Combinatorics.Words.MetaAutomaticOne
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDigitMask
public import MathlibExt.Combinatorics.Words.RegularSequence
public import MathlibExt.Combinatorics.Words.RightSpecialFactors
public import MathlibExt.Combinatorics.Words.ThueMorseQuarto
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDigitFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDFAO
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoAffine
public import MathlibExt.Combinatorics.Words.ThueMorseQuartoFactors
public import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesIsKAutomaticSequenceOfDigitRecurrence
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticComplexityIsTheta
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityTwoPow
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityTwoPow

namespace MetaMathlibExt

open Filter Asymptotics

@[expose] public section

/-- **First sixteen terms of $\mathcal{M}_1$.** Writing the values of the meta-automatic sequence
$\mathcal{M}_1$ as $0$ and $1$, the terms $\mathcal{M}_1(0), \dots, \mathcal{M}_1(15)$ are
$0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Section 3. -/
public theorem metaAutomaticOne_small : (List.range 16).map metaAutomaticOne =
    [false, true, true, false, true, false, true, false, true, false, true, false, false,
      true, false, true] := by
  simp [List.range_succ, metaAutomaticOne]

end

end MetaMathlibExt
