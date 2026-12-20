/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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
public import MathlibExt.Combinatorics.Words.ThueMorseQuartoFactors
public import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesIsKAutomaticSequenceOfDigitRecurrence
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticComplexityIsTheta
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityTwoPow
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityTwoPow

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# A uniform morphism coding of the first meta-automatic sequence

This module proves `MetaMathlibExt.metaAutomaticOne_morphism_coding` by encoding the
sequence and its nested companion as four letters.
-/

namespace MetaMathlibExt

open Filter Asymptotics

@[expose] public section


section Helpers

private def codingCompanion (n : ℕ) : Bool :=
  metaAutomaticOne (2 * n + 1 - (metaAutomaticOne n).toNat)

private def codingPair (p : Bool × Bool) : ℕ :=
  match p with
  | (false, true) => 0
  | (true, true) => 1
  | (false, false) => 2
  | (true, false) => 3

private def codingWord (n : ℕ) : ℕ :=
  codingPair (metaAutomaticOne n, codingCompanion n)

private def codingTable (q r : ℕ) : ℕ :=
  ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD q []).getD r 0

private lemma codingWord_zero : codingWord 0 = 0 := by
  decide +kernel

private lemma codingWord_output (n : ℕ) :
    metaAutomaticOne n = decide (codingWord n % 2 = 1) := by
  unfold codingWord
  cases metaAutomaticOne n <;> cases codingCompanion n <;> rfl

private lemma codingWord_block (n : ℕ) (d : Fin 4) :
    codingWord (4 * n + d.val) = codingTable (codingWord n) d.val := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · fin_cases d <;> decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ :=
    metaAutomaticOne_pair_closure codingCompanion (fun _ => rfl) n hn
  let affine (p : Bool × Bool) (d : Fin 4) : Bool × Bool :=
    match d.val with
    | 0 => p
    | 1 => (!p.1, xor p.1 p.2)
    | 2 => (p.2, !p.1)
    | _ => (!p.2, !xor p.1 p.2)
  have htable (p : Bool × Bool) (d : Fin 4) :
      codingTable (codingPair p) d.val = codingPair (affine p d) := by
    obtain ⟨x, y⟩ := p
    cases x <;> cases y <;> fin_cases d <;> rfl
  change codingPair (metaAutomaticOne (4 * n + d.val), codingCompanion (4 * n + d.val)) =
    codingTable (codingPair (metaAutomaticOne n, codingCompanion n)) d.val
  rw [htable]
  fin_cases d
  · change codingPair (metaAutomaticOne (4 * n + 0), codingCompanion (4 * n + 0)) =
      codingPair (metaAutomaticOne n, codingCompanion n)
    simpa only [Nat.add_zero] using congrArg codingPair h0
  · exact congrArg codingPair h1
  · exact congrArg codingPair h2
  · exact congrArg codingPair h3

end Helpers

/-- **$\mathcal{M}_1$ as a coding of a uniform morphism fixed point.** Let $\sigma$ be the
$4$-uniform morphism on $\{0, 1, 2, 3\}$ with $\sigma(0) = 0112$, $\sigma(1) = 1230$,
$\sigma(2) = 2301$ and $\sigma(3) = 3023$, and write $\sigma(c)_r$ for the letter of $\sigma(c)$
at position $r$, counted from $0$. There is a sequence $w : \mathbb{N} \to \mathbb{N}$ with
$w(0) = 0$ and $w(4n + r) = \sigma(w(n))_r$ for all $n \in \mathbb{N}$ and $r < 4$, such that,
reading the values of the meta-automatic sequence $\mathcal{M}_1$ as $0$ and $1$,
$\mathcal{M}_1(n) = w(n) \bmod 2$ for every $n \in \mathbb{N}$. In other words, $\mathcal{M}_1$
is the image of the fixed point of $\sigma$ starting with $0$ under the coding $0, 2 \mapsto 0$,
$1, 3 \mapsto 1$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Corollary 16 (`jis-2026-26.4.1-cor-16`). -/
public theorem metaAutomaticOne_morphism_coding :
    ∃ w : ℕ → ℕ, w 0 = 0 ∧
      (∀ n r, r < 4 → w (4 * n + r) =
        ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD (w n) []).getD r 0) ∧
      ∀ n, metaAutomaticOne n = decide (w n % 2 = 1)
    := by
  exact ⟨codingWord, codingWord_zero, fun n r hr => codingWord_block n ⟨r, hr⟩,
    codingWord_output⟩



end

end MetaMathlibExt
