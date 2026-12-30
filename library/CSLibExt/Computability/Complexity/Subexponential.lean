/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Subexponential time classes and infinitely-often classes

The deterministic and nondeterministic subexponential time classes are the intersections, over
all real `ε > 0`, of the time classes with time bound `⌈2^(n^ε)⌉`. The infinitely-often version of
a class of languages contains every language that agrees with some language of the class on all
words of length `n`, for infinitely many `n`.

## Main definitions

* `Cslib.Complexity.Classes.SUBEXP`: deterministic subexponential time.
* `Cslib.Complexity.Classes.NSUBEXP`: nondeterministic subexponential time.
* `Cslib.Complexity.Classes.ioClass`: the infinitely-often version of a class of languages.
-/

public section

namespace Cslib.Complexity.Classes

/-- **Deterministic subexponential time.** $\mathsf{SUBEXP}$ is the intersection over all real
$\epsilon > 0$ of the deterministic time classes $\mathrm{DTIME}(\lceil 2^{n^\epsilon} \rceil)$ of
languages of bitstrings decided by multi-tape Turing machines
(`Cslib.Turing.MultiTapeTM.DTIME`).

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.1, p. 9)][kabanets2003derandomizing], which writes
$\mathrm{TIME}(2^{n^\epsilon})$ without a ceiling (not read; unverified). -/
noncomputable def SUBEXP : Set (Set (List Bool)) :=
  ⋂ (ε : ℝ) (_ : 0 < ε), Turing.MultiTapeTM.DTIME fun n ↦ ⌈(2 : ℝ) ^ ((n : ℝ) ^ ε)⌉₊

/-- **Nondeterministic subexponential time.** $\mathsf{NSUBEXP}$ is the intersection over all real
$\epsilon > 0$ of the nondeterministic time classes $\mathrm{NTIME}(\lceil 2^{n^\epsilon} \rceil)$
of languages of bitstrings (`Cslib.Complexity.Classes.NTIME`).

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.1, p. 9)][kabanets2003derandomizing], which writes
$\mathrm{NTIME}(2^{n^\epsilon})$ without a ceiling (not read; unverified). -/
noncomputable def NSUBEXP : Set (Set (List Bool)) :=
  ⋂ (ε : ℝ) (_ : 0 < ε), NTIME fun n ↦ ⌈(2 : ℝ) ^ ((n : ℝ) ^ ε)⌉₊

/-- **Infinitely-often class.** For a class $\mathcal{C}$ of languages over an alphabet $\Sigma$,
the class $\mathrm{io}\text{-}\mathcal{C}$ consists of all languages $L \subseteq \Sigma^*$ for
which there is a language $M \in \mathcal{C}$ with $L \cap \Sigma^n = M \cap \Sigma^n$ for
infinitely many $n \in \mathbb{N}$.

Source: introduced here for any alphabet; the repository page of these classes defines it for a
finite alphabet. -/
def ioClass {α : Type*} (C : Set (Set (List α))) : Set (Set (List α)) :=
  {L | ∃ M ∈ C, {n : ℕ | {w ∈ L | w.length = n} = {w ∈ M | w.length = n}}.Infinite}

end Cslib.Complexity.Classes
