/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.SingleLetterInput

/-!
# Transducers realize exactly the rational transductions

The target statement that a transduction between finite alphabets is rational exactly when a word
transducer realizes it, and that every rational transduction is realized by a word transducer
reading at most one letter on each transition.
-/

public section

namespace Cslib.Automata

/-- **Transducers realize exactly the rational transductions.** For finite alphabets $A$ and $B$,
a transduction $\tau : A^* \to B^*$ is rational (`Cslib.Automata.IsRationalTransduction`) if and
only if some word transducer realizes it (Elgot and Mezei), and every rational transduction is
realized by a word transducer that reads at most one letter on each transition.

The states of a transducer are $\{0, \dots, n - 1\}$ for some $n$, as every finite set of states
becomes after renaming.

Source: as stated on the repository page
`graph/roadmap/TheoryOfComputation/automata-and-formal-languages/`
`regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/`
`transducers-realize-exactly-the-rational-transductions.md`,
which credits J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979; electronic
edition of Chapters I–IV, 2007 (Theorem III.6.1 with its proof, the remark after the definition
of transducers crediting Elgot and Mezei (1965), and Corollary III.6.2) (not read; unverified). -/
public theorem_wanted isRationalTransduction_iff_exists_realized {A B : Type*} [Finite A]
    [Finite B] (τ : FreeMonoid A → Set (FreeMonoid B)) :
    (IsRationalTransduction τ ↔ ∃ (n : ℕ) (T : WordTransducer (Fin n) A B), T.realized = τ) ∧
      (IsRationalTransduction τ → ∃ (n : ℕ) (T : WordTransducer (Fin n) A B),
        T.ReadsAtMostOneLetter ∧ T.realized = τ)

end Cslib.Automata
