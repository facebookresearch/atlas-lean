/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.FirstOrder.Consistency
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace WantedExt.Logic.EssentiallyUndecidableWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Decidability Encodable

universe u v

/-- **Essentially undecidable theories.** Let $L$ be a first-order language whose sentences
are coded by natural numbers through an injective coding with primitive recursive decoding. A theory
$T$
in $L$ is a set of sentences of $L$; its theorems are the sentences of $L$ that $T$ proves.
A theory $S$ in $L$ is an extension of $T$ when every theorem of $T$ is a theorem of $S$.
A theory is consistent when it does not prove falsity, and decidable when the set of codes
of its theorems is decidable by a multi-stack machine (undecidable otherwise). A theory $T$
in $L$ is essentially undecidable when every consistent extension of $T$ in $L$ is
undecidable.

Sources: J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially
undecidable theories", _Journal of Logic and Computation_ 34(6):1159–1171, 2024,
doi:10.1093/logcom/exad005, Section 2, p. 1161; E. Jeřábek, "Recursive functions and
existentially closed structures", _Journal of Mathematical Logic_ 20(1):2050002, 2020,
doi:10.1142/S0219061320500026, read as arXiv:1710.09864v2, Section 1, p. 1, and
Section 2.1, p. 3. -/
public def_wanted essentiallyUndecidable (L : Language.{u, v}) [Primcodable L.Sentence] :
    { P : L.Theory → Prop //
      ∀ T : L.Theory, P T ↔ ∀ S : L.Theory,
        (∀ φ : L.Sentence,
          Provable (Formula.relabel (Empty.elim : Empty → ℕ) '' T)
              (Formula.relabel (Empty.elim : Empty → ℕ) φ) →
            Provable (Formula.relabel (Empty.elim : Empty → ℕ) '' S)
              (Formula.relabel (Empty.elim : Empty → ℕ) φ)) →
        Consistent (Formula.relabel (Empty.elim : Empty → ℕ) '' S) →
        ¬ TM2Decidable (fun n : ℕ => ∃ φ : L.Sentence, encode φ = n ∧
          Provable (Formula.relabel (Empty.elim : Empty → ℕ) '' S)
            (Formula.relabel (Empty.elim : Empty → ℕ) φ)) }

end WantedExt.Logic.EssentiallyUndecidableWanted
