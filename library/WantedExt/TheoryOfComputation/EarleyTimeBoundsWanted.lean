/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.RAMMachines
public import CSLibExt.Computability.Languages.ContextFree.Ambiguity
public import CSLibExt.Computability.Languages.ContextFree.EarleyStateSets
public import CSLibExt.Computability.Languages.ContextFree.Reduced
public import CSLibExt.Computability.Languages.ContextFree.Useful

/-!
# Time bounds for Earley acceptance on a random-access machine

The statements below bound the number of steps of a random-access machine
(`Cslib.Decidability.ramExecN`) that decides acceptance by the Earley recognizer
(`Cslib.Language.earleyAccepts g`), which holds of a word exactly when the word is in the language
of `g` (`Cslib.Language.earleyAccepts_iff`). The Earley chart (`Cslib.Language.EarleyChart`) is an
inductive closure, not a program, so the statements assert that *some* program decides acceptance
within the stated number of steps (`Cslib.Decidability.RAMDecidesWithin`). They do not say which
program; in particular they do not state that Earley's own procedure runs within these bounds.
Bounds on the sizes of the state sets of the Earley recognizer and on their completer steps are
proved in `CSLibExt.Computability.Languages.ContextFree.EarleyStateSets`.

## Main statements

* `Cslib.Language.exists_ramDecidesWithin_earleyAccepts_cubic`: for every grammar, some program
  decides acceptance within `O(n³)` steps on inputs of length `n`.
* `Cslib.Language.exists_ramDecidesWithin_earleyAccepts_quadratic_of_not_isAmbiguous`: for every
  unambiguous grammar whose nonterminals are all useful, some program decides acceptance within
  `O(n²)` steps on inputs of length `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Language

open Cslib.Decidability

/-- **Earley acceptance in cubic time on a RAM.** Let $T$ be a set of letters, finite or infinite,
and $g$ a context-free grammar over $T$, with no normal form assumed. There is a constant
$C \in \mathbb{N}$ such that for every coding $e : T \to \mathbb{N}$ of letters that separates the
terminals of $g$ (every terminal that occurs in the right-hand side of a production of $g$
shares its code with no other letter), some program of the random-access machine decides
acceptance by the Earley recognizer of $g$, which holds of a word exactly when the word is in the
language of $g$, within $C (n + 1)^3$ steps: for every word $w = w_1 \cdots w_n$, started with $n$
in register $0$, $e(w_j)$ in register $j$ for $1 \le j \le n$ and $0$ everywhere else, the program
has halted after some number $t \le C (n + 1)^3$ of steps with $1$ in its accumulator if the
recognizer accepts $w$ and $0$ if it does not. The program is only asserted to
exist, and may depend on $g$ and $e$; the constant depends only on $g$.

Source: D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis Horwood,
Chichester, 1990; the authors' posting at
<https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. Section 7.2.1.3 (p. 155), on space
and time requirements, concludes that the Earley algorithm does $O(n^3)$ work in total to parse a
sentence of length $n$, for the parser of Section 7.2.1, which has no empty productions; the
annotation of Earley's paper in Section 13.4 (p. 276; also entry 46, in Section 18.1.2, of the
authors' complete annotated bibliography for the second edition,
<https://dickgrune.com/Books/PTAPG_2nd_Edition/CompleteList.pdf>) says that in the worst case
Earley's algorithm is as efficient as the CYK algorithm, $O(n^3)$. The book counts work as actions
of the Scanner, Completer and Predictor (Section 7.2.1.1), not as steps of a random-access
machine. -/
theorem_wanted exists_ramDecidesWithin_earleyAccepts_cubic {T : Type*} (g : ContextFreeGrammar T) :
    ∃ C : ℕ, ∀ e : T → ℕ, SeparatesTerminals g e → ∃ P : List RAMInstr,
      RAMDecidesWithin e P (earleyAccepts g) fun w ↦ C * (w.length + 1) ^ 3

/-- **Earley acceptance in quadratic time on a RAM, for reduced unambiguous grammars.** Let $T$ be
a set of letters, finite or infinite, and $g$ a context-free grammar over $T$ that is not
ambiguous (no word of terminals has two leftmost derivations from the initial nonterminal that use
different lists of productions) and is reduced: every nonterminal that $g$ mentions, that is its
initial nonterminal and the left-hand side and every nonterminal of the right-hand side of each of
its productions, is useful: it appears in some derivation of some sentence, that is, some
sentential form derived from the initial nonterminal contains it and derives a word of
terminals. Elements of the type
of nonterminals that $g$ does not mention are not constrained. There is a constant
$C \in \mathbb{N}$ such that for every coding $e : T \to \mathbb{N}$ of letters that separates the
terminals of $g$ (every terminal that occurs in the right-hand side of a production of $g$
shares its code with no other letter), some program of the random-access machine decides
acceptance by the Earley recognizer of $g$, which holds of a word exactly when the word is in the
language of $g$, within $C (n + 1)^2$ steps: for every word $w = w_1 \cdots w_n$, started with $n$
in register $0$, $e(w_j)$ in register $j$ for $1 \le j \le n$ and $0$ everywhere else, the program
has halted after some number $t \le C (n + 1)^2$ of steps with $1$ in its accumulator if the
recognizer accepts $w$ and $0$ if it does not. The program is only asserted to
exist, and may depend on $g$ and $e$; the constant depends only on $g$.

Source: D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis Horwood,
Chichester, 1990; the authors' posting at
<https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. Section 7.2.1.3 (p. 155), on space
and time requirements, says that for every unambiguous grammar the Earley algorithm does $O(n^2)$
work, for the parser of Section 7.2.1, which has no empty productions; the annotation of Earley's
paper in Section 13.4 (p. 276; also entry 46, in Section 18.1.2, of the authors' complete
annotated bibliography for the second edition,
<https://dickgrune.com/Books/PTAPG_2nd_Edition/CompleteList.pdf>) gives the same $O(n^2)$ bound for
unambiguous grammars. The source states this bound without proof. This statement reads it on the
grammars that the book calls proper, which have neither non-productive nor non-reachable
non-terminals (Sections 4.2.3.3 and 4.2.3.4, p. 97), through the hypothesis that every
nonterminal is useful. The book counts work as actions of the Scanner, Completer and Predictor
(Section 7.2.1.1), not as steps of a random-access machine. -/
theorem_wanted exists_ramDecidesWithin_earleyAccepts_quadratic_of_not_isAmbiguous {T : Type*}
    (g : ContextFreeGrammar T) (hamb : ¬ IsAmbiguous g)
    (hred : ∀ A ∈ grammarNTs g, IsUseful g A) :
    ∃ C : ℕ, ∀ e : T → ℕ, SeparatesTerminals g e → ∃ P : List RAMInstr,
      RAMDecidesWithin e P (earleyAccepts g) fun w ↦ C * (w.length + 1) ^ 2

end Cslib.Language
