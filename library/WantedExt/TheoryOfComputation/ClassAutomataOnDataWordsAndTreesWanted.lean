/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.RationalRelation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.OfFn
public import CSLibExt.Computability.Automata.DataWordTreeLanguages

@[expose] public section

namespace WantedExt.TheoryOfComputation.ClassAutomataOnDataWordsAndTreesWanted

open Cslib.Automata

/-- **Class automata on data words and trees.** A class automaton has finite input and
work alphabets $\Sigma$ and $\Gamma$. Its synchronous transducer $f$ and class condition
$L$ must be regular languages over $\Sigma\times\Gamma$ and $\Gamma\times\{0,1\}$,
respectively: both are word languages for words and tree languages for trees.
On an input labeling $t$ with a data equivalence relation, the automaton accepts exactly
when there is one work labeling $s$ of the same shape such that the paired labeling
$(t,s)$ belongs to $f$ and, for every data class $X$, the labeling
$v\mapsto(s(v),\mathbf{1}_X(v))$ belongs to $L$. Labels outside $X$ are retained.
On the empty word the class checks are vacuous, but the transducer check is not.

Source: Mikołaj Bojańczyk and Sławomir Lasota, *An extension of data automata that
captures XPath*, Logical Methods in Computer Science 8(1), article 5 (2012), §§2–3. -/
def_wanted classAutomaton (isTree : Bool) (A B : Type*) [_hA : Finite A] [_hB : Finite B]
    (f : (n : Nat) → InputShape isTree n → (Fin n → A × B) → Prop)
    (L : (n : Nat) → InputShape isTree n → (Fin n → B × Bool) → Prop)
    (_hf : IsRegularLabelLanguage (A × B) isTree f)
    (_hL : IsRegularLabelLanguage (B × Bool) isTree L) :
    { accepts : (n : Nat) → InputShape isTree n → (Fin n → A) → Setoid (Fin n) → Prop //
      ∀ (n : Nat) (sh : InputShape isTree n) (t : Fin n → A) (d : Setoid (Fin n)),
        accepts n sh t d ↔
          ∃ s : Fin n → B, f n sh (fun j => (t j, s j)) ∧
            ∀ i : Fin n, ∃ b : Fin n → Bool,
              (∀ j : Fin n, b j = true ↔ d.r i j) ∧
                L n sh (fun j => (s j, b j)) }

end WantedExt.TheoryOfComputation.ClassAutomataOnDataWordsAndTreesWanted
