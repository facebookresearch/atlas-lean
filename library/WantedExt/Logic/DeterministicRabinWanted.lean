/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DeterministicRabin

/-!
# Expressive power of deterministic Rabin automata
-/

@[expose] public section

namespace Cslib

open Automata Automata.ωAcceptor

/-- Over a finite alphabet, an ω-language is regular (recognized by a finite-state
nondeterministic Büchi automaton) if and only if some finite-state deterministic Rabin
automaton over the same alphabet has that language.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated Verification
Techniques for Probabilistic Systems* (§7.2, discussion after
Definition 21)][forejt2011automated]. -/
public theorem_wanted ωLanguage.IsRegular.iff_da_rabin {Symbol : Type*} [Finite Symbol]
    (L : ωLanguage Symbol) :
    L.IsRegular ↔ ∃ (S : Type) (_ : Finite S) (a : DA.Rabin S Symbol), language a = L

/-- For a finite alphabet, a valuation of atoms on its letters and an LTL formula, one
finite-state deterministic Rabin automaton accepts exactly the infinite words satisfying
the formula. The source uses letters as atoms and equality as the valuation; it does not
prove the general valuation form stated here. This form uses `LTL.Word.Satisfies`.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated Verification
Techniques for Probabilistic Systems* (§7.2, Definitions 18–19 and discussion after
Definition 21)][forejt2011automated]. -/
public theorem_wanted LTL.exists_da_rabin {Atom Symbol : Type*} [Finite Symbol]
    (valuation : Symbol → Atom → Prop) (φ : LTL.Formula Atom) :
    ∃ (S : Type) (_ : Finite S) (a : DA.Rabin S Symbol),
      ∀ w, LTL.Word.Satisfies valuation w φ ↔ w ∈ language a

end Cslib
