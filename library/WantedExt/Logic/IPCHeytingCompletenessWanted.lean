/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.HeytingSemantics
public import WantedExt.Logic.IntuitionisticNaturalDeductionWanted

/-!
# Heyting algebra completeness of intuitionistic propositional logic

## References

- [R. Jansana, *Propositional Consequence Relations and Algebraic Logic*
  (Winter 2015 archive, §5)][jansana2015consequence].
-/

@[expose] public section

namespace WantedExt.Logic.IPCHeytingCompletenessWanted

open Cslib.Logic.PL

universe u

/-- **Soundness and completeness of IPC for Heyting algebras.** Let `Γ` be any set of
intuitionistic propositional formulas over an atom type and let `A` be a formula over that type.
There is an intuitionistic natural-deduction derivation of `A` from some finite subset of `Γ`,
with no extra axioms, if and only if every valuation in every Heyting algebra in the universe
of the atom type that sends each formula in `Γ` to top also sends `A` to top.

Source: [R. Jansana, *Propositional Consequence Relations and Algebraic Logic*
(Winter 2015 archive, §5)][jansana2015consequence]. -/
public theorem_wanted setDerives_iff_heytingEntails {Atom : Type u}
    (Γ : Set (Proposition Atom)) (A : Proposition Atom) :
    IntuitionisticNaturalDeductionWanted.SetDerives Γ A ↔ HeytingEntails Γ A

end WantedExt.Logic.IPCHeytingCompletenessWanted
