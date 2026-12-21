/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Basic.Countable.Defs

/-!
# The EL fragment of ALC

The underlying modal syntax represents `⊤` and `C ⊓ D` by `Proposition.true` and
`Proposition.and`. These are derived constructors, so excluding every occurrence of
negation in their expansions would exclude EL concepts too. Instead, `Concept.IsEL`
generates the fragment directly inside `Concept`.
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALC

open scoped Cslib.Logic

universe u v

/-- **EL concepts.** Over countably infinite alphabets of concept names and role names,
start with the concept names and `⊤`. Close under binary conjunction `C ⊓ D` and
existential restriction `∃r.C` for each role name `r`, with no other formation rules.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, pp. 4–5, Table 3 and the EL fragment)][botoeva2019inseparability]. -/
inductive Concept.IsEL {ConceptName : Type u} {Role : Type v}
    [Countable ConceptName] [Infinite ConceptName] [Countable Role] [Infinite Role] :
    Concept ConceptName Role → Prop where
  | atom (a : ConceptName) : IsEL (.atom a)
  | top : IsEL .true
  | conj {C D : Concept ConceptName Role} : IsEL C → IsEL D → IsEL (C.and D)
  | existsRole (r : Role) {C : Concept ConceptName Role} : IsEL C → IsEL (d⟨r⟩C)

variable {ConceptName : Type u} {Role : Type v}

/-- The ALC concept equivalence `C ≡ D` abbreviates the two inclusions `C ⊑ D` and `D ⊑ C`.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, p. 4)][botoeva2019inseparability]. -/
def TBox.ofEquivalence (C D : Concept ConceptName Role) : TBox ConceptName Role :=
  [⟨C, D⟩, ⟨D, C⟩]

/-- **EL TBoxes.** Over countably infinite alphabets of concept names and role names,
an ALC TBox is in EL precisely when both sides of every inclusion are EL concepts.
Membership in the list representing the finite set of inclusions ignores order and repetition.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, pp. 4–5, TBoxes and the EL fragment)][botoeva2019inseparability]. -/
def TBox.IsEL [Countable ConceptName] [Infinite ConceptName] [Countable Role] [Infinite Role]
    (T : TBox ConceptName Role) : Prop :=
  ∀ g ∈ T, g.lhs.IsEL ∧ g.rhs.IsEL

end Cslib.Logic.Modal.ALC
