/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs

/-!
# TBoxes of the temporal description logic TEL◯

A TBox of the temporal description logic TEL◯ is a finite set of concept inclusions of four
normal forms over concept names and role names, where the role names are split into rigid and
local ones. This file defines the concept inclusions, the TBoxes, the sets of names occurring in
a TBox and the size of a TBox.

## Main definitions

* `Cslib.Logic.Modal.TEL.Inclusion`: the concept inclusions of TEL◯.
* `Cslib.Logic.Modal.TEL.TBox`: TEL◯-TBoxes.
* `Cslib.Logic.Modal.TEL.TBox.conceptNames`, `Cslib.Logic.Modal.TEL.TBox.roleNames`,
  `Cslib.Logic.Modal.TEL.TBox.rigidRoleNames`, `Cslib.Logic.Modal.TEL.TBox.localRoleNames`:
  the names occurring in a TBox.
* `Cslib.Logic.Modal.TEL.TBox.size`: the size of a TBox.
-/

public section

namespace Cslib.Logic.Modal.TEL

/-- **Concept inclusion of TEL◯.** Fix concept names $\mathsf{N_C}$ and role names
$\mathsf{N_R}$, where the role names split into two disjoint sets with union $\mathsf{N_R}$, the
rigid role names $\mathsf{N_R^{rig}}$ and the local role names $\mathsf{N_R^{loc}}$. A concept
inclusion of TEL◯ has one of the forms $A \sqsubseteq \bigcirc^n B$,
$A \sqcap A' \sqsubseteq B$, $\exists r.A \sqsubseteq B$ and $A \sqsubseteq \exists r.B$, where
$A, A', B \in \mathsf{N_C}$, $r \in \mathsf{N_R}$ and $n \in \mathbb Z$. For $n = 0$, $n = 1$ and
$n = -1$ the first form is also written $A \sqsubseteq B$, $A \sqsubseteq \bigcirc B$ and
$A \sqsubseteq \bigcirc^- B$. The concept names, rigid role names and local role names are given
here as three types, and the role names as their sum `RigidRole ⊕ LocalRole`, so the rigid and
local role names are disjoint with union the role names; this encoding is introduced here. The
repository page cited below takes the concept names, rigid role names and local role names
countably infinite; these are hypotheses of the definition, and the definition does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/description-logics/`
`temporal-description-logics/tel-next/tel-next-tbox.md`, which credits [C. Bourgaux,
A. Gnatenko and M. Thomazo, *Analysing temporal reasoning in description logics using formal
grammars* (Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2)][bourgaux2025temporal]
(not read; unverified) and [C. Bourgaux, A. Gnatenko and M. Thomazo, *Analysing temporal
reasoning in description logics using formal grammars (IJCAI extended abstract)* (Section 2,
p. 8233)][bourgaux2026temporalijcai] (not read; unverified). -/
inductive Inclusion (ConceptName RigidRole LocalRole : Type*) [Countable ConceptName]
    [Infinite ConceptName] [Countable RigidRole] [Infinite RigidRole] [Countable LocalRole]
    [Infinite LocalRole] where
  /-- The inclusion $A \sqsubseteq \bigcirc^n B$. -/
  | next (A : ConceptName) (n : ℤ) (B : ConceptName)
  /-- The inclusion $A \sqcap A' \sqsubseteq B$. -/
  | conj (A A' B : ConceptName)
  /-- The inclusion $\exists r.A \sqsubseteq B$. -/
  | existsLeft (r : RigidRole ⊕ LocalRole) (A B : ConceptName)
  /-- The inclusion $A \sqsubseteq \exists r.B$. -/
  | existsRight (A : ConceptName) (r : RigidRole ⊕ LocalRole) (B : ConceptName)
  deriving DecidableEq

variable {ConceptName RigidRole LocalRole : Type*}

/-- **TEL◯-TBox.** A TEL◯-TBox is a finite set $\mathcal T$ of concept inclusions of TEL◯, its
concept inclusions. Individual names do not occur in TBoxes. The repository page cited below
takes the concept names, rigid role names and local role names countably infinite; these are
hypotheses of the definition, and the definition does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/description-logics/`
`temporal-description-logics/tel-next/tel-next-tbox.md`, which credits [C. Bourgaux,
A. Gnatenko and M. Thomazo, *Analysing temporal reasoning in description logics using formal
grammars* (Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2)][bourgaux2025temporal]
(not read; unverified) and [C. Bourgaux, A. Gnatenko and M. Thomazo, *Analysing temporal
reasoning in description logics using formal grammars (IJCAI extended abstract)* (Section 2,
p. 8233)][bourgaux2026temporalijcai] (not read; unverified). -/
abbrev TBox (ConceptName RigidRole LocalRole : Type*) [Countable ConceptName]
    [Infinite ConceptName] [Countable RigidRole] [Infinite RigidRole] [Countable LocalRole]
    [Infinite LocalRole] :=
  Finset (Inclusion ConceptName RigidRole LocalRole)

namespace TBox

/-- **Concept names of a TEL◯-TBox.** For a TEL◯-TBox $\mathcal T$, the set
$\mathsf{N_C}(\mathcal T)$ consists of the concept names occurring in $\mathcal T$.
The repository page cited below takes the concept names, rigid role names and local role names
countably infinite; these are hypotheses of the definition, and the definition does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/description-logics/`
`temporal-description-logics/tel-next/tel-next-tbox.md`, which credits [C. Bourgaux,
A. Gnatenko and M. Thomazo, *Analysing temporal reasoning in description logics using formal
grammars* (Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2)][bourgaux2025temporal]
(not read; unverified) and [C. Bourgaux, A. Gnatenko and M. Thomazo, *Analysing temporal
reasoning in description logics using formal grammars (IJCAI extended abstract)* (Section 2,
p. 8233)][bourgaux2026temporalijcai] (not read; unverified). -/
@[expose] def conceptNames [Countable ConceptName] [Infinite ConceptName] [Countable RigidRole]
    [Infinite RigidRole] [Countable LocalRole] [Infinite LocalRole]
    (T : TBox ConceptName RigidRole LocalRole) : Set ConceptName :=
  {A | ∃ g ∈ T, match g with
    | .next B _ C => A = B ∨ A = C
    | .conj B B' C => A = B ∨ A = B' ∨ A = C
    | .existsLeft _ B C => A = B ∨ A = C
    | .existsRight B _ C => A = B ∨ A = C}

/-- **Role names of a TEL◯-TBox.** For a TEL◯-TBox $\mathcal T$, the set
$\mathsf{N_R}(\mathcal T)$ consists of the role names occurring in $\mathcal T$.
The repository page cited below takes the concept names, rigid role names and local role names
countably infinite; these are hypotheses of the definition, and the definition does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/description-logics/`
`temporal-description-logics/tel-next/tel-next-tbox.md`, which credits [C. Bourgaux,
A. Gnatenko and M. Thomazo, *Analysing temporal reasoning in description logics using formal
grammars* (Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2)][bourgaux2025temporal]
(not read; unverified) and [C. Bourgaux, A. Gnatenko and M. Thomazo, *Analysing temporal
reasoning in description logics using formal grammars (IJCAI extended abstract)* (Section 2,
p. 8233)][bourgaux2026temporalijcai] (not read; unverified). -/
@[expose] def roleNames [Countable ConceptName] [Infinite ConceptName] [Countable RigidRole]
    [Infinite RigidRole] [Countable LocalRole] [Infinite LocalRole]
    (T : TBox ConceptName RigidRole LocalRole) : Set (RigidRole ⊕ LocalRole) :=
  {r | ∃ g ∈ T, match g with
    | .next _ _ _ => False
    | .conj _ _ _ => False
    | .existsLeft s _ _ => r = s
    | .existsRight _ s _ => r = s}

/-- **Rigid role names of a TEL◯-TBox.** For a TEL◯-TBox $\mathcal T$, the set
$\mathsf{N_R^{rig}}(\mathcal T)$ consists of the rigid role names occurring in $\mathcal T$.
The repository page cited below takes the concept names, rigid role names and local role names
countably infinite; these are hypotheses of the definition, and the definition does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/description-logics/`
`temporal-description-logics/tel-next/tel-next-tbox.md`, which credits [C. Bourgaux,
A. Gnatenko and M. Thomazo, *Analysing temporal reasoning in description logics using formal
grammars* (Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2)][bourgaux2025temporal]
(not read; unverified) and [C. Bourgaux, A. Gnatenko and M. Thomazo, *Analysing temporal
reasoning in description logics using formal grammars (IJCAI extended abstract)* (Section 2,
p. 8233)][bourgaux2026temporalijcai] (not read; unverified). -/
@[expose] def rigidRoleNames [Countable ConceptName] [Infinite ConceptName] [Countable RigidRole]
    [Infinite RigidRole] [Countable LocalRole] [Infinite LocalRole]
    (T : TBox ConceptName RigidRole LocalRole) : Set RigidRole :=
  {a | Sum.inl a ∈ T.roleNames}

/-- **Local role names of a TEL◯-TBox.** For a TEL◯-TBox $\mathcal T$, the set
$\mathsf{N_R^{loc}}(\mathcal T)$ consists of the local role names occurring in $\mathcal T$.
The repository page cited below takes the concept names, rigid role names and local role names
countably infinite; these are hypotheses of the definition, and the definition does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/description-logics/`
`temporal-description-logics/tel-next/tel-next-tbox.md`, which credits [C. Bourgaux,
A. Gnatenko and M. Thomazo, *Analysing temporal reasoning in description logics using formal
grammars* (Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2)][bourgaux2025temporal]
(not read; unverified) and [C. Bourgaux, A. Gnatenko and M. Thomazo, *Analysing temporal
reasoning in description logics using formal grammars (IJCAI extended abstract)* (Section 2,
p. 8233)][bourgaux2026temporalijcai] (not read; unverified). -/
@[expose] def localRoleNames [Countable ConceptName] [Infinite ConceptName] [Countable RigidRole]
    [Infinite RigidRole] [Countable LocalRole] [Infinite LocalRole]
    (T : TBox ConceptName RigidRole LocalRole) : Set LocalRole :=
  {b | Sum.inr b ∈ T.roleNames}

/-- **Size of a TEL◯-TBox.** The size $|\mathcal T|$ of a TEL◯-TBox $\mathcal T$ is the length,
in symbols, of $\mathcal T$ written out with every integer in unary. The symbol count is fixed
here as follows: $\mathcal T$ is written out as its concept inclusions one after another; each
concept name, each role name and each of $\sqsubseteq$, $\sqcap$, $\exists$ and the dot of
$\exists r.A$ is one symbol; and $\bigcirc^n$ is written in unary as $n$ copies of $\bigcirc$ for
$n \ge 0$ and $-n$ copies of $\bigcirc^-$ for $n < 0$. So $A \sqsubseteq \bigcirc^n B$ has
$|n| + 3$ symbols, $A \sqcap A' \sqsubseteq B$ has $5$, and $\exists r.A \sqsubseteq B$ and
$A \sqsubseteq \exists r.B$ have $6$; this encoding is introduced here. The repository page cited
below takes the concept names, rigid role names and local role names countably infinite; these
are hypotheses of the definition, and the definition does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/modal-logic/description-logics/`
`temporal-description-logics/tel-next/tel-next-tbox.md`, which credits [C. Bourgaux,
A. Gnatenko and M. Thomazo, *Analysing temporal reasoning in description logics using formal
grammars* (Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2)][bourgaux2025temporal]
(not read; unverified) and [C. Bourgaux, A. Gnatenko and M. Thomazo, *Analysing temporal
reasoning in description logics using formal grammars (IJCAI extended abstract)* (Section 2,
p. 8233)][bourgaux2026temporalijcai] (not read; unverified). -/
@[expose] def size [Countable ConceptName] [Infinite ConceptName] [Countable RigidRole]
    [Infinite RigidRole] [Countable LocalRole] [Infinite LocalRole]
    (T : TBox ConceptName RigidRole LocalRole) : ℕ :=
  ∑ g ∈ T, match g with
    | .next _ n _ => n.natAbs + 3
    | .conj _ _ _ => 5
    | .existsLeft _ _ _ => 6
    | .existsRight _ _ _ => 6

end TBox

end Cslib.Logic.Modal.TEL
