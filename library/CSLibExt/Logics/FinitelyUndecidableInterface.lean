/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FinitelyUndecidable

@[expose] public section

namespace MathlibExt.Logic.FinitelyUndecidableWanted

open FirstOrder
open FirstOrder.Language.Theory (FiniteAlphabet)

universe u v w

/-- Finite undecidability for theories and for their structures, with defining specifications. -/
structure FiniteUndecidability (L : Language.{u, v}) (A : FiniteAlphabet L) where
  onTheory : L.Theory → Prop
  onStructure : (M : Type w) → [L.Structure M] → [Nonempty M] → Prop
  theory_iff : ∀ T : L.Theory, onTheory T ↔
    ∀ S : L.Theory, S ⊆ T → S.IsFinitelyAxiomatizable → ¬ S.DecidableConsequences A
  structure_iff : ∀ (M : Type w) [L.Structure M] [Nonempty M],
    onStructure M ↔ onTheory (L.completeTheory M)

/-- A theory in a finite first-order language is finitely undecidable when every finitely
axiomatizable subtheory in the same language has undecidable semantic consequences. This includes
the empty subtheory. A structure is finitely undecidable when its complete theory is. The syntax
coding is fixed by the finite symbol numbering; no encoding of sentences is chosen separately.

Sources: B. Tyrrell, *Finite undecidability in NIP fields*, Definition 1.3,
arXiv:2210.12729v4, doi:10.1017/jsl.2023.73; and *Finite undecidability in PAC and PRC fields*,
Section 1, arXiv:2212.12918v2, doi:10.1016/j.apal.2024.103465. -/
def finitelyUndecidable (L : Language.{u, v}) (A : FiniteAlphabet L) :
    FiniteUndecidability.{u, v, w} L A where
  onTheory T := T.FinitelyUndecidable A
  onStructure M := Language.StructureFinitelyUndecidable L A M
  theory_iff _ := Iff.rfl
  structure_iff _ := Iff.rfl

end MathlibExt.Logic.FinitelyUndecidableWanted
