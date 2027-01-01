/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.WeakMemory.RC11

/-! # Sequential consistency from SC fences in RC11 -/

@[expose] public section

namespace WantedExt.ComputerScience.RC11SCFencesWanted

open Cslib.Semantics.WeakMemory.RC11

local infixr:75 " ;; " => Relation.Comp

/-- Let `G` be an RC11-consistent execution with finitely many events, locations and values
and initial value `zero`. A location is shared if it has two distinct accesses that `sb`
orders in neither direction. Suppose that whenever `sb` orders accesses to two different
shared locations, an SC fence lies strictly between them in `sb`. This requires no fences
if at most one location is shared. Then `G` is sequentially consistent: it is complete,
no read-modify-write pair is linked by `rb` followed by `mo`, and the union of `sb`, `rf`,
`mo` and `rb` is acyclic.

Source: O. Lahav, V. Vafeiadis, J. Kang, C.-K. Hur and D. Dreyer, *Repairing sequential
consistency in C/C++11*, PLDI 2017, Section 8, Definition 7 and Theorem 5. -/
theorem_wanted sc_fences_restore_sc {L V : Type*} [Finite L] [Finite V] {zero : V} {n : ℕ}
    (G : Execution L V zero n) :
    let accesses (x : L) (a : Fin n) := (G.lab a).access.map Prod.fst = some x
    let shared (x : L) := ∃ a b, a ≠ b ∧ accesses x a ∧ accesses x b ∧ ¬G.sb a b ∧ ¬G.sb b a
    G.Consistent →
      (∀ x y, shared x → shared y → x ≠ y →
        Execution.guardRel (accesses x) ;; G.sb ;; Execution.guardRel (accesses y) ≤
          G.sb ;; G.scFences ;; G.sb) →
      G.Complete ∧ (∀ a b, G.rmw a b → ¬(G.rb ;; G.mo) a b) ∧
        Relation.Acyclic (G.sb ⊔ G.rf ⊔ G.mo ⊔ G.rb)

end WantedExt.ComputerScience.RC11SCFencesWanted
