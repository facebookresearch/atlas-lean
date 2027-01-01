/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ProvabilityLogic.ArithmeticalSoundness

/-! # Tests for Löb's theorem: robust cooperation of two programs

Two programs that each cooperate when a theory proves that the other cooperates, read as sentences
$A$ and $B$ with $\vdash \mathrm{Prov}(B) \to A$ and $\vdash \mathrm{Prov}(A) \to B$, are proved to
cooperate, in substance as in M. Barasz, P. Christiano, B. Fallenstein, M. Herreshoff,
P. LaVictoire and E. Yudkowsky, *Robust cooperation in the prisoner's dilemma: program equilibrium
via provability logic*, arXiv:1401.5577 (2014). The example assumes a theory with modus ponens,
the axioms of implication, double negation, the derivability conditions D1–D3 and the diagonal
property, and the two provable implications; the last example builds a theory whose theorems are
the true propositions and whose provability predicate holds of every sentence, which has these
properties. -/

namespace Cslib.Modal.RobustCooperationTests

open Cslib.Modal

/-- In a theory with the derivability conditions and the diagonal property, if the theory proves
$\mathrm{Prov}(B) \to A$ and $\mathrm{Prov}(A) \to B$, it proves $A$ and $B$: two applications of
Löb's theorem. -/
example {Sentence : Type*} (P : HilbertBernaysLobStructure Sentence)
    (diag : ∀ a, ∃ b, P.Thm (P.imp b (P.imp (P.prov b) a)) ∧
      P.Thm (P.imp (P.imp (P.prov b) a) b))
    {a b : Sentence} (ha : P.Thm (P.imp (P.prov b) a)) (hb : P.Thm (P.imp (P.prov a) b)) :
    P.Thm a ∧ P.Thm b := by
  -- composing two implications
  have trans : ∀ {x y z : Sentence}, P.Thm (P.imp x y) → P.Thm (P.imp y z) →
      P.Thm (P.imp x z) := fun hxy hyz =>
    P.mp (P.mp (P.ax2 _ _ _) (P.mp (P.ax1 _ _) hyz)) hxy
  -- from `Prov(x) → y` to `Prov(x) → Prov(y)`, by D1, D2 and D3
  have lift : ∀ {x y : Sentence}, P.Thm (P.imp (P.prov x) y) →
      P.Thm (P.imp (P.prov x) (P.prov y)) := fun hxy =>
    trans (P.d3 _) (P.mp (P.d2 _ _) (P.d1 hxy))
  exact ⟨P.lob_theorem diag (trans (lift hb) ha), P.lob_theorem diag (trans (lift ha) hb)⟩

-- A theory on propositions whose theorems are the true propositions and whose provability
-- predicate holds of every sentence.
private def allProvable : HilbertBernaysLobStructure Prop where
  imp a b := a → b
  falsum := False
  prov _ := True
  Thm a := a
  mp h a := h a
  ax1 _ _ := fun a _ => a
  ax2 _ _ _ := fun f g a => f a (g a)
  dne _ := fun h => by_contra fun h' => h h'
  d1 _ := trivial
  d2 _ _ := fun _ _ => trivial
  d3 _ := fun _ => trivial

/-- This theory has the diagonal property, and Löb's theorem applies to it. -/
example : allProvable.Thm True :=
  allProvable.lob_theorem (fun a => ⟨a, fun h _ => h, fun h => h trivial⟩) (fun _ => trivial)

end Cslib.Modal.RobustCooperationTests
