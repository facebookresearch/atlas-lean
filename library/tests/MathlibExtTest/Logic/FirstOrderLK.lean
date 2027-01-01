/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.FirstOrderLKPropositional

namespace FirstOrderLKTest

open MathlibExt.Logic.FirstOrderLK FirstOrder

private def L : Language.{0, 0} := ⟨fun _ ↦ Unit, fun _ ↦ Unit⟩
private def p : Formula L := .atom (n := 0) () Fin.elim0
private def r (z : ℕ ⊕ ℕ) : Formula L := .atom (n := 1) () (fun _ ↦ .var z)
private theorem hp : p.WellFormed := by simp [p, Formula.WellFormed, Formula.vars]

example : ¬ (r (.inr 0)).WellFormed := by
  simp [r, Formula.WellFormed, Formula.vars, Language.Term.varFinset]

-- The same index can name a free symbol and a bound symbol.
example : ¬ Fresh 0 [] [.all 0 (r (.inl 0))] := by
  simp [r, Fresh, Formula.vars, Language.Term.varFinset]

example : ¬ Fresh 0 [r (.inl 0)] [.all 0 p] := by
  simp [r, Fresh, Formula.vars, Language.Term.varFinset]

example : (Formula.ex 0 (r (.inr 0))).instantiate 0 (.var 1) = .ex 0 (r (.inr 0)) := rfl
example : (Formula.ex 2 (r (.inr 0))).instantiate 0 (.var 1) = .ex 2 (r (.inl 1)) := rfl

private def body := Formula.impl (r (.inr 0)) (r (.inr 0))

example : Derives [] [.all 0 body] := by
  apply CutFree.derives
  refine ⟨.allR (Δ := []) (b := 0) ?_ ?_ (.implR (Δ := []) (.ax ?_))⟩
  all_goals simp [body, r, Formula.WellFormed, Fresh, Formula.vars,
    Language.Term.varFinset, Language.Term.subst, Language.Term.relabel]

example : CutFree [p] [p.neg, p] := by
  exact ⟨.exchR (Δ := []) (.weakR (show p.neg.WellFormed from hp) (.ax hp))⟩

example : Derives [p] [p] :=
  ⟨.cut (A := p) rfl (.weakR hp (.ax hp)) (.weakL hp (.ax hp))⟩

example : Derives [.all 0 p] [p] :=
  ⟨.allL (t := .func (l := 0) () Fin.elim0)
    (by simp [p, Formula.WellFormed, Formula.vars]) (by
      have eq : p.instantiate 0 (.func (l := 0) () Fin.elim0) = p :=
        congrArg (Formula.atom (L := L) (n := 0) ()) (Subsingleton.elim _ _)
      rw [eq]
      exact .ax hp)⟩

example : Derives [ofPropositional (.neg (.atom 2))] [ofPropositional (.neg (.atom 2))] :=
  (derives_ofPropositional_iff [.neg (.atom 2)] [.neg (.atom 2)]).mpr
    (.ax (List.mem_singleton_self _) (List.mem_singleton_self _))

end FirstOrderLKTest
