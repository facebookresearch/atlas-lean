/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.ReductionOrdering

/-!
# Tests for reduction orderings
-/

@[expose] public section

namespace MathlibExtTest.Logic.ReductionOrdering

open FirstOrder.Language FirstOrder.Language.TermRewritingWanted

variable {L : FirstOrder.Language} {V : Type*} {S : L.Term V → L.Term V → Prop}

/-- In `f(g(x,y))`, replace `y` but not `x` or either function symbol. -/
example (f : L.Functions 1) (g : L.Functions 2) (args : Fin 2 → L.Term V) (t : L.Term V) :
    let p := Position.child f (fun _ => .func g args) 0 (.child g args 1 (.root _))
    p.subterm = args 1 ∧ p.replace t = .func f (fun _ => .func g (Function.update args 1 t)) := by
  refine ⟨rfl, ?_⟩
  simp only [Position.replace]
  congr 1
  funext i
  rw [Subsingleton.elim i 0, Function.update_self]

/-- An arbitrary substitution followed by insertion at a position preserves a step of a
legal system in the concrete semantics. -/
example {R : Set (L.Term V × L.Term V)} (hR : (termRewritingSemantics L V).isSystem R)
    {s t u : L.Term V} (h : (termRewritingSemantics L V).step R s t)
    (σ : V → L.Term V) (p : Position u) :
    (termRewritingSemantics L V).step R (p.replace (s.subst σ)) (p.replace (t.subst σ)) := by
  have hr := (termRewritingSemantics L V).step_isRewriteRelation hR
  exact (contextClosed_iff_replace _).mp hr.1 u p _ _ (hr.2 h σ)

/-- A reduction ordering gives accessibility in the descending direction. -/
example (h : IsReductionOrdering S) (s : L.Term V) : Acc (fun t u => S u t) s :=
  h.2.apply s

/-- Even a reflexive rewrite relation need not be a rewrite ordering. -/
example (s : L.Term V) :
    IsRewriteRelation (@Eq (L.Term V)) ∧ ¬ IsRewriteOrdering (@Eq (L.Term V)) := by
  refine ⟨⟨?_, ?_⟩, fun h => h.1.irrefl s rfl⟩
  · rintro _ _ _ _ _ _ rfl
    rfl
  · rintro _ _ rfl _
    rfl

end MathlibExtTest.Logic.ReductionOrdering
