/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.TermRewritingSystems
import MathlibExt.Logic.StrictEncompassment

/-!
# Reduction orderings on first-order terms

A position records a path through the arguments of a term. Compatibility with each argument
separately suffices for replacement along any such path. The one-step relation of a term
rewriting system also respects simultaneous substitution, so it is a rewrite relation.

## References

* [U. Waldmann, *Automated Reasoning*
  (§4.5, pp. 114–115) (not read; unverified)][waldmann2019automated]
-/

@[expose] public section

namespace FirstOrder.Language.TermRewritingWanted

universe u v w

variable {L : Language.{u, v}} {V : Type w}

/-- A position in a term is the root or a position in one of its arguments. -/
inductive Position : L.Term V → Type (max u w)
  /-- The root of any term, including a variable or a constant. -/
  | root (t : L.Term V) : Position t
  /-- Descend through argument `i` and follow position `p` within that argument. -/
  | child {n : ℕ} (f : L.Functions n) (args : Fin n → L.Term V) (i : Fin n)
      (p : Position (args i)) : Position (.func f args)

/-- The subterm reached by following a position from the root. -/
def Position.subterm {t : L.Term V} : Position t → L.Term V
  | .root s => s
  | .child _ _ _ p => p.subterm

/-- Replace the subterm at the given position by `s`, leaving all other branches intact. -/
def Position.replace {t : L.Term V} : Position t → L.Term V → L.Term V
  | .root _, s => s
  | .child f args i p, s => .func f (Function.update args i (p.replace s))

/-- A relation is compatible with every argument of every function symbol if and only if
inserting related terms at any one position of the same term gives related terms.

Source: [U. Waldmann, *Automated Reasoning*
(§4.5, Lemma 4.18, pp. 114–115) (not read; unverified)][waldmann2019automated]. -/
theorem contextClosed_iff_replace (S : L.Term V → L.Term V → Prop) :
    ContextClosed L V S ↔ ∀ (u : L.Term V) (p : Position u) (s t : L.Term V),
      S s t → S (p.replace s) (p.replace t) := by
  constructor
  · intro h u p s t hst
    induction p with
    | root => exact hst
    | child f args i p ih => exact h f args i _ _ ih
  · intro h _ f args i s t hst
    exact h _ (.child f args i (.root _)) s t hst

/-- Simultaneously substituting terms for variables on both sides preserves the relation.

Source: [U. Waldmann, *Automated Reasoning*
(§4.5, pp. 114–115) (not read; unverified)][waldmann2019automated]. -/
def StableUnderSubstitution (S : L.Term V → L.Term V → Prop) : Prop :=
  ∀ ⦃s t : L.Term V⦄, S s t → ∀ σ : V → L.Term V, S (s.subst σ) (t.subst σ)

/-- A rewrite relation respects every argument of each operation and every substitution.

Source: [U. Waldmann, *Automated Reasoning*
(§4.5, pp. 114–115) (not read; unverified)][waldmann2019automated]. -/
def IsRewriteRelation (S : L.Term V → L.Term V → Prop) : Prop :=
  ContextClosed L V S ∧ StableUnderSubstitution S

/-- A rewrite ordering is an irreflexive, transitive rewrite relation.

Source: [U. Waldmann, *Automated Reasoning*
(§4.5, pp. 114–115) (not read; unverified)][waldmann2019automated]. -/
def IsRewriteOrdering (S : L.Term V → L.Term V → Prop) : Prop :=
  IsStrictOrder (L.Term V) S ∧ IsRewriteRelation S

/-- A reduction ordering is a rewrite ordering with no infinite chain `s₀ S s₁ S s₂ …`.
Since `S s t` points from the larger term to the smaller, Lean's `WellFounded` takes its converse.

Source: [U. Waldmann, *Automated Reasoning*
(§4.5, pp. 114–115) (not read; unverified)][waldmann2019automated]. -/
def IsReductionOrdering (S : L.Term V → L.Term V → Prop) : Prop :=
  IsRewriteOrdering S ∧ WellFounded (Function.swap S)

open MathlibExt.Logic.StrictEncompassmentWanted (subst_subst)

/-- The one-step relation of every legal term rewriting system is compatible with operations
and stable under substitutions.

Source: [U. Waldmann, *Automated Reasoning*
(§4.5, pp. 114–115) (not read; unverified)][waldmann2019automated]. -/
theorem TermRewritingSemantics.step_isRewriteRelation (sem : TermRewritingSemantics L V)
    {R : Set (L.Term V × L.Term V)} (hR : sem.isSystem R) : IsRewriteRelation (sem.step R) := by
  refine ⟨sem.context_step R hR, ?_⟩
  intro s t hst σ
  -- Pull the step relation back along substitution and use minimality.
  refine sem.least R hR (fun a b => sem.step R (a.subst σ) (b.subst σ)) ?_ ?_ s t hst
  · intro l r h τ
    rw [subst_subst, subst_subst]
    exact sem.rule_step R hR l r h _
  · intro _ f args i a b hab
    let g := fun x : L.Term V => x.subst σ
    change sem.step R (.func f (g ∘ Function.update args i a))
      (.func f (g ∘ Function.update args i b))
    rw [Function.comp_update, Function.comp_update]
    exact sem.context_step R hR f (g ∘ args) i _ _ hab

end FirstOrder.Language.TermRewritingWanted
