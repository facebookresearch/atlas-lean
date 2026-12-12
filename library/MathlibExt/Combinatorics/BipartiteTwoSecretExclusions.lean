/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Bipartite exclusion graphs of two-secret transcripts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, two-secret questions, pp. 162–163. Vadhan asks for a list intersecting an unknown secret
pair. The shortest fixed transcript realizing a named incompatibility graph is characterized here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BipartiteTwoSecretExclusions

/-- **A family of transcript mismatch tests realizing a prescribed cross-side exclusion.**
A test's two predicates indicate which labels on each side disagree with its recorded
answer. A secret pair is impossible if some test rejects both. Every two different
labels from the same side must remain jointly possible, and the rejected cross-side
pairs must form exactly the specified relation. Predicate tables refer only to the
queries on a prescribed answer string, not assumed feasible for any secret pair, rather
than to other branches of an adaptive strategy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, two-secret questions, pp. 162–163. Vadhan allows a question to be answered by either
secret. This fixed-transcript compatibility requirement is defined here. -/
def realizes {A B Q : Type*} (E : A → B → Prop) (L : Q → A → Prop) (R : Q → B → Prop) :=
  (∀ q a b,L q a → L q b → a=b) ∧ (∀ q a b,R q a → R q b → a=b) ∧
    ∀ a b,E a b ↔ ∃ q,L q a ∧ R q b

/-- **The least transcript length equals the number of forbidden cross-side pairs.**
For arbitrary finite left and right secret catalogs and any set of forbidden cross pairs,
require every same-side pair of different secrets to remain possible. Each mismatch test
can then account for at most one forbidden pair. The bound is attained as a formal mismatch
table by binary questions with a fixed answer. A test for an isolated vertex is never
required, even if one catalog is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, two-secret questions, pp. 162–163. Vadhan studies a binary question oracle with two hidden
secrets. The exact exclusion cost on a single transcript is proved here. -/
theorem minimum {A B : Type*} (bad : Finset (A × B)) :
    IsLeast {n : ℕ | ∃ L : Fin n → A → Prop, ∃ R : Fin n → B → Prop,
      realizes (fun a b ↦ (a,b)∈bad) L R} bad.card := by
  classical
  let e : Fin bad.card ≃ {p // p∈bad} := (Fintype.equivFinOfCardEq (by simp)).symm
  constructor
  · refine ⟨fun i a ↦ (e i).val.1=a,fun i b ↦ (e i).val.2=b,?_,?_,?_⟩
    · intro i a b x y; exact x.symm.trans y
    · intro i a b x y; exact x.symm.trans y
    · intro a b; constructor
      · intro h; exact ⟨e.symm ⟨(a,b),h⟩,by simp,by simp⟩
      · rintro ⟨i,p,q⟩; have eq : (e i).val=(a,b) := Prod.ext p q
        exact eq ▸ (e i).property
  · rintro n ⟨L,R,left,right,cross⟩
    have pick (p : {z // z∈bad}) := (cross p.val.1 p.val.2).mp p.property
    let f := fun p ↦ (pick p).choose
    have inj : Function.Injective f := by
      intro p q h; have u := (pick p).choose_spec; have v := (pick q).choose_spec
      change f p=f q at h; change L (f p) _ ∧ R (f p) _ at u; change L (f q) _ ∧ R (f q) _ at v
      rw [h] at u; exact Subtype.ext (Prod.ext (left _ _ _ u.1 v.1) (right _ _ _ u.2 v.2))
    simpa using Fintype.card_le_of_injective f inj

end MathlibExt.Combinatorics.BipartiteTwoSecretExclusions
