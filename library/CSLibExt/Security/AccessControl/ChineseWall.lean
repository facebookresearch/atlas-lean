/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.Basic

/-!
# The Chinese Wall model

The basic read-access policy uses fixed conflict-of-interest classes and company datasets for
objects, with no finiteness or nonemptiness assumptions on the types. A company dataset cannot
span different classes. The state is a Boolean history of granted accesses, initially all false.
An access is granted exactly when every object previously accessed by that subject is either in
a different class or in the same dataset as the requested object. A grant sets just the requested
cell to true; a denial leaves the history unchanged. The transition label distinguishes the two
outcomes even when a grant leaves the history unchanged. Write access and sanitized information
are outside this model.

## References

* David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, *Proceedings of the
  1989 IEEE Symposium on Security and Privacy*, pp. 206–214 (1989), Annex A, “Basic model”,
  p. 212, Axioms 1–4, Corollary 1 and Definition 1.
-/

@[expose] public section

namespace Cslib.Security.AccessControl.ChineseWall

variable {Object ConflictClass Dataset : Type*}

/-- **The Chinese Wall model.** For arbitrary types of subjects, objects, conflict-of-interest
classes and company datasets, `coi` and `company` label the objects. The hypothesis that `coi`
factors through `company` means that equal dataset labels imply equal class labels (Axiom 1).

The model pairs the all-false initial history (Axiom 3) with a labelled transition system on
Boolean histories `N`, where `N u c` records whether subject `u` has ever been granted access to
object `c` (Definition 1). A label `(u, r, granted)` records a request by `u` for `r` and its
outcome: `granted` is true if and only if, for every `c` with `N u c = true`, either
`coi c ≠ coi r` or `company c = company r` (Axiom 2). This condition holds vacuously when the
requesting subject's row is all false (Axiom 4), regardless of other subjects' histories. On a
grant, only the cell `(u, r)` is set to true, even if it was already true. On a denial the
history is unchanged. There are no write or sanitization rules.

Source: David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, Annex A,
“Basic model”, p. 212, Axioms 1–4, Corollary 1 and Definition 1. -/
def model (Subject : Type*) (coi : Object → ConflictClass) (company : Object → Dataset)
    (_sameClass : coi.FactorsThrough company) :
    (Subject → Object → Bool) × LTS (Subject → Object → Bool) (Subject × Object × Bool) :=
  (fun _ _ => false, {
    Tr N request N' :=
      let (u, r, granted) := request
      (granted = true ↔ ∀ c, N u c = true → coi c ≠ coi r ∨ company c = company r) ∧
        (if granted then
          N' u r = true ∧ ∀ v c, (v, c) ≠ (u, r) → N' v c = N v c
        else N' = N) })

/-- **An empty subject history permits every request.** Fix labels `coi` and `company` such that
objects in the same company dataset belong to the same conflict-of-interest class. If `N u c`
is false for every object `c`, then there is a grant transition from `N` for any object `r`,
regardless of what other subjects have accessed. No finiteness is required.

Source: David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, Annex A,
“Basic model”, p. 212, Axiom 4, derived here from the simple-security rule. -/
theorem exists_granted_transition_of_empty_row {Subject : Type*}
    {coi : Object → ConflictClass} {company : Object → Dataset}
    (sameClass : coi.FactorsThrough company) {N : Subject → Object → Bool} {u : Subject}
    (h : ∀ c, N u c = false) (r : Object) :
    ∃ N', (model Subject coi company sameClass).2.Tr N (u, r, true) N' := by
  classical
  refine ⟨fun v c => if (v, c) = (u, r) then true else N v c, ?_⟩
  refine ⟨⟨?_, fun _ => rfl⟩, ite_eq_left rfl, fun _ _ hne => ite_eq_right hne⟩
  intro _ c hc
  simp [h c] at hc

end Cslib.Security.AccessControl.ChineseWall
