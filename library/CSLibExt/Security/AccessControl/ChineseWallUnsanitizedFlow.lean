/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.AccessControl.ChineseWallSanitization
public import Mathlib.Logic.Relation

/-!
# Unsanitized information stays in its company dataset

Brewer and Nash's Theorem 4 for the Chinese Wall model with the $*$-property
(`Cslib.Security.AccessControl.ChineseWall.WritePermitted`). Information may flow in one step
from an object `c` to an object `d` when, in some history `N`, some subject `u` may write to `d`
under the $*$-property and, after a transition of the model for the request by `u` for `d`, can
read both `c` and `d`. `company_eq_or_sanitized_of_reflTransGen` proves that along every chain of
such steps from `a` to `b`, the object `a` is in the company dataset of `b` or holds sanitized
information.

A single step is `company_eq_or_sanitized_of_writePermitted`, and chains follow by induction on
their length. If `a` is not sanitized and a chain from `a` to `b` keeps `b` in `a`'s company
dataset, a further step from `b` to `c` either keeps `c` in that dataset or shows that `b`, and
so `a`, is sanitized.

The source's proof of Theorem 4 (Annex A, p. 12) takes the possible flows to be the reflexive
transitive closure of the relation that holds between two objects when some subject can read both,
with the pairs `(a, b)` such that `company a ≠ company b` and `company a ≠ yo` removed, so that the
conclusion holds there by definition. Here every step of a flow is instead a write that the
$*$-property allows, and the conclusion is proved. The histories are arbitrary, not only those
reachable from the all-false initial history.

## References

* [D. F. C. Brewer and M. J. Nash, *The Chinese Wall security policy*
  (Annex A, Axiom 6 and Theorem 4 with its proof, p. 12)][brewer1989chinesewall]
-/

public section

namespace Cslib.Security.AccessControl.ChineseWall

variable {Subject Object ConflictClass Dataset : Type*}

/-- **Unsanitized information stays in its company dataset.** Let subjects, objects,
conflict-of-interest classes and company datasets range over four arbitrary sets, possibly empty
or infinite. Each object $o_c$ has a conflict-of-interest class $x_c$ and a company dataset $y_c$,
and objects with the same company dataset have the same class. Fix a company dataset $y_o$ and a
class $x_o$ such that every object $o_c$ has $y_c = y_o$ if and only if $x_c = x_o$. The
information in an object $o_c$ is sanitized if $y_c = y_o$, and unsanitized otherwise.

A history $N$ assigns a truth value $N(u, c)$ to every subject $s_u$ and object $o_c$. In the
Chinese Wall model, a request by a subject $s_u$ for an object $o_r$ in a history $N$ is granted if
and only if every object $o_c$ with $N(u, c)$ true has $x_c \ne x_r$ or $y_c = y_r$. A transition
for a granted request leads from $N$ to the history $N'$ that has $N'(u, r)$ true and agrees with
$N$ everywhere else; a transition for a denied request leads from $N$ to $N$ itself. Under the
$*$-property, a subject $s_u$ may write to an object $o_d$ in a history $N$ exactly when some
transition for a request by $s_u$ for $o_d$, granted or denied, leads from $N$ to a history $N'$ in
which $N'(u, d)$ is true and no object $o_e$ with $N'(u, e)$ true has both $y_e \ne y_d$ and
$y_e \ne y_o$.

Say that information may flow in one step from an object $o_c$ to an object $o_d$ when there are a
history $N$, not necessarily reachable by transitions from the history that is false everywhere,
and a subject $s_u$ that may write to $o_d$ in $N$, such that some transition for a request by
$s_u$ for $o_d$, granted or denied, leads from $N$ to a history $N'$ in which $N'(u, c)$ and
$N'(u, d)$ are true. If information may flow from an object $o_a$ to an object $o_b$ along a chain
of zero or more such steps (with zero steps, $o_b = o_a$), then $y_a = y_b$ or the information in
$o_a$ is sanitized, $y_a = y_o$.

Source: derived here, after [D. F. C. Brewer and M. J. Nash, *The Chinese Wall security policy*
(Annex A, Axioms 1–2 and Definition 1, p. 10, and Definition 2, Axioms 5–6 and Theorem 4 with its
proof, p. 12)][brewer1989chinesewall], with each step of a flow read as an allowed write. -/
theorem company_eq_or_sanitized_of_reflTransGen {coi : Object → ConflictClass}
    {company : Object → Dataset} {sameClass : coi.FactorsThrough company} {yo : Dataset}
    {xo : ConflictClass} {sanitizedClass : ∀ o, company o = yo ↔ coi o = xo} {a b : Object}
    (hflow : Relation.ReflTransGen (fun c d => ∃ (N : Subject → Object → Bool) (u : Subject)
      (granted : Bool) (N' : Subject → Object → Bool),
        (model Subject coi company sameClass).2.Tr N (u, d, granted) N' ∧ N' u c = true ∧
          N' u d = true ∧ WritePermitted coi company sameClass yo xo sanitizedClass N u d) a b) :
    company a = company b ∨ Sanitized company yo a := by
  induction hflow with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    obtain ⟨_, _, _, _, htr, hread, -, hwrite⟩ := hstep
    rcases ih with hab | hsan
    · rcases company_eq_or_sanitized_of_writePermitted hwrite htr hread with hbc | hb
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr (hab.trans hb)
    · exact Or.inr hsan

end Cslib.Security.AccessControl.ChineseWall
