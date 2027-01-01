/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.AccessControl.ChineseWall

/-!
# Sanitized information and the Chinese Wall $*$-property

Brewer and Nash's write-access rule for the Chinese Wall model
`Cslib.Security.AccessControl.ChineseWall.model`, whose transitions decide access requests by the
simple-security rule. One company dataset `yo` is reserved for sanitized information, and an
object is in `yo` exactly when it is in a distinguished conflict-of-interest class `xo` (Axiom 5).
An object contains sanitized information if its dataset is `yo`, and unsanitized information
otherwise (Definition 2). `WritePermitted` decides write access to an object `b` by a subject `u`
as Axiom 6 does, on the history `N'` to which the model's transition for the request by `u` for
`b` leads: write access is permitted exactly when `N' u b` is true and no object in `u`'s row of
`N'` holds unsanitized information of a company dataset other than `b`'s. Following the source,
the objects that `u` can read are those that its row of `N'` records.

`writePermitted_iff` restates the rule on the history before the request, and
`company_eq_or_sanitized_of_writePermitted` proves that a subject may write to an object only if
every object it can read is in the same company dataset or contains sanitized information.

## References

* David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, *Proceedings of the
  1989 IEEE Symposium on Security and Privacy*, pp. 206–214 (1989), Annex A, “Sanitized
  information”, p. 213, Definition 2 and Axioms 5–6.
-/

@[expose] public section

namespace Cslib.Security.AccessControl.ChineseWall

variable {Subject Object ConflictClass Dataset : Type*}

/-- **Sanitized information.** In the Chinese Wall model, with a company dataset $y_a$ for each
object $o_a$ and a fixed company dataset $y_o$, the information in an object $o_a$ is *sanitized*
when $y_a = y_o$ and *unsanitized* otherwise.

Source: as defined on the repository page
`sanitized-information-and-the-chinese-wall-star-property.md` in the folder `chinese-wall-policy/`
of `graph/roadmap/ComputerScience/computer-security/`, which credits [D. F. C. Brewer and
M. J. Nash, *The Chinese Wall security policy*][brewer1989chinesewallproceedings] (Annex A,
"Basic model" (Definition 1), p. 212, and "Sanitized information" (Definition 2 and Axioms 5–6),
p. 213) (not read; unverified). -/
def Sanitized (company : Object → Dataset) (yo : Dataset) (a : Object) : Prop :=
  company a = yo

instance [DecidableEq Dataset] (company : Object → Dataset) (yo : Dataset) (a : Object) :
    Decidable (Sanitized company yo a) :=
  inferInstanceAs (Decidable (company a = yo))

/-- **Sanitized information and the Chinese Wall $*$-property.** In the Chinese Wall model
`model`, with labels `coi` and `company` such that objects in the same company dataset belong to
the same conflict-of-interest class, fix a company dataset `yo` and a conflict-of-interest class
`xo` such that an object's dataset is `yo` if and only if its class is `xo` (Axiom 5). An object
`a` contains sanitized information if `company a = yo`, and unsanitized information if
`company a ≠ yo` (Definition 2). Write access to an object `b` by a subject `u` in the history
`N` is permitted if and only if some transition of `model` for a request by `u` for `b`, with
either outcome, leads from `N` to a history `N'` in which `N' u b = true` and no object `a` with
`N' u a = true` satisfies both `company a ≠ company b` and `company a ≠ yo` (Axiom 6). Following
the source, the objects that `u` can read are those `a` with `N' u a = true`.

Source: David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, Annex A,
“Sanitized information”, p. 213, Definition 2 and Axioms 5–6. -/
def WritePermitted (coi : Object → ConflictClass) (company : Object → Dataset)
    (sameClass : coi.FactorsThrough company) (yo : Dataset) (xo : ConflictClass)
    (_sanitizedClass : ∀ o, company o = yo ↔ coi o = xo) (N : Subject → Object → Bool)
    (u : Subject) (b : Object) : Prop :=
  ∃ granted N', (model Subject coi company sameClass).2.Tr N (u, b, granted) N' ∧
    N' u b = true ∧ ¬∃ a, N' u a = true ∧ company a ≠ company b ∧ ¬Sanitized company yo a

-- The model has at most one transition from a history for each request: the simple-security rule
-- fixes the outcome, and the outcome fixes the next history.
private theorem model_tr_unique {coi : Object → ConflictClass} {company : Object → Dataset}
    {sameClass : coi.FactorsThrough company} {N N₁ N₂ : Subject → Object → Bool} {u : Subject}
    {r : Object} {g₁ g₂ : Bool} (h₁ : (model Subject coi company sameClass).2.Tr N (u, r, g₁) N₁)
    (h₂ : (model Subject coi company sameClass).2.Tr N (u, r, g₂) N₂) : g₁ = g₂ ∧ N₁ = N₂ := by
  obtain ⟨hg₁, hN₁⟩ := h₁
  obtain ⟨hg₂, hN₂⟩ := h₂
  obtain rfl : g₁ = g₂ := Bool.eq_iff_iff.mpr (hg₁.trans hg₂.symm)
  refine ⟨rfl, ?_⟩
  cases g₁ with
  | false => exact hN₁.trans hN₂.symm
  | true =>
    funext v c
    by_cases hvc : (v, c) = (u, r)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvc
      exact hN₁.1.trans hN₂.1.symm
    · exact (hN₁.2 v c hvc).trans (hN₂.2 v c hvc).symm

-- Write access restated on the history `N` before the request: the simple-security rule grants
-- the request or `u` has accessed `b` already, and every object that `u` has accessed is in `b`'s
-- company dataset or contains sanitized information.
theorem writePermitted_iff {coi : Object → ConflictClass} {company : Object → Dataset}
    {sameClass : coi.FactorsThrough company} {yo : Dataset} {xo : ConflictClass}
    {sanitizedClass : ∀ o, company o = yo ↔ coi o = xo} {N : Subject → Object → Bool}
    {u : Subject} {b : Object} :
    WritePermitted coi company sameClass yo xo sanitizedClass N u b ↔
      ((∀ c, N u c = true → coi c ≠ coi b ∨ company c = company b) ∨ N u b = true) ∧
        ∀ a, N u a = true → company a = company b ∨ Sanitized company yo a := by
  classical
  constructor
  · rintro ⟨granted, N', ⟨hg, hN⟩, hb, hnone⟩
    have hall : ∀ a, N' u a = true → company a = company b ∨ Sanitized company yo a :=
      fun a ha => by_contra fun h => hnone ⟨a, ha, (not_or.mp h).1, (not_or.mp h).2⟩
    cases granted with
    | false =>
      obtain rfl : N' = N := hN
      exact ⟨Or.inr hb, hall⟩
    | true =>
      refine ⟨Or.inl (hg.mp rfl), fun a ha => ?_⟩
      by_cases hab : a = b
      · exact Or.inl (congrArg company hab)
      · exact hall a ((hN.2 u a fun h => hab (Prod.mk.inj h).2).trans ha)
  · rintro ⟨hgrant, hall⟩
    by_cases hc : ∀ c, N u c = true → coi c ≠ coi b ∨ company c = company b
    · refine ⟨true, fun v c => if (v, c) = (u, b) then true else N v c,
        ⟨⟨fun _ => hc, fun _ => rfl⟩, ite_eq_left rfl, fun _ _ hne => ite_eq_right hne⟩,
        ite_eq_left rfl, ?_⟩
      rintro ⟨a, ha, hne, hns⟩
      have hab : (u, a) ≠ (u, b) := fun h => hne (congrArg company (Prod.mk.inj h).2)
      exact (hall a ((ite_eq_right hab).symm.trans ha)).elim hne hns
    · refine ⟨false, N, ⟨iff_of_false Bool.false_ne_true hc, rfl⟩, hgrant.resolve_left hc, ?_⟩
      rintro ⟨a, ha, hne, hns⟩
      exact (hall a ha).elim hne hns

/-- **A Chinese Wall write needs every readable object in the same dataset or sanitized.** In
the Chinese Wall model `model`, with labels `coi` and `company` such that objects in the same
company dataset belong to the same conflict-of-interest class, fix a company dataset `yo` and a
conflict-of-interest class `xo` such that an object's dataset is `yo` if and only if its class
is `xo`. Suppose that write access to an object `b` by a subject `u` in the history `N` is
permitted by the $*$-property `WritePermitted`. Then for every transition of `model` for a
request by `u` for `b`, with either outcome, from `N` to a history `N'`, every object `a` with
`N' u a = true`, that is, every object that `u` can read, satisfies `company a = company b` or
contains sanitized information, `company a = yo`. So a subject may write to an object only if
every object it can read is either in the same company dataset or sanitized.

Source: David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, Annex A,
“Sanitized information”, p. 213, Axiom 6, from which this is derived. -/
theorem company_eq_or_sanitized_of_writePermitted {coi : Object → ConflictClass}
    {company : Object → Dataset} {sameClass : coi.FactorsThrough company} {yo : Dataset}
    {xo : ConflictClass} {sanitizedClass : ∀ o, company o = yo ↔ coi o = xo}
    {N N' : Subject → Object → Bool} {u : Subject} {b : Object} {granted : Bool}
    (h : WritePermitted coi company sameClass yo xo sanitizedClass N u b)
    (htr : (model Subject coi company sameClass).2.Tr N (u, b, granted) N') {a : Object}
    (ha : N' u a = true) : company a = company b ∨ Sanitized company yo a := by
  obtain ⟨_, N'', htr', -, hnone⟩ := h
  obtain ⟨-, rfl⟩ := model_tr_unique htr htr'
  exact by_contra fun hne => hnone ⟨a, ha, (not_or.mp hne).1, (not_or.mp hne).2⟩

end Cslib.Security.AccessControl.ChineseWall
