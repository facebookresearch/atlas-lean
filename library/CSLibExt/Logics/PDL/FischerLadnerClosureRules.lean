/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.FischerLadnerClosure
public import Mathlib.Order.Bounds.Defs

/-!
# Closure rules for the Fischer–Ladner set of a PDL formula

This file characterizes the Fischer–Ladner closure `fischerLadnerClosure.1 φ` of a PDL formula `φ`
as the least set of formulas (under set inclusion, over all sets of formulas) containing `φ` and
closed under the six Fischer–Ladner closure rules for implication, box, choice, sequence, iteration
and test.

## Main results

* `isLeast_fischerLadnerClosure`: for every PDL formula `φ`, `fischerLadnerClosure.1 φ` (viewed as
  a set of formulas) is the least set containing `φ` and closed under the six Fischer–Ladner rules.

## Implementation notes

The proof proceeds by mutual structural induction on formulas and programs, matching the mutual
recursion of `fischerLadnerClosure.fl` and `fischerLadnerClosure.b`, inside an ambient set `S` of
formulas. If `fl φ ⊆ S`, then `S` contains the conclusions of every rule that applies to a member of
`fl φ`; taking `S = fl φ` gives closure under the rules. Likewise, if `b α ψ ⊆ S` and `ψ ∈ S`, then
`S` contains the conclusions of every rule that applies to a member of `b α ψ`; here `ψ` is the
conclusion of the box rule for `[α]ψ`. For minimality, if `S` is closed under the six rules, then
`φ ∈ S` implies `fl φ ⊆ S`, and `[α]ψ ∈ S` implies `b α ψ ⊆ S`.

A. Platzer states the least-closed-set characterization in Definition 1 (pp. L25.1–L25.2) in a
diamond presentation with primitive connectives `¬`, `∨`, and `⟨·⟩`, and proves it for a tableau
construction in Lemma 6(3) (pp. L25.5–L25.6). Here `Cslib.PDL.Formula` uses primitive `⊥`, `→`,
and `[·]`, and the characterization is derived here directly from the recursive definition
`fischerLadnerClosure`.

## References

* [A. Platzer, *Lecture Notes on Theory of Dynamic Logic*, 15-816 Lecture 25, April 27, 2010
  (Definition 1, pp. L25.1–L25.2, and Lemma 6(3), pp. L25.5–L25.6)][platzer2010dltheo]
* [D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic* (§6.1, pp. 191–194, clauses (a)–(i) and
  Lemmas 6.1–6.2)][harel2000dynamic] (closure under the rules) (not read; unverified).
-/

@[expose] public section

namespace Cslib
namespace PDL

section FischerLadnerClosureRules

variable {Atom Label : Type*} [DecidableEq (Formula Atom Label)]

private theorem mem_b_self (α : Program Atom Label) (ψ : Formula Atom Label) :
    Formula.box α ψ ∈ fischerLadnerClosure.b α ψ := by
  cases α <;> simp [fischerLadnerClosure.b]

private theorem mem_fl_self (φ : Formula Atom Label) :
    φ ∈ fischerLadnerClosure.fl φ := by
  cases φ <;> simp [fischerLadnerClosure.fl, mem_b_self]

-- `S` contains the conclusions of every closure rule that applies to the given formula.
private def Conclusions (S : Set (Formula Atom Label)) : Formula Atom Label → Prop
  | .atom _ | .bot => True
  | .imp θ ψ => θ ∈ S ∧ ψ ∈ S
  | .box α ψ => ψ ∈ S ∧ match α with
    | .atomic _ => True
    | .choice β γ => Formula.box β ψ ∈ S ∧ Formula.box γ ψ ∈ S
    | .seq β γ => Formula.box β (.box γ ψ) ∈ S
    | .star β => Formula.box β (.box (.star β) ψ) ∈ S
    | .test θ => θ ∈ S

mutual

private theorem fl_closed {S : Set (Formula Atom Label)} (φ : Formula Atom Label)
    (hs : ∀ χ ∈ fischerLadnerClosure.fl φ, χ ∈ S) :
    ∀ χ ∈ fischerLadnerClosure.fl φ, Conclusions S χ := by
  match φ with
  | .atom a | .bot => simp [fischerLadnerClosure.fl, Conclusions]
  | .imp θ ψ =>
    simp only [fischerLadnerClosure.fl, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq] at hs ⊢
    exact ⟨⟨⟨hs.1.2 _ (mem_fl_self θ), hs.2 _ (mem_fl_self ψ)⟩, fl_closed θ hs.1.2⟩,
      fl_closed ψ hs.2⟩
  | .box α ψ =>
    simp only [fischerLadnerClosure.fl, Finset.mem_union, or_imp, forall_and] at hs ⊢
    exact ⟨b_closed α ψ (hs.2 _ (mem_fl_self ψ)) hs.1, fl_closed ψ hs.2⟩

private theorem b_closed {S : Set (Formula Atom Label)} (α : Program Atom Label)
    (ψ : Formula Atom Label) (hψ : ψ ∈ S) (hs : ∀ χ ∈ fischerLadnerClosure.b α ψ, χ ∈ S) :
    ∀ χ ∈ fischerLadnerClosure.b α ψ, Conclusions S χ := by
  match α with
  | .atomic a => simpa [fischerLadnerClosure.b, Conclusions] using hψ
  | .choice β γ =>
    simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq] at hs ⊢
    exact ⟨⟨⟨hψ, hs.1.2 _ (mem_b_self β ψ), hs.2 _ (mem_b_self γ ψ)⟩, b_closed β ψ hψ hs.1.2⟩,
      b_closed γ ψ hψ hs.2⟩
  | .seq β γ =>
    simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq] at hs ⊢
    exact ⟨⟨⟨hψ, hs.1.2 _ (mem_b_self β _)⟩, b_closed β _ (hs.2 _ (mem_b_self γ ψ)) hs.1.2⟩,
      b_closed γ ψ hψ hs.2⟩
  | .star β =>
    simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq] at hs ⊢
    exact ⟨⟨hψ, hs.2 _ (mem_b_self β _)⟩, b_closed β _ hs.1 hs.2⟩
  | .test θ =>
    simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq] at hs ⊢
    exact ⟨⟨hψ, hs.2 _ (mem_fl_self θ)⟩, fl_closed θ hs.2⟩

end

mutual

private theorem fl_subset_of_closed {S : Set (Formula Atom Label)}
    (hS : ∀ χ ∈ S, Conclusions S χ) (φ : Formula Atom Label) (hφ : φ ∈ S) :
    ∀ χ ∈ fischerLadnerClosure.fl φ, χ ∈ S := by
  have h := hS φ hφ
  match φ with
  | .atom a | .bot => simpa [fischerLadnerClosure.fl] using hφ
  | .imp θ ψ =>
    simp only [fischerLadnerClosure.fl, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq]
    exact ⟨⟨hφ, fl_subset_of_closed hS θ h.1⟩, fl_subset_of_closed hS ψ h.2⟩
  | .box α ψ =>
    simp only [fischerLadnerClosure.fl, Finset.mem_union, or_imp, forall_and]
    exact ⟨b_subset_of_closed hS α ψ hφ, fl_subset_of_closed hS ψ h.1⟩

private theorem b_subset_of_closed {S : Set (Formula Atom Label)}
    (hS : ∀ χ ∈ S, Conclusions S χ) (α : Program Atom Label) (ψ : Formula Atom Label)
    (hαψ : Formula.box α ψ ∈ S) : ∀ χ ∈ fischerLadnerClosure.b α ψ, χ ∈ S := by
  have h := hS _ hαψ
  match α with
  | .atomic a => simpa [fischerLadnerClosure.b] using hαψ
  | .choice β γ =>
    simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq]
    exact ⟨⟨hαψ, b_subset_of_closed hS β ψ h.2.1⟩, b_subset_of_closed hS γ ψ h.2.2⟩
  | .seq β γ =>
    simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq]
    exact ⟨⟨hαψ, b_subset_of_closed hS β _ h.2⟩, b_subset_of_closed hS γ ψ (hS _ h.2).1⟩
  | .star β =>
    simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq]
    exact ⟨hαψ, b_subset_of_closed hS β _ h.2⟩
  | .test θ =>
    simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton, or_imp,
      forall_and, forall_eq]
    exact ⟨hαψ, fl_subset_of_closed hS θ h.2⟩

end

/-- **Closure rules for the Fischer–Ladner set of a PDL formula.** Over any types of propositional
atoms and atomic action labels (assuming decidable equality on PDL formulas to form the finite set
$\operatorname{FL}(\varphi)$, with no finiteness or nonemptiness assumptions on the atom or label
types), for any PDL formula $\varphi$, its Fischer–Ladner closure $\operatorname{FL}(\varphi)$
(viewed as a subset of all PDL formulas) is the least set $S$ of PDL formulas, under set inclusion
over all sets of formulas (finite or infinite), containing $\varphi$ and closed under the following
six rules, where $\theta$ and $\psi$ range over PDL formulas and $\alpha$ and $\beta$ range over
PDL programs:

- from $\theta \to \psi \in S$, include both $\theta \in S$ and $\psi \in S$;
- from $[\alpha]\psi \in S$, include $\psi \in S$;
- from $[\alpha \cup \beta]\psi \in S$, include both $[\alpha]\psi \in S$ and $[\beta]\psi \in S$;
- from $[\alpha;\beta]\psi \in S$, include $[\alpha][\beta]\psi \in S$;
- from $[\alpha^*]\psi \in S$, include $[\alpha][\alpha^*]\psi \in S$;
- from $[\theta?]\psi \in S$, include $\theta \in S$.

Platzer states the least-closed-set characterization in Definition 1 (pp. L25.1–L25.2) with
primitive connectives $\neg$, $\vee$, and $\langle\cdot\rangle$ and proves it for a tableau
construction in Lemma 6(3) (pp. L25.5–L25.6); here PDL formulas use primitive $\bot$, $\to$,
and $[\cdot]$, and the characterization is derived here directly from the mutual recursion defining
$\operatorname{FL}(\varphi)$.

Sources:
- [A. Platzer, *Lecture Notes on Theory of Dynamic Logic*, 15-816 Lecture 25, April 27, 2010
  (Definition 1, pp. L25.1–L25.2, and Lemma 6(3), pp. L25.5–L25.6)][platzer2010dltheo] (the least
  closed set, in a diamond presentation).
- [D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic* (§6.1, pp. 191–194, clauses (a)–(i) and
  Lemmas 6.1–6.2)][harel2000dynamic] (closure under the rules) (not read; unverified). -/
public theorem isLeast_fischerLadnerClosure (φ : Formula Atom Label) :
    IsLeast
      { S : Set (Formula Atom Label) |
        φ ∈ S ∧
        (∀ θ ψ, Formula.imp θ ψ ∈ S → θ ∈ S ∧ ψ ∈ S) ∧
        (∀ α ψ, Formula.box α ψ ∈ S → ψ ∈ S) ∧
        (∀ α β ψ, Formula.box (.choice α β) ψ ∈ S →
          Formula.box α ψ ∈ S ∧ Formula.box β ψ ∈ S) ∧
        (∀ α β ψ, Formula.box (.seq α β) ψ ∈ S → Formula.box α (.box β ψ) ∈ S) ∧
        (∀ α ψ, Formula.box (.star α) ψ ∈ S → Formula.box α (.box (.star α) ψ) ∈ S) ∧
        (∀ θ ψ, Formula.box (.test θ) ψ ∈ S → θ ∈ S) }
      (fischerLadnerClosure.1 φ : Set (Formula Atom Label)) := by
  refine ⟨⟨mem_fl_self φ, ?_⟩, ?_⟩
  · have h := fl_closed φ fun _ hχ => hχ
    exact ⟨fun _ _ hχ => h _ hχ, fun _ _ hχ => (h _ hχ).1, fun _ _ _ hχ => (h _ hχ).2,
      fun _ _ _ hχ => (h _ hχ).2, fun _ _ hχ => (h _ hχ).2, fun _ _ hχ => (h _ hχ).2⟩
  · rintro S ⟨hφ, himp, hbox, hchoice, hseq, hstar, htest⟩
    refine fl_subset_of_closed (fun χ hχ => ?_) φ hφ
    match χ with
    | .atom _ | .bot => trivial
    | .imp θ ψ => exact himp θ ψ hχ
    | .box (.atomic a) ψ => exact ⟨hbox _ ψ hχ, trivial⟩
    | .box (.choice α β) ψ => exact ⟨hbox _ ψ hχ, hchoice α β ψ hχ⟩
    | .box (.seq α β) ψ => exact ⟨hbox _ ψ hχ, hseq α β ψ hχ⟩
    | .box (.star α) ψ => exact ⟨hbox _ ψ hχ, hstar α ψ hχ⟩
    | .box (.test θ) ψ => exact ⟨hbox _ ψ hχ, htest θ ψ hχ⟩

end FischerLadnerClosureRules

end PDL
end Cslib
