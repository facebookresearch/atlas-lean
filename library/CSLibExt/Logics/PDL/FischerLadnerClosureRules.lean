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
recursion of `fischerLadnerClosure.fl` and `fischerLadnerClosure.b`. For `b α ψ`, all six rules
preserve membership in `b α ψ` except box peeling: the body of any box in `b α ψ` is either in
`b α ψ` or equal to the continuation `ψ`, so it stays inside `fl ([α]ψ) = b α ψ ∪ fl ψ`.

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
  cases φ with
  | atom a => simp [fischerLadnerClosure.fl]
  | bot => simp [fischerLadnerClosure.fl]
  | imp φ ψ => simp [fischerLadnerClosure.fl]
  | box α ψ => exact Finset.mem_union_left _ (mem_b_self α ψ)

mutual

private theorem fl_closed (φ : Formula Atom Label) :
    (∀ θ ψ, Formula.imp θ ψ ∈ fischerLadnerClosure.fl φ →
      θ ∈ fischerLadnerClosure.fl φ ∧ ψ ∈ fischerLadnerClosure.fl φ) ∧
    (∀ α ψ, Formula.box α ψ ∈ fischerLadnerClosure.fl φ →
      ψ ∈ fischerLadnerClosure.fl φ) ∧
    (∀ α β ψ, Formula.box (.choice α β) ψ ∈ fischerLadnerClosure.fl φ →
      Formula.box α ψ ∈ fischerLadnerClosure.fl φ ∧
        Formula.box β ψ ∈ fischerLadnerClosure.fl φ) ∧
    (∀ α β ψ, Formula.box (.seq α β) ψ ∈ fischerLadnerClosure.fl φ →
      Formula.box α (.box β ψ) ∈ fischerLadnerClosure.fl φ) ∧
    (∀ α ψ, Formula.box (.star α) ψ ∈ fischerLadnerClosure.fl φ →
      Formula.box α (.box (.star α) ψ) ∈ fischerLadnerClosure.fl φ) ∧
    (∀ θ ψ, Formula.box (.test θ) ψ ∈ fischerLadnerClosure.fl φ →
      θ ∈ fischerLadnerClosure.fl φ) := by
  match φ with
  | .atom a =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [fischerLadnerClosure.fl]
  | .bot =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [fischerLadnerClosure.fl]
  | .imp φ₁ φ₂ =>
    have ih₁ := fl_closed φ₁
    have ih₂ := fl_closed φ₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with (⟨rfl, rfl⟩ | h) | h
      · exact ⟨Or.inl (Or.inr (mem_fl_self φ₁)), Or.inr (mem_fl_self φ₂)⟩
      · obtain ⟨hθ, hψ⟩ := ih₁.1 θ ψ h
        exact ⟨Or.inl (Or.inr hθ), Or.inl (Or.inr hψ)⟩
      · obtain ⟨hθ, hψ⟩ := ih₂.1 θ ψ h
        exact ⟨Or.inr hθ, Or.inr hψ⟩
    · intro α ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (ih₁.2.1 α ψ h))
      · exact Or.inr (ih₂.2.1 α ψ h)
    · intro α β ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · obtain ⟨hα, hβ⟩ := ih₁.2.2.1 α β ψ h
        exact ⟨Or.inl hα, Or.inl hβ⟩
      · obtain ⟨hα, hβ⟩ := ih₂.2.2.1 α β ψ h
        exact ⟨Or.inr hα, Or.inr hβ⟩
    · intro α β ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (ih₁.2.2.2.1 α β ψ h)
      · exact Or.inr (ih₂.2.2.2.1 α β ψ h)
    · intro α ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (ih₁.2.2.2.2.1 α ψ h)
      · exact Or.inr (ih₂.2.2.2.2.1 α ψ h)
    · intro θ ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (ih₁.2.2.2.2.2 θ ψ h))
      · exact Or.inr (ih₂.2.2.2.2.2 θ ψ h)
  | .box α₀ ψ₀ =>
    have ihb := b_closed α₀ ψ₀
    have ihψ := fl_closed ψ₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union] at h ⊢
      rcases h with h | h
      · obtain ⟨hθ, hψ⟩ := ihb.1 θ ψ h
        exact ⟨Or.inl hθ, Or.inl hψ⟩
      · obtain ⟨hθ, hψ⟩ := ihψ.1 θ ψ h
        exact ⟨Or.inr hθ, Or.inr hψ⟩
    · intro α ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union] at h ⊢
      rcases h with h | h
      · rcases ihb.2.1 α ψ h with h' | rfl
        · exact Or.inl h'
        · exact Or.inr (mem_fl_self ψ)
      · exact Or.inr (ihψ.2.1 α ψ h)
    · intro α β ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union] at h ⊢
      rcases h with h | h
      · obtain ⟨hα, hβ⟩ := ihb.2.2.1 α β ψ h
        exact ⟨Or.inl hα, Or.inl hβ⟩
      · obtain ⟨hα, hβ⟩ := ihψ.2.2.1 α β ψ h
        exact ⟨Or.inr hα, Or.inr hβ⟩
    · intro α β ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (ihb.2.2.2.1 α β ψ h)
      · exact Or.inr (ihψ.2.2.2.1 α β ψ h)
    · intro α ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (ihb.2.2.2.2.1 α ψ h)
      · exact Or.inr (ihψ.2.2.2.2.1 α ψ h)
    · intro θ ψ h
      simp only [fischerLadnerClosure.fl, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (ihb.2.2.2.2.2 θ ψ h)
      · exact Or.inr (ihψ.2.2.2.2.2 θ ψ h)

private theorem b_closed (α₀ : Program Atom Label) (ψ₀ : Formula Atom Label) :
    (∀ θ ψ, Formula.imp θ ψ ∈ fischerLadnerClosure.b α₀ ψ₀ →
      θ ∈ fischerLadnerClosure.b α₀ ψ₀ ∧ ψ ∈ fischerLadnerClosure.b α₀ ψ₀) ∧
    (∀ α ψ, Formula.box α ψ ∈ fischerLadnerClosure.b α₀ ψ₀ →
      ψ ∈ fischerLadnerClosure.b α₀ ψ₀ ∨ ψ = ψ₀) ∧
    (∀ α β ψ, Formula.box (.choice α β) ψ ∈ fischerLadnerClosure.b α₀ ψ₀ →
      Formula.box α ψ ∈ fischerLadnerClosure.b α₀ ψ₀ ∧
        Formula.box β ψ ∈ fischerLadnerClosure.b α₀ ψ₀) ∧
    (∀ α β ψ, Formula.box (.seq α β) ψ ∈ fischerLadnerClosure.b α₀ ψ₀ →
      Formula.box α (.box β ψ) ∈ fischerLadnerClosure.b α₀ ψ₀) ∧
    (∀ α ψ, Formula.box (.star α) ψ ∈ fischerLadnerClosure.b α₀ ψ₀ →
      Formula.box α (.box (.star α) ψ) ∈ fischerLadnerClosure.b α₀ ψ₀) ∧
    (∀ θ ψ, Formula.box (.test θ) ψ ∈ fischerLadnerClosure.b α₀ ψ₀ →
      θ ∈ fischerLadnerClosure.b α₀ ψ₀) := by
  match α₀ with
  | .atomic a =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [fischerLadnerClosure.b]
  | .choice β γ =>
    have ihβ := b_closed β ψ₀
    have ihγ := b_closed γ ψ₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · obtain ⟨hθ, hψ⟩ := ihβ.1 θ ψ h
        exact ⟨Or.inl (Or.inr hθ), Or.inl (Or.inr hψ)⟩
      · obtain ⟨hθ, hψ⟩ := ihγ.1 θ ψ h
        exact ⟨Or.inr hθ, Or.inr hψ⟩
    · intro α ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with (⟨rfl, rfl⟩ | h) | h
      · exact Or.inr rfl
      · rcases ihβ.2.1 α ψ h with h' | rfl
        · exact Or.inl (Or.inl (Or.inr h'))
        · exact Or.inr rfl
      · rcases ihγ.2.1 α ψ h with h' | rfl
        · exact Or.inl (Or.inr h')
        · exact Or.inr rfl
    · intro α₁ α₂ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with (h0 | h) | h
      · cases h0
        exact ⟨Or.inl (Or.inr (mem_b_self β ψ₀)), Or.inr (mem_b_self γ ψ₀)⟩
      · obtain ⟨h₁, h₂⟩ := ihβ.2.2.1 α₁ α₂ ψ h
        exact ⟨Or.inl (Or.inr h₁), Or.inl (Or.inr h₂)⟩
      · obtain ⟨h₁, h₂⟩ := ihγ.2.2.1 α₁ α₂ ψ h
        exact ⟨Or.inr h₁, Or.inr h₂⟩
    · intro α₁ α₂ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (ihβ.2.2.2.1 α₁ α₂ ψ h))
      · exact Or.inr (ihγ.2.2.2.1 α₁ α₂ ψ h)
    · intro α₁ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (ihβ.2.2.2.2.1 α₁ ψ h))
      · exact Or.inr (ihγ.2.2.2.2.1 α₁ ψ h)
    · intro θ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (ihβ.2.2.2.2.2 θ ψ h))
      · exact Or.inr (ihγ.2.2.2.2.2 θ ψ h)
  | .seq β γ =>
    have ihβ := b_closed β (.box γ ψ₀)
    have ihγ := b_closed γ ψ₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · obtain ⟨hθ, hψ⟩ := ihβ.1 θ ψ h
        exact ⟨Or.inl (Or.inr hθ), Or.inl (Or.inr hψ)⟩
      · obtain ⟨hθ, hψ⟩ := ihγ.1 θ ψ h
        exact ⟨Or.inr hθ, Or.inr hψ⟩
    · intro α ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with (⟨rfl, rfl⟩ | h) | h
      · exact Or.inr rfl
      · rcases ihβ.2.1 α ψ h with h' | rfl
        · exact Or.inl (Or.inl (Or.inr h'))
        · exact Or.inl (Or.inr (mem_b_self γ ψ₀))
      · rcases ihγ.2.1 α ψ h with h' | rfl
        · exact Or.inl (Or.inr h')
        · exact Or.inr rfl
    · intro α₁ α₂ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      rcases h with h | h
      · obtain ⟨h₁, h₂⟩ := ihβ.2.2.1 α₁ α₂ ψ h
        exact ⟨Or.inl (Or.inr h₁), Or.inl (Or.inr h₂)⟩
      · obtain ⟨h₁, h₂⟩ := ihγ.2.2.1 α₁ α₂ ψ h
        exact ⟨Or.inr h₁, Or.inr h₂⟩
    · intro α₁ α₂ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with (h0 | h) | h
      · cases h0
        exact Or.inl (Or.inr (mem_b_self β (.box γ ψ₀)))
      · exact Or.inl (Or.inr (ihβ.2.2.2.1 α₁ α₂ ψ h))
      · exact Or.inr (ihγ.2.2.2.1 α₁ α₂ ψ h)
    · intro α₁ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (ihβ.2.2.2.2.1 α₁ ψ h))
      · exact Or.inr (ihγ.2.2.2.2.1 α₁ ψ h)
    · intro θ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (ihβ.2.2.2.2.2 θ ψ h))
      · exact Or.inr (ihγ.2.2.2.2.2 θ ψ h)
  | .star β =>
    have ihβ := b_closed β (.box (.star β) ψ₀)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      obtain ⟨hθ, hψ⟩ := ihβ.1 θ ψ h
      exact ⟨Or.inr hθ, Or.inr hψ⟩
    · intro α ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | h
      · exact Or.inr rfl
      · rcases ihβ.2.1 α ψ h with h' | rfl
        · exact Or.inl (Or.inr h')
        · exact Or.inl (Or.inl rfl)
    · intro α₁ α₂ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      obtain ⟨h₁, h₂⟩ := ihβ.2.2.1 α₁ α₂ ψ h
      exact ⟨Or.inr h₁, Or.inr h₂⟩
    · intro α₁ α₂ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      exact Or.inr (ihβ.2.2.2.1 α₁ α₂ ψ h)
    · intro α₁ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with h0 | h
      · cases h0
        exact Or.inr (mem_b_self β (.box (.star β) ψ₀))
      · exact Or.inr (ihβ.2.2.2.2.1 α₁ ψ h)
    · intro θ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      exact Or.inr (ihβ.2.2.2.2.2 θ ψ h)
  | .test θ₀ =>
    have ihθ := fl_closed θ₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or] at h ⊢
      obtain ⟨hθ, hψ⟩ := ihθ.1 θ ψ h
      exact ⟨Or.inr hθ, Or.inr hψ⟩
    · intro α ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | h
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (ihθ.2.1 α ψ h))
    · intro α₁ α₂ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      obtain ⟨h₁, h₂⟩ := ihθ.2.2.1 α₁ α₂ ψ h
      exact ⟨Or.inr h₁, Or.inr h₂⟩
    · intro α₁ α₂ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      exact Or.inr (ihθ.2.2.2.1 α₁ α₂ ψ h)
    · intro α₁ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton,
        Formula.box.injEq, reduceCtorEq, false_and, false_or] at h ⊢
      exact Or.inr (ihθ.2.2.2.2.1 α₁ ψ h)
    · intro θ ψ h
      simp only [fischerLadnerClosure.b, Finset.mem_union, Finset.mem_singleton] at h ⊢
      rcases h with h0 | h
      · cases h0
        exact Or.inr (mem_fl_self θ₀)
      · exact Or.inr (ihθ.2.2.2.2.2 θ ψ h)

end

mutual

private theorem fl_subset_of_closed {S : Set (Formula Atom Label)}
    (himp : ∀ θ ψ, Formula.imp θ ψ ∈ S → θ ∈ S ∧ ψ ∈ S)
    (hbox : ∀ α ψ, Formula.box α ψ ∈ S → ψ ∈ S)
    (hchoice : ∀ α β ψ, Formula.box (.choice α β) ψ ∈ S →
      Formula.box α ψ ∈ S ∧ Formula.box β ψ ∈ S)
    (hseq : ∀ α β ψ, Formula.box (.seq α β) ψ ∈ S → Formula.box α (.box β ψ) ∈ S)
    (hstar : ∀ α ψ, Formula.box (.star α) ψ ∈ S → Formula.box α (.box (.star α) ψ) ∈ S)
    (htest : ∀ θ ψ, Formula.box (.test θ) ψ ∈ S → θ ∈ S)
    (φ : Formula Atom Label) (hφ : φ ∈ S) :
    (fischerLadnerClosure.fl φ : Set (Formula Atom Label)) ⊆ S := by
  intro χ hχ
  match φ with
  | .atom a =>
    simp only [fischerLadnerClosure.fl, Finset.coe_singleton, Set.mem_singleton_iff] at hχ
    exact hχ ▸ hφ
  | .bot =>
    simp only [fischerLadnerClosure.fl, Finset.coe_singleton, Set.mem_singleton_iff] at hχ
    exact hχ ▸ hφ
  | .imp φ₁ φ₂ =>
    simp only [fischerLadnerClosure.fl, Finset.mem_coe, Finset.mem_union,
      Finset.mem_singleton] at hχ
    obtain ⟨h₁, h₂⟩ := himp φ₁ φ₂ hφ
    rcases hχ with (rfl | hχ) | hχ
    · exact hφ
    · exact fl_subset_of_closed himp hbox hchoice hseq hstar htest φ₁ h₁ hχ
    · exact fl_subset_of_closed himp hbox hchoice hseq hstar htest φ₂ h₂ hχ
  | .box α ψ =>
    simp only [fischerLadnerClosure.fl, Finset.mem_coe, Finset.mem_union] at hχ
    rcases hχ with hχ | hχ
    · exact b_subset_of_closed himp hbox hchoice hseq hstar htest α ψ hφ hχ
    · exact fl_subset_of_closed himp hbox hchoice hseq hstar htest ψ (hbox α ψ hφ) hχ

private theorem b_subset_of_closed {S : Set (Formula Atom Label)}
    (himp : ∀ θ ψ, Formula.imp θ ψ ∈ S → θ ∈ S ∧ ψ ∈ S)
    (hbox : ∀ α ψ, Formula.box α ψ ∈ S → ψ ∈ S)
    (hchoice : ∀ α β ψ, Formula.box (.choice α β) ψ ∈ S →
      Formula.box α ψ ∈ S ∧ Formula.box β ψ ∈ S)
    (hseq : ∀ α β ψ, Formula.box (.seq α β) ψ ∈ S → Formula.box α (.box β ψ) ∈ S)
    (hstar : ∀ α ψ, Formula.box (.star α) ψ ∈ S → Formula.box α (.box (.star α) ψ) ∈ S)
    (htest : ∀ θ ψ, Formula.box (.test θ) ψ ∈ S → θ ∈ S)
    (α : Program Atom Label) (ψ : Formula Atom Label) (hαψ : Formula.box α ψ ∈ S) :
    (fischerLadnerClosure.b α ψ : Set (Formula Atom Label)) ⊆ S := by
  intro χ hχ
  match α with
  | .atomic a =>
    simp only [fischerLadnerClosure.b, Finset.coe_singleton, Set.mem_singleton_iff] at hχ
    exact hχ ▸ hαψ
  | .choice β γ =>
    simp only [fischerLadnerClosure.b, Finset.mem_coe, Finset.mem_union,
      Finset.mem_singleton] at hχ
    obtain ⟨hβ, hγ⟩ := hchoice β γ ψ hαψ
    rcases hχ with (rfl | hχ) | hχ
    · exact hαψ
    · exact b_subset_of_closed himp hbox hchoice hseq hstar htest β ψ hβ hχ
    · exact b_subset_of_closed himp hbox hchoice hseq hstar htest γ ψ hγ hχ
  | .seq β γ =>
    simp only [fischerLadnerClosure.b, Finset.mem_coe, Finset.mem_union,
      Finset.mem_singleton] at hχ
    have hβγ := hseq β γ ψ hαψ
    rcases hχ with (rfl | hχ) | hχ
    · exact hαψ
    · exact b_subset_of_closed himp hbox hchoice hseq hstar htest β (.box γ ψ) hβγ hχ
    · exact b_subset_of_closed himp hbox hchoice hseq hstar htest γ ψ (hbox β (.box γ ψ) hβγ) hχ
  | .star β =>
    simp only [fischerLadnerClosure.b, Finset.mem_coe, Finset.mem_union,
      Finset.mem_singleton] at hχ
    rcases hχ with rfl | hχ
    · exact hαψ
    · exact b_subset_of_closed himp hbox hchoice hseq hstar htest
        β (.box (.star β) ψ) (hstar β ψ hαψ) hχ
  | .test θ =>
    simp only [fischerLadnerClosure.b, Finset.mem_coe, Finset.mem_union,
      Finset.mem_singleton] at hχ
    rcases hχ with rfl | hχ
    · exact hαψ
    · exact fl_subset_of_closed himp hbox hchoice hseq hstar htest θ (htest θ ψ hαψ) hχ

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
  · simpa only [fischerLadnerClosure, Finset.mem_coe] using fl_closed φ
  · rintro S ⟨hφ, himp, hbox, hchoice, hseq, hstar, htest⟩
    exact fl_subset_of_closed himp hbox hchoice hseq hstar htest φ hφ

end FischerLadnerClosureRules

end PDL
end Cslib
