/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields

/-! # Inlining one unit production in a finite context-free grammar -/

@[expose] public section

namespace UnitBypass

open Cslib.Language

variable {T : Type*} (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT]

/-- **Bypass a single unit production by copying its target's exits.**
Given an existing rule $A\to B$, keep the old productions except this rule and copy the current
right-hand sides of $B$ to $A$. Discard any copy of the just-deleted rule, even when the target
has a self-loop. Variables and start symbol are unchanged. This operation is one elimination
step with no previously deleted rules, not the simultaneous unit-closure construction.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 3.4.2, Step 3, p. 106, removes a chosen unit rule and forwards
the target's current productions, skipping previously eliminated unit rules. Here we formalize
the first such step; it can also be used on grammars containing empty productions. -/
abbrev bypass (A B : g.NT) : ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := (g.rules ∪ (g.rules.filter fun r => r.input = B).image
    (fun r => (⟨A,r.output⟩ : ContextFreeRule T g.NT))).erase ⟨A, [.nonterminal B]⟩

/-- **Exact rule inventory after a unit bypass.**
A rule belongs to the new grammar exactly if it is not the removed rule and was either already
present or has left side $A$ and a right side available from $B$ in the old grammar. Repeated
copies do not create new productions, and unrelated unit rules need not disappear.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, proof Step 3, p. 106, specifies the removal and the one-hop
forwarding policy. This describes the resulting finite set for one step starting with no history. -/
theorem inventory (A B : g.NT) (r : ContextFreeRule T g.NT) :
    r ∈ (bypass g A B).rules ↔ r ≠ ⟨A, [.nonterminal B]⟩ ∧
      (r ∈ g.rules ∨ r.input = A ∧ (⟨B,r.output⟩ : ContextFreeRule T g.NT) ∈ g.rules) := by
  change r ∈ Finset.erase _ _ ↔ _
  simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨hne,hr | ⟨s,⟨hs,hB⟩,rfl⟩⟩
    · exact ⟨hne,Or.inl hr⟩
    · exact ⟨hne,Or.inr ⟨rfl,by simpa [← hB] using hs⟩⟩
  · rintro ⟨hne,hr | ⟨ha,hb⟩⟩
    · exact ⟨hne,Or.inl hr⟩
    · exact ⟨hne,Or.inr ⟨⟨B,r.output⟩,⟨hb,rfl⟩,ContextFreeRule.ext ha.symm rfl⟩⟩

private def Rel (A B : g.NT) (s t : Symbol T g.NT) :=
  t = s ∨ s = .nonterminal B ∧ t = .nonterminal A

omit [DecidableEq T] [DecidableEq g.NT] in
private theorem same (A B : g.NT) (u : List (Symbol T g.NT)) : List.Forall₂ (Rel g A B) u u := by
  induction u with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (Or.inl rfl) ih

private theorem forward (A B : g.NT) {s : List (Symbol T g.NT)} {w} (h : Yields g s w) :
    ∀ {s'}, List.Forall₂ (Rel g A B) s s' → Yields (bypass g A B) s' w := by
  induction h with
  | nil => intro _ h; cases h; exact .nil
  | terminal a _ ih =>
    intro _ hh
    cases hh with
    | cons he hu =>
      rcases he with rfl | ⟨hen,_⟩
      · exact .terminal _ (ih hu)
      · contradiction
  | @nonterminal r hr u w₁ w₂ _ _ ih ir =>
    intro _ hh
    cases hh with
    | @cons _ t _ tail he htl =>
      obtain ⟨X,rfl,hX⟩ : ∃ X, t = .nonterminal X ∧ (X = r.input ∨ r.input = B ∧ X = A) := by
        rcases he with rfl | ⟨hB,rfl⟩
        · exact ⟨_,rfl,Or.inl rfl⟩
        · exact ⟨_,rfl,Or.inr ⟨Symbol.nonterminal.inj hB,rfl⟩⟩
      have hsub : Yields (bypass g A B) [.nonterminal X] w₁ := by
        by_cases hd : (⟨X,r.output⟩ : ContextFreeRule T g.NT) = ⟨A, [.nonterminal B]⟩
        · have hA : X = A := congrArg ContextFreeRule.input hd
          have hout : r.output = [.nonterminal B] := congrArg ContextFreeRule.output hd
          apply ih
          rw [hout,hA]
          exact .cons (Or.inr ⟨rfl,rfl⟩) .nil
        · apply yields_of_rule (g := bypass g A B) (r := ⟨X,r.output⟩)
            ((inventory g A B _).mpr ⟨hd,?_⟩)
          · exact ih (same g A B _)
          · rcases hX with rfl | ⟨hb,rfl⟩
            · exact Or.inl hr
            · exact Or.inr ⟨rfl,by simpa [← hb] using hr⟩
      exact hsub.append (ir htl)

private theorem backward (A B : g.NT)
    (hu : (⟨A, [.nonterminal B]⟩ : ContextFreeRule T g.NT) ∈ g.rules)
    {s : List (Symbol T g.NT)} {w} (h : Yields (bypass g A B) s w) : Yields g s w := by
  refine Yields.rec (g := bypass g A B) (motive := fun s w _ => Yields g s w)
    .nil (fun a _ _ _ ih => .terminal a ih) ?_ h
  · intro r hr u w₁ w₂ _ _ ih ir
    rcases ((inventory g A B _).mp hr).2 with h | ⟨hA,hB⟩
    · exact .nonterminal h ih ir
    · have hb := yields_of_rule hB ih
      have ha := yields_of_rule hu hb
      rw [← hA] at ha
      exact ha.append ir

/-- **One unit bypass preserves every sentential form's terminal language.**
If $A\to B$ is a production in the original grammar, a sentential form yields the same
terminal words before and after bypassing that rule. This is not equality of intermediate
rewrite relations: a forwarded rule can perform two old steps at once. Cycles, $A=B$, and
empty right-hand sides are allowed. Consequently the designated start languages agree.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, proof Step 3, p. 106, replaces a unit step followed by a
target expansion with a direct production, preserving the generated language. Here the first
bypass is checked from every sentential form without requiring the earlier normalization steps. -/
theorem preserves (A B : g.NT) (hu : (⟨A, [.nonterminal B]⟩ : ContextFreeRule T g.NT) ∈ g.rules) :
    (∀ (s : List (Symbol T g.NT)) (w : List T),
      (bypass g A B).Derives s (w.map Symbol.terminal) ↔ g.Derives s (w.map Symbol.terminal)) ∧
    (bypass g A B).language = g.language := by
  have h (s : List (Symbol T g.NT)) (w : List T) : Yields (bypass g A B) s w ↔ Yields g s w :=
    ⟨backward g A B hu,fun H => forward g A B H (same g A B s)⟩
  refine ⟨fun s w => (yields_iff_derives.symm.trans (h s w)).trans yields_iff_derives,?_⟩
  ext w
  rw [mem_language_iff_yields,mem_language_iff_yields]
  exact h _ _

end UnitBypass
