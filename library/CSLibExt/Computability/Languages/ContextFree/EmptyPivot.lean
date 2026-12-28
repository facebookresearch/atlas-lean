/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Data.Finset.Union

/-! # Eliminating one selected empty production -/

@[expose] public section

namespace EmptyPivot

open Cslib.Language

/-- **Variants obtained by omitting occurrences of one chosen symbol.**
From a finite list retain or omit each appearance of $a$, leaving all other entries untouched
and in order. The output is a set: different choices can yield the same list. The original
list is always included, and the empty result is possible if every entry equals $a$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 3.4.2, Step 2(b–d), p. 105, lists the omission choices for
one, two, or more occurrences of the variable with the selected empty production. Here the
operation on its own works for any decidable symbol type. -/
def variants {α : Type*} [DecidableEq α] (a : α) : List α → Finset (List α)
  | [] => {[]}
  | c :: u => ((variants a u).image (c :: ·)) ∪ (if c = a then variants a u else ∅)

private theorem keep {α} [DecidableEq α] (a c : α) {u v} (hv : v ∈ variants a u) :
    c::v ∈ variants a (c::u) := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)

private theorem omitHead {α} [DecidableEq α] (a : α) {u v} (hv : v ∈ variants a u) :
    v ∈ variants a (a::u) := by
  apply Finset.mem_union_right
  simpa using hv

variable {T : Type*} (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT]

/-- **Grammar after deleting one empty production.**
For the chosen variable $A$, expand each right-hand side into the variants obtained by omitting
any subset of its $A$ occurrences. Keep their original left sides, except that $A\to\varepsilon$
is suppressed even if a deletion would generate it again. Other empty productions survive, and
new ones for other variables can be introduced. Neither the start symbol nor the variable type
changes.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, proof Step 2, p. 105, processes empty productions individually.
This is the first step with a chosen rule and no history of previous removals, not the whole
iteration or a simultaneous deletion of all nullable symbols. -/
abbrev eliminate (A : g.NT) : ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := (g.rules.biUnion fun r => (variants (.nonterminal A) r.output).image
    (fun s => (⟨r.input,s⟩ : ContextFreeRule T g.NT))).erase ⟨A, []⟩

private theorem insertRule (A : g.NT) {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    {s} (hs : s ∈ variants (.nonterminal A) r.output) (h : r.input ≠ A ∨ s ≠ []) :
    (⟨r.input,s⟩ : ContextFreeRule T g.NT) ∈ (eliminate g A).rules := by
  apply Finset.mem_erase.mpr
  refine ⟨fun he => h.elim (fun hn => hn (congrArg ContextFreeRule.input he))
    (fun hn => hn (congrArg ContextFreeRule.output he)),?_⟩
  exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨s,hs,rfl⟩⟩

omit [DecidableEq T] in
private theorem nil_word {G : ContextFreeGrammar T} {w} (h : Yields G [] w) : w = [] := by
  cases h; rfl

private theorem compress (A : g.NT) {u w} (h : Yields g u w) :
    ∃ v ∈ variants (.nonterminal A) u, Yields (eliminate g A) v w := by
  induction h with
  | nil => exact ⟨[],Finset.mem_singleton_self _,.nil⟩
  | terminal a _ ih =>
    obtain ⟨v,hv,hy⟩ := ih
    exact ⟨_,keep _ _ hv,.terminal a hy⟩
  | @nonterminal r hr _ w₁ _ _ _ ih ir =>
    obtain ⟨v,hv,hy⟩ := ih
    obtain ⟨tail,ht,hty⟩ := ir
    by_cases h : r.input ≠ A ∨ v ≠ []
    · exact ⟨_,keep _ _ ht,.nonterminal (g := eliminate g A) (insertRule g A hr hv h) hy hty⟩
    · push Not at h
      obtain ⟨he,rfl⟩ := h
      have hw := nil_word (G := eliminate g A) hy
      subst w₁
      exact ⟨tail,by rw [he]; exact omitHead _ ht,hty⟩

private theorem restore (A : g.NT) (ha : (⟨A, []⟩ : ContextFreeRule T g.NT) ∈ g.rules)
    {u v : List (Symbol T g.NT)} {w} (hd : v ∈ variants (.nonterminal A) u)
    (hy : Yields g v w) : Yields g u w := by
  induction u generalizing v w with
  | nil => obtain rfl := Finset.mem_singleton.mp hd; exact hy
  | cons c u ih =>
    rcases Finset.mem_union.mp hd with hi | ho
    · obtain ⟨v',hv,rfl⟩ := Finset.mem_image.mp hi
      cases hy with
      | terminal a htail => exact .terminal _ (ih hv htail)
      | nonterminal hr hout htail => exact .nonterminal hr hout (ih hv htail)
    · split at ho
      · rename_i h; subst c
        exact Yields.nonterminal ha Yields.nil (ih ho hy)
      · contradiction

private theorem expand (A : g.NT) (ha : (⟨A, []⟩ : ContextFreeRule T g.NT) ∈ g.rules)
    {u w} (h : Yields (eliminate g A) u w) : Yields g u w := by
  refine Yields.rec (g := eliminate g A) (motive := fun s w _ => Yields g s w)
    .nil (fun a _ _ _ ih => .terminal a ih) ?_ h
  intro r hr _ _ _ _ _ ih ir
  obtain ⟨s,hs,hm⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hr).2
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
  exact .nonterminal hs (restore g A ha hv ih) ir

/-- **Exact terminal yields after one empty-rule elimination.**
Suppose $A\to\varepsilon$ occurs in the input grammar. An old sentential form derives $w$
exactly when some variant of that form derives $w$ after the elimination. In particular,
if $A$ is not the start variable, the generated language is unchanged, including the empty
word. The variants are essential for arbitrary forms: the lone $A$ can lose its empty yield.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 3.4.2, Step 2(a–d), p. 105, shortens derivations by omitting
the chosen variable and preserves the start language. The arbitrary-form equivalence isolates
one such pivot; no acyclicity or condition on other nullable variables is assumed. -/
theorem preserves (A : g.NT) (ha : (⟨A, []⟩ : ContextFreeRule T g.NT) ∈ g.rules) :
    (∀ (u : List (Symbol T g.NT)) (w : List T), g.Derives u (w.map Symbol.terminal) ↔
      ∃ v ∈ variants (.nonterminal A) u, (eliminate g A).Derives v (w.map Symbol.terminal)) ∧
    (A ≠ g.initial → (eliminate g A).language = g.language) := by
  have forms (u : List (Symbol T g.NT)) (w : List T) : Yields g u w ↔
      ∃ v ∈ variants (.nonterminal A) u, Yields (eliminate g A) v w :=
    ⟨compress g A,fun ⟨v,hv,h⟩ => restore g A ha hv (expand g A ha h)⟩
  constructor
  · intro u w; simpa only [← yields_iff_derives] using forms u w
  · intro hA
    ext w
    rw [mem_language_iff_yields,mem_language_iff_yields,forms]
    have hv : variants (Symbol.nonterminal (T := T) A) [.nonterminal g.initial] =
        {[.nonterminal g.initial]} := by simp [variants,Ne.symm hA]
    rw [hv]; simp

end EmptyPivot
