/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.ChomskyNormalForm
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Semantics.LTS.Basic

/-! # Production counts in completed Chomsky-normal-form derivations -/

@[expose] public section

namespace Cslib.Language

variable {T N : Type*} {g : ContextFreeGrammar T}

/-- **Production-labelled derivations.** For a context-free grammar $g$ over any terminal
alphabet, the states are sentential forms. Each transition is labelled by a rule of $g$ and
rewrites one occurrence of its input nonterminal to its output. There is no restriction on
which occurrence is chosen. Finite paths record the applied rules in chronological order.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, §5.8 (Chomsky
normal form), p. 15 (PDF p. 96),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The text counts nodes in CNF parse trees and deduces a nonempty-word derivation length. This
production-labelled transition system for arbitrary CFGs is defined here. -/
def productionLTS (g : ContextFreeGrammar T) :
    LTS (List (Symbol T g.NT)) (ContextFreeRule T g.NT) :=
  ⟨fun u r v => r ∈ g.rules ∧ r.Rewrites u v⟩

/-- **Exact step counts and rule traces agree.** In any context-free grammar over an arbitrary
terminal alphabet, a derivation between two sentential forms takes exactly $k$ production steps
precisely when some trace between those forms contains $k$ rules. Empty rules are allowed.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, §5.8 (Chomsky
normal form), p. 15 (PDF p. 96),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source discusses production counts for CNF, not labelled paths for arbitrary CFGs. The
equivalence between exact steps and traces is proved here. -/
theorem produces_in_steps_iff_trace {u v : List (Symbol T g.NT)} {k : ℕ} :
    Relation.RelatesInSteps g.Produces u v k ↔ ∃ rs, (productionLTS g).MTr u rs v ∧
      rs.length = k := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], .refl, rfl⟩
    | tail _ _ _ _ h ih =>
      obtain ⟨rs, path, rfl⟩ := ih
      obtain ⟨r, hr, hs⟩ := h
      exact ⟨rs ++ [r], path.stepR _ ⟨hr, hs⟩, by simp⟩
  · rintro ⟨rs, h, rfl⟩
    induction h with
    | refl => exact .refl _
    | stepL h _ ih => exact ih.head _ _ _ _ ⟨_, h⟩

private theorem singleton_step {r : ContextFreeRule T N} {A v}
    (h : r.Rewrites [.nonterminal A] v) : r.input = A ∧ v = r.output := by
  obtain ⟨p, q, hp, hv⟩ := h.exists_parts
  have hl := congrArg List.length hp
  simp only [List.length_cons, List.length_nil, List.length_append] at hl
  obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
  obtain rfl : q = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨by simpa using hp.symm, by simpa using hv⟩

private theorem from_empty {rs v} (h : (productionLTS g).MTr [] rs v) : rs = [] ∧ v = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | stepL hs _ => exact (List.not_mem_nil hs.2.nonterminal_input_mem).elim

private theorem no_erase_after (hg : IsChomskyNormalForm g)
    (safe : ∀ r ∈ g.rules, Symbol.nonterminal g.initial ∉ r.output) {u rs v}
    (h : (productionLTS g).MTr u rs v) (hu : Symbol.nonterminal g.initial ∉ u) :
    ∀ r ∈ rs, r.output ≠ [] := by
  induction h with
  | refl => simp
  | @stepL u r u' rs v hs _ ih =>
    obtain ⟨hr, hw⟩ := hs
    intro s hm
    rcases List.mem_cons.mp hm with rfl | ht
    · intro hempty
      rcases hg.1 _ hr with ⟨B, C, hc⟩ | ⟨a, ha⟩ | ⟨-, hS⟩
      · simp [hc] at hempty
      · simp [ha] at hempty
      · exact hu (hS ▸ hw.nonterminal_input_mem)
    · apply ih _ s ht
      obtain ⟨p, q, rfl, rfl⟩ := hw.exists_parts
      simp only [List.mem_append, not_or] at hu ⊢
      exact ⟨⟨hu.1.1, safe r hr⟩, hu.2⟩

private theorem rule_of_trace {u rs v} (h : (productionLTS g).MTr u rs v) {r} (hr : r ∈ rs) :
    r ∈ g.rules := by
  induction h with
  | refl => simp at hr
  | stepL hs _ ih =>
    rcases List.mem_cons.mp hr with rfl | ht
    · exact hs.1
    · exact ih ht

private theorem trace_cases (hg : IsChomskyNormalForm g) {rs v}
    (h : (productionLTS g).MTr [.nonterminal g.initial] rs v) :
    (∀ r ∈ rs, r.output ≠ []) ∨ (rs = [⟨g.initial, []⟩] ∧ v = []) := by
  cases h with
  | refl => simp
  | stepL hs tail =>
    rename_i r u rs
    obtain ⟨hr, hw⟩ := hs
    obtain ⟨hi, rfl⟩ := singleton_step hw
    by_cases he : r.output = []
    · have ⟨ht, hv⟩ := from_empty (he ▸ tail)
      have hrule : r = ⟨g.initial, []⟩ := ContextFreeRule.ext hi he
      exact Or.inr ⟨by rw [ht, hrule], hv⟩
    · left
      intro s hm
      rcases List.mem_cons.mp hm with rfl | ht
      · exact he
      · rcases hg.2 with safe | noEmpty
        · exact no_erase_after hg safe tail (safe r hr) s ht
        · exact noEmpty s (rule_of_trace tail ht)

private def terminalBit : Symbol T N → Bool
  | .terminal _ => true
  | .nonterminal _ => false

private theorem count_terminal_word (w : List T) :
    (w.map (Symbol.terminal (N := N))).countP terminalBit = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [terminalBit, ih, List.countP_cons]

private theorem tally (hg : IsChomskyNormalForm g) {u rs v} (h : (productionLTS g).MTr u rs v)
    (hpos : ∀ r ∈ rs, r.output ≠ []) :
    u.countP terminalBit + rs.countP (fun r => r.output.length == 1) = v.countP terminalBit ∧
    u.length + rs.countP (fun r => r.output.length == 2) = v.length ∧
    rs.length = rs.countP (fun r => r.output.length == 1) +
      rs.countP (fun r => r.output.length == 2) := by
  induction h with
  | refl => simp
  | @stepL u r u' rs v hs _ ih =>
    obtain ⟨hr, hw⟩ := hs
    obtain ⟨ht, hl, hk⟩ := ih (fun s hm => hpos s (List.mem_cons_of_mem _ hm))
    obtain ⟨p, q, rfl, rfl⟩ := hw.exists_parts
    rcases hg.1 r hr with ⟨B, C, he⟩ | ⟨a, he⟩ | ⟨he, -⟩
    · simp [he, terminalBit, List.countP_append] at ht hl ⊢
      omega
    · simp [he, terminalBit, List.countP_append, List.countP_cons] at ht hl ⊢
      omega
    · exact (hpos r List.mem_cons_self he).elim

/-- **Counts of the productions in every completed nonempty derivation.** Let a grammar over
any terminal alphabet be in Chomsky normal form: every output is a nonterminal pair, one
terminal, or the empty word from the start symbol $S$ only; if an empty production exists,
$S$ occurs in no output. For any rule trace from $S$ to a terminal word of positive length $n$,
let $t,b,k$ count its one-symbol outputs, two-symbol outputs, and all steps respectively.
Then $t=n$, $b+1=n$, and $k+1=2n$. There are no empty outputs in the trace.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, §5.8 (Chomsky
normal form), p. 15 (PDF p. 96),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source counts $2n-1$ nonterminal nodes in each parse tree for $n>0$ and deduces an
exact-length derivation. The separate rule counts for every labelled derivation are proved here;
the formalism requires the start to be absent from outputs only when an empty rule exists. -/
theorem IsChomskyNormalForm.trace_counts (hg : IsChomskyNormalForm g) {w : List T} (hw : w ≠ [])
    {rs} (h : (productionLTS g).MTr [.nonterminal g.initial] rs (w.map Symbol.terminal)) :
    rs.countP (fun r => r.output.length == 1) = w.length ∧
    rs.countP (fun r => r.output.length == 2) + 1 = w.length ∧
    rs.length + 1 = 2 * w.length ∧ ∀ r ∈ rs, r.output ≠ [] := by
  rcases trace_cases hg h with hpos | ⟨-, hempty⟩
  · obtain ⟨ht, hb, hk⟩ := tally hg h hpos
    simp only [count_terminal_word, List.length_map, List.length_cons, List.length_nil] at ht hb
    change 0 + _ = _ at ht
    exact ⟨by omega, by omega, by omega, hpos⟩
  · exact (hw (List.map_eq_nil_iff.mp hempty)).elim

/-- **The empty-word trace consists solely of the start's empty production.** Over any terminal
alphabet assume each rule has two nonterminal children or emits one terminal, except that
$S\to\varepsilon$ is allowed for the initial symbol $S$ if $S$ is absent from all outputs.
A trace from $S$ to the empty word exists with a given rule list exactly when that list is
$[S\to\varepsilon]$ and the indicated production belongs to the grammar.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, §5.8 (Chomsky
normal form), p. 15 (PDF p. 96),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source permits only the start to emit the empty word and forbids the start on right-hand
sides. The exact singleton trace characterization under the stated conditional restriction is
proved here. -/
theorem IsChomskyNormalForm.empty_trace_iff (hg : IsChomskyNormalForm g) {rs} :
    (productionLTS g).MTr [.nonterminal g.initial] rs [] ↔
      rs = [⟨g.initial, []⟩] ∧ ⟨g.initial, []⟩ ∈ g.rules := by
  constructor
  · intro h
    rcases trace_cases hg h with hpos | ⟨rfl, -⟩
    · have hlen := (tally hg h hpos).2.1
      simp at hlen
    · exact ⟨rfl, ((LTS.MTr.single_invert _ _ _ _ h).1)⟩
  · rintro ⟨rfl, hr⟩
    exact LTS.MTr.single _ ⟨hr, ContextFreeRule.Rewrites.input_output⟩

/-- **Membership at an exact clock value.** Consider a grammar over any terminal alphabet with
binary nonterminal productions, unary terminal productions, and optionally $S\to\varepsilon$
for its start symbol $S$; the empty rule requires $S$ to be absent from every right-hand side.
For $w\ne\varepsilon$ and $k\in\mathbb N$, a derivation in exactly $k$ unrestricted steps
from $S$ to $w$ exists if and only if $w$ belongs to the language and $k+1=2|w|$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, §5.8 (Chomsky
normal form), p. 15 (PDF p. 96),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The text deduces the existence of a derivation of length $2n-1$ from the CNF parse-tree count
for nonempty words. The equivalence for every proposed clock and unrestricted rewrite order is
proved here. -/
theorem IsChomskyNormalForm.derives_in_steps_iff (hg : IsChomskyNormalForm g) {w : List T}
    (hw : w ≠ []) {k : ℕ} :
    Relation.RelatesInSteps g.Produces [.nonterminal g.initial] (w.map Symbol.terminal) k ↔
      w ∈ g.language ∧ k + 1 = 2 * w.length := by
  constructor
  · intro h
    obtain ⟨rs, ht, rfl⟩ := produces_in_steps_iff_trace.mp h
    exact ⟨h.reflTransGen, (hg.trace_counts hw ht).2.2.1⟩
  · rintro ⟨hgen, hk⟩
    obtain ⟨j, hj⟩ := ((g.mem_language_iff w).mp hgen).relatesInSteps
    obtain ⟨rs, ht, he⟩ := produces_in_steps_iff_trace.mp hj
    have := (hg.trace_counts hw ht).2.2.1
    obtain rfl : k = j := by omega
    exact hj

/-- **Exact clock for the empty word.** Consider any context-free grammar over an arbitrary
terminal alphabet. Its productions expand a nonterminal to a nonterminal pair or a single
terminal, except that the start symbol $S$ may emit $\varepsilon$ if it occurs in no output.
There is a $k$-step derivation of $\varepsilon$ from $S$ exactly when $S\to\varepsilon$ is
a production and $k=1$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, §5.8 (Chomsky
normal form), p. 15 (PDF p. 96),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source specifies the start-symbol exception to CNF; its $2n-1$ count concerns nonempty
words. The exact one-step equivalence for the empty word is proved here. -/
theorem IsChomskyNormalForm.empty_in_steps_iff (hg : IsChomskyNormalForm g) {k : ℕ} :
    Relation.RelatesInSteps g.Produces [.nonterminal g.initial] [] k ↔
      ⟨g.initial, []⟩ ∈ g.rules ∧ k = 1 := by
  rw [produces_in_steps_iff_trace]
  constructor
  · rintro ⟨rs, h, rfl⟩
    obtain ⟨rfl, hr⟩ := hg.empty_trace_iff.mp h
    exact ⟨hr, rfl⟩
  · rintro ⟨hr, rfl⟩
    exact ⟨_, hg.empty_trace_iff.mpr ⟨rfl, hr⟩, rfl⟩

end Cslib.Language
