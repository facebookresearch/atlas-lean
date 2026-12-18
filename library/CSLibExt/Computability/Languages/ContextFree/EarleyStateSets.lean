/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Earley
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card

/-!
# State sets and completer steps of the Earley recognizer

For a grammar `g` and an input word `w`, the state set `S_i` of the Earley recognizer is the set
of chart items whose input before the origin and recognized input have total length `i`
(`earleyStateSet`). A completer step of `S_i` pairs an item of the chart with a completed item of
`S_i` whose origin is where the first item ends and whose left-hand side is the nonterminal after
the first item's dot (`earleyCompleterSteps`); the completer then adds the item
`EarleyItem.completeWith`, which lies in `S_i` (`completeWith_mem_earleyStateSet`).

Every chart item reads a prefix of the input (`prefix_of_earleyChart`), so an item of `S_i` is
determined by its production, its dot and its origin (`eq_of_mem_earleyStateSet`). Counting these
gives, for every grammar, with or without empty productions, bounds of the kind that Grune and
Jacobs state for the Earley parser without empty productions (*Parsing Techniques: A Practical
Guide*, 1990, Section 7.2.1.3: at most `I * (p + 1)` items in each of the sets `itemset_p` and
`completed_p`, and work of order `p ^ 2` per set). With `I` the number of dotted
productions of `g` (`∑ r ∈ g.rules, (r.output.length + 1)`), the set `S_i` has at most
`I * (i + 1)` items (`encard_earleyStateSet_le`), every Earley item is the completed item of at
most `I * (i + 1)` completer steps of `S_i` (`encard_setOf_mem_earleyCompleterSteps_le`), and `S_i`
has at most `I * |g.rules| * (i + 1) ^ 2` completer steps (`encard_earleyCompleterSteps_le`).

`SeparatesTerminals` is the condition on a coding of letters by natural numbers under which a
machine that reads the codes can tell the terminals of the grammar apart from all other letters.

## Main definitions

* `Cslib.Language.earleyStateSet`: the state set `S_i`.
* `Cslib.Language.EarleyItem.completeWith`: the item that the completer adds.
* `Cslib.Language.earleyCompleterSteps`: the completer steps of `S_i`.
* `Cslib.Language.SeparatesTerminals`: a coding of letters that separates the terminals.

## Main results

* `Cslib.Language.prefix_of_earleyChart`: a chart item reads a prefix of the input.
* `Cslib.Language.completeWith_mem_earleyStateSet`: a completer step of `S_i` adds an item of
  `S_i`.
* `Cslib.Language.encard_earleyStateSet_le`: `S_i` has at most `I * (i + 1)` items.
* `Cslib.Language.encard_setOf_mem_earleyCompleterSteps_le`: an Earley item is the completed
  item of at most `I * (i + 1)` completer steps of `S_i`.
* `Cslib.Language.encard_earleyCompleterSteps_le`: `S_i` has at most `I * |g.rules| * (i + 1) ^ 2`
  completer steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Language

variable {T : Type*} {g : ContextFreeGrammar T}

/-- **Earley state set.** Let $g$ be a context-free grammar, $w$ an input word and
$i \in \mathbb{N}$. An Earley item $s$ consists of a production $A \to \alpha$, a dot position in
$\alpha$, the input $u_s$ before its origin and the input $v_s$ that the part of $\alpha$ before
the dot recognizes; its origin is $|u_s|$. The state set $S_i$ of the Earley recognizer of $g$ on
$w$ is the set of items $s$ of the Earley chart of $g$ for $w$ whose input before the origin and
recognized input have total length $i$: $|u_s| + |v_s| = i$.

Source: D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis Horwood,
Chichester, 1990, Sections 7.2.1 and 7.2.1.1, pp. 151–152, for the parser without empty
productions: for $i \ge 1$, the set $S_i$ is the union of the sets $\mathit{completed}_i$,
$\mathit{active}_i$ and $\mathit{predicted}_i$ built after the $i$-th input symbol, and $S_0$ is
$\mathit{itemset}_0$; an item with origin $f$ ($|u_s| = f$) is written there with the marker
$@(f + 1)$. Section 7.2.4, pp. 157–159, extends the parser to empty productions. The
authors' posting is at <https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. -/
def earleyStateSet (g : ContextFreeGrammar T) (w : List T) (i : ℕ) :
    Set (EarleyItem T g.NT) :=
  {s | EarleyChartItem g w s ∧ s.pre.length + s.consumed.length = i}

/-- **Item added by the completer.** For Earley items $s$ and $s'$, the item that the completer
adds from $s$ and $s'$ has the production of $s$, the dot of $s$ plus one, the input before the
origin of $s$, and as recognized input the recognized input of $s$ followed by that of $s'$.

Source: D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis Horwood,
Chichester, 1990, Section 7.2.1.1, p. 152 (the Completer); the authors' posting at
<https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. -/
def EarleyItem.completeWith {N : Type*} (s s' : EarleyItem T N) : EarleyItem T N :=
  ⟨s.rule, s.dot + 1, s.pre, s.consumed ++ s'.consumed⟩

/-- **Completer steps of an Earley state set.** Let $g$ be a context-free grammar, $w$ an input
word and $i \in \mathbb{N}$. A completer step of the state set $S_i$ of the Earley recognizer of
$g$ on $w$ is a pair $(s, s')$ of Earley items such that: $s$ is an item of the Earley chart of
$g$ for $w$; $s'$ lies in $S_i$ and is completed, its dot being at the end of its production
$A \to \alpha$; the input before the origin of $s$ followed by the input recognized by $s$ is the
input before the origin of $s'$; and the symbol right after the dot of $s$ is the nonterminal $A$.

Source: D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis Horwood,
Chichester, 1990, Section 7.2.1.1, p. 152 (the Completer); the authors' posting at
<https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. -/
def earleyCompleterSteps (g : ContextFreeGrammar T) (w : List T) (i : ℕ) :
    Set (EarleyItem T g.NT × EarleyItem T g.NT) :=
  {p | EarleyChartItem g w p.1 ∧ p.2 ∈ earleyStateSet g w i ∧
    p.2.dot = p.2.rule.output.length ∧ p.1.pre ++ p.1.consumed = p.2.pre ∧
    p.1.rule.output[p.1.dot]? = some (Symbol.nonterminal p.2.rule.input)}

/-- **Coding that separates the terminals of a grammar.** A coding $e : T \to \mathbb{N}$ of
letters by natural numbers separates the terminals of a context-free grammar $g$ when every
terminal $a$ that occurs in the right-hand side of a production of $g$ shares its code with no
other letter: for every letter $b$, $e(b) = e(a)$ implies $b = a$.

Source: derived here. -/
def SeparatesTerminals (g : ContextFreeGrammar T) (e : T → ℕ) : Prop :=
  ∀ r ∈ g.rules, ∀ a b : T, Symbol.terminal a ∈ r.output → e b = e a → b = a

/-- **Injective codings separate the terminals.** Every injective coding $e : T \to \mathbb{N}$ of
letters separates the terminals of every context-free grammar over $T$.

Source: derived here. -/
theorem separatesTerminals_of_injective {e : T → ℕ} (he : Function.Injective e) :
    SeparatesTerminals g e :=
  fun _ _ _ _ _ hab ↦ he hab

/-- **Chart items use productions of the grammar.** Every item of the Earley chart of a
context-free grammar $g$ for an input word has a production of $g$.

Source: derived here. -/
theorem rule_mem_of_earleyChart {w : List T} {r : ContextFreeRule T g.NT} {k : ℕ}
    {pre consumed : List T} (h : EarleyChart g w r k pre consumed) : r ∈ g.rules := by
  induction h with
  | init hr _ => exact hr
  | predict _ _ hr' _ _ => exact hr'
  | scan _ _ _ ih => exact ih
  | complete _ _ _ _ _ ih _ => exact ih

/-- **Chart items read a prefix of the input.** Let $g$ be a context-free grammar and $w$ an input
word. For every item of the Earley chart of $g$ for $w$, the input before its origin followed by
its recognized input is a prefix of $w$.

Source: derived here. -/
theorem prefix_of_earleyChart {w : List T} {r : ContextFreeRule T g.NT} {k : ℕ}
    {pre consumed : List T} (h : EarleyChart g w r k pre consumed) : pre ++ consumed <+: w := by
  induction h with
  | init _ _ => simp
  | predict _ _ _ _ ih => simpa using ih
  | @scan _ _ pre consumed _ a _ rest hw _ => exact ⟨rest, by rw [hw]; simp⟩
  | complete _ _ _ _ _ _ ihcomp => simpa [List.append_assoc] using ihcomp

/-- **An item of a state set is determined by its production, dot and origin.** Let $g$ be a
context-free grammar, $w$ an input word and $i \in \mathbb{N}$. Every item $s$ of the state set
$S_i$ of the Earley recognizer of $g$ on $w$, with origin $f$ (the length of its input before the
origin), has the first $f$ letters of $w$ as input before its origin and the next $i - f$ letters
of $w$ as recognized input.

Source: derived here. -/
theorem eq_of_mem_earleyStateSet {w : List T} {i : ℕ} {s : EarleyItem T g.NT}
    (hs : s ∈ earleyStateSet g w i) :
    s = ⟨s.rule, s.dot, w.take s.pre.length, (w.drop s.pre.length).take (i - s.pre.length)⟩ := by
  obtain ⟨r, k, pre, consumed⟩ := s
  obtain ⟨hchart, hlen⟩ := hs
  obtain ⟨t, rfl⟩ := prefix_of_earleyChart (show EarleyChart g w r k pre consumed from hchart)
  dsimp only at hlen ⊢
  rw [List.append_assoc, List.take_left' rfl, List.drop_left' rfl,
    List.take_left' (by omega)]

/-- **A completer step adds an item of the state set.** Let $g$ be a context-free grammar, $w$ an
input word and $i \in \mathbb{N}$. For every completer step $(s, s')$ of the state set $S_i$ of the
Earley recognizer of $g$ on $w$, the item that the completer adds from $s$ and $s'$ lies in $S_i$:
the item with the production, the input before the origin and the dot plus one of $s$, and as
recognized input that of $s$ followed by that of $s'$.

Source: derived here. -/
theorem completeWith_mem_earleyStateSet {w : List T} {i : ℕ} {s s' : EarleyItem T g.NT}
    (hp : (s, s') ∈ earleyCompleterSteps g w i) :
    s.completeWith s' ∈ earleyStateSet g w i := by
  obtain ⟨r, k, pre, consumed⟩ := s
  obtain ⟨r', k', pre', consumed'⟩ := s'
  obtain ⟨h₁, ⟨h₂, hlen⟩, hdot, hpre, hnext⟩ := hp
  dsimp only at h₁ h₂ hlen hdot hpre hnext
  subst hdot hpre
  have h₁' : EarleyChart g w r k pre consumed := h₁
  have h₂' : EarleyChart g w r' r'.output.length (pre ++ consumed) consumed' := h₂
  refine ⟨EarleyChart.complete h₁' hnext (rule_mem_of_earleyChart h₂') rfl h₂', ?_⟩
  simp only [EarleyItem.completeWith, List.length_append] at hlen ⊢
  omega

/-- **Size of an Earley state set.** Let $g$ be a context-free grammar, with or without empty
productions, and let $I = \sum_{A \to \alpha} (|\alpha| + 1)$, the sum over the productions of
$g$, be the number of its dotted productions. For every input word $w$ and every
$i \in \mathbb{N}$, the state set $S_i$ of the Earley recognizer of $g$ on $w$ has at most
$I (i + 1)$ items. The number of items is taken in $\mathbb{N} \cup \{\infty\}$, so the bound also
says that $S_i$ is finite.

Source: derived here. D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis
Horwood, Chichester, 1990, Section 7.2.1.3, p. 155, bound by $I \times (p + 1)$, with this $I$,
the number of items in each of the sets $\mathit{itemset}_p$ and $\mathit{completed}_p$ of the
Earley parser of Section 7.2.1, which has no empty productions; the authors' posting at
<https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. -/
theorem encard_earleyStateSet_le (w : List T) (i : ℕ) :
    (earleyStateSet g w i).encard ≤ ((∑ r ∈ g.rules, (r.output.length + 1)) * (i + 1) : ℕ) := by
  let F := (g.rules.sigma fun r ↦ Finset.range (r.output.length + 1)) ×ˢ Finset.range (i + 1)
  let φ : ((_ : ContextFreeRule T g.NT) × ℕ) × ℕ → EarleyItem T g.NT :=
    fun x ↦ ⟨x.1.1, x.1.2, w.take x.2, (w.drop x.2).take (i - x.2)⟩
  have hsub : earleyStateSet g w i ⊆ φ '' (F : Set (((_ : ContextFreeRule T g.NT) × ℕ) × ℕ)) := by
    intro s hs
    have hchart : EarleyChart g w s.rule s.dot s.pre s.consumed := hs.1
    refine ⟨(⟨s.rule, s.dot⟩, s.pre.length), ?_, (eq_of_mem_earleyStateSet hs).symm⟩
    have hlen := hs.2
    simp only [F, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_range]
    exact ⟨⟨rule_mem_of_earleyChart hchart, Nat.lt_succ_of_le (dot_le_of_earleyChart hchart)⟩,
      by omega⟩
  calc (earleyStateSet g w i).encard
      ≤ (φ '' (F : Set (((_ : ContextFreeRule T g.NT) × ℕ) × ℕ))).encard :=
        Set.encard_le_encard hsub
    _ ≤ (F : Set (((_ : ContextFreeRule T g.NT) × ℕ) × ℕ)).encard := Set.encard_image_le φ _
    _ = F.card := Set.encard_coe_eq_coe_finsetCard F
    _ = _ := by simp [F, Finset.card_product, Finset.card_sigma]

/-- **Completer steps of one completed item, against a state set.** Let $g$ be a context-free
grammar, $w$ an input word, $i \in \mathbb{N}$ and $s'$ an Earley item whose origin $f$ is the
length of its input before the origin. The items $s$ such that $(s, s')$ is a completer step of
the state set $S_i$ of the Earley recognizer of $g$ on $w$ are at most as many as the items of
$S_f$, both numbers taken in $\mathbb{N} \cup \{\infty\}$.

Source: derived here. -/
theorem encard_setOf_mem_earleyCompleterSteps_le_encard {w : List T} {i : ℕ}
    (s' : EarleyItem T g.NT) :
    {s | (s, s') ∈ earleyCompleterSteps g w i}.encard ≤
      (earleyStateSet g w s'.pre.length).encard := by
  refine Set.encard_le_encard fun s hs ↦ ⟨hs.1, ?_⟩
  obtain ⟨-, -, -, hpre, -⟩ := hs
  have h := congrArg List.length hpre
  simp only [List.length_append] at h
  exact h

/-- **Completer steps of one completed item.** Let $g$ be a context-free grammar, with or without
empty productions, and let $I = \sum_{A \to \alpha} (|\alpha| + 1)$, the sum over the productions
of $g$. For every input word $w$, every $i \in \mathbb{N}$ and every Earley item $s'$, there are at
most $I (i + 1)$ items $s$ such that $(s, s')$ is a completer step of the state set $S_i$ of the
Earley recognizer of $g$ on $w$. The number of items is taken in $\mathbb{N} \cup \{\infty\}$, so
the bound also says that there are finitely many.

Source: derived here. -/
theorem encard_setOf_mem_earleyCompleterSteps_le {w : List T} {i : ℕ} (s' : EarleyItem T g.NT) :
    {s | (s, s') ∈ earleyCompleterSteps g w i}.encard ≤
      ((∑ r ∈ g.rules, (r.output.length + 1)) * (i + 1) : ℕ) := by
  by_cases hs' : s' ∈ earleyStateSet g w i
  · refine (encard_setOf_mem_earleyCompleterSteps_le_encard s').trans
      ((encard_earleyStateSet_le w _).trans ?_)
    have hf : s'.pre.length ≤ i := by have := hs'.2; omega
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.succ_le_succ hf)
  · have hempty : {s | (s, s') ∈ earleyCompleterSteps g w i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs ↦ hs' hs.2.1
    rw [hempty, Set.encard_empty]
    exact zero_le

/-- **Number of completer steps of an Earley state set.** Let $g$ be a context-free grammar, with
or without empty productions, with $m$ productions, and let
$I = \sum_{A \to \alpha} (|\alpha| + 1)$, the sum over the productions of $g$. For every input
word $w$ and every $i \in \mathbb{N}$, the state set $S_i$ of the Earley recognizer of $g$ on $w$
has at most $I \, m \, (i + 1)^2$ completer steps. The number of steps is taken in
$\mathbb{N} \cup \{\infty\}$, so the bound also says that there are finitely many.

Source: derived here. D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis
Horwood, Chichester, 1990, Section 7.2.1.3, p. 155, say that constructing the set at position $p$
of the Earley parser of Section 7.2.1, which has no empty productions, can take work of order
$p^2$, as the Completer may add the same item once for each earlier position; the authors'
posting at <https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. -/
theorem encard_earleyCompleterSteps_le (w : List T) (i : ℕ) :
    (earleyCompleterSteps g w i).encard ≤
      ((∑ r ∈ g.rules, (r.output.length + 1)) * g.rules.card * (i + 1) ^ 2 : ℕ) := by
  let D : Finset ((((_ : ContextFreeRule T g.NT) × ℕ) × ℕ) × (ContextFreeRule T g.NT × ℕ)) :=
    ((g.rules.sigma fun r ↦ Finset.range (r.output.length + 1)) ×ˢ Finset.range (i + 1)) ×ˢ
      (g.rules ×ˢ Finset.range (i + 1))
  let φ : (((_ : ContextFreeRule T g.NT) × ℕ) × ℕ) × (ContextFreeRule T g.NT × ℕ) →
      EarleyItem T g.NT × EarleyItem T g.NT := fun x ↦
    (⟨x.1.1.1, x.1.1.2, w.take x.1.2, (w.drop x.1.2).take (x.2.2 - x.1.2)⟩,
      ⟨x.2.1, x.2.1.output.length, w.take x.2.2, (w.drop x.2.2).take (i - x.2.2)⟩)
  have hsub : earleyCompleterSteps g w i ⊆
      φ '' (D : Set ((((_ : ContextFreeRule T g.NT) × ℕ) × ℕ) × (ContextFreeRule T g.NT × ℕ))) := by
    rintro ⟨s, s'⟩ ⟨h₁, h₂, hdot, hpre, -⟩
    dsimp only at h₁ h₂ hdot hpre
    have hchart : EarleyChart g w s.rule s.dot s.pre s.consumed := h₁
    have hchart' : EarleyChart g w s'.rule s'.dot s'.pre s'.consumed := h₂.1
    have hlen : s.pre.length + s.consumed.length = s'.pre.length := by
      rw [← hpre, List.length_append]
    have hs : s ∈ earleyStateSet g w s'.pre.length := ⟨h₁, hlen⟩
    have hlen' := h₂.2
    refine ⟨((⟨s.rule, s.dot⟩, s.pre.length), (s'.rule, s'.pre.length)), ?_, ?_⟩
    · simp only [D, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_range]
      exact ⟨⟨⟨rule_mem_of_earleyChart hchart,
          Nat.lt_succ_of_le (dot_le_of_earleyChart hchart)⟩, by omega⟩,
        rule_mem_of_earleyChart hchart', by omega⟩
    · refine Prod.ext (eq_of_mem_earleyStateSet hs).symm ?_
      have h := eq_of_mem_earleyStateSet h₂
      rw [hdot] at h
      exact h.symm
  calc (earleyCompleterSteps g w i).encard
      ≤ (φ '' (D : Set ((((_ : ContextFreeRule T g.NT) × ℕ) × ℕ) ×
          (ContextFreeRule T g.NT × ℕ)))).encard := Set.encard_le_encard hsub
    _ ≤ (D : Set ((((_ : ContextFreeRule T g.NT) × ℕ) × ℕ) ×
          (ContextFreeRule T g.NT × ℕ))).encard := Set.encard_image_le φ _
    _ = D.card := Set.encard_coe_eq_coe_finsetCard D
    _ = _ := by
      simp only [D, Finset.card_product, Finset.card_sigma, Finset.card_range]
      norm_cast
      rw [sq]
      exact Nat.mul_mul_mul_comm _ _ _ _

end Cslib.Language
