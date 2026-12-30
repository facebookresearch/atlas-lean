/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.NonClosure
public import CSLibExt.Computability.Languages.PEG.Language
import CSLibExt.Computability.Languages.PEG.Interpretation
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fin.VecNotation

/-!
# Closure properties of parsing expression languages

Two parsing expression grammars over the same terminal alphabet combine into one grammar that has
the rules of both, once their nonterminals are made disjoint; a start expression built from their
start expressions then gives the new grammar's language. This file defines the renaming of
nonterminals, the combined grammar, the grammar $A \leftarrow A$ and a grammar for
$a^n b^n c^n$, and proves:

* `Cslib.PEG.Grammar.closureProperties`: the start expression $\&e_S^1\,e_S^2$ gives the
  intersection of the two languages; when the first grammar is complete, $e_S^1 / e_S^2$ gives
  their union and $!e_S^1$ the complement of the first; and completeness cannot be dropped, by the
  grammar $A \leftarrow A$;
* `Cslib.PEG.anbncnGrammar_language`: the grammar for $a^n b^n c^n$ recognizes that language,
  which is not context-free, so parsing expression languages include languages that are not
  context-free.

## References

* [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
  (§3.4)][ford2004parsing].
-/

@[expose] public section

namespace Cslib.PEG

open scoped Cslib.PEG

/-- **Renaming nonterminals.** For a map `f` between nonterminal types, `e.mapNonterminal f` is
the parsing expression `e` with each nonterminal `A` replaced by `f A`; terminals, the empty
expression and the operators stay as they are. -/
def Expr.mapNonterminal {T N N' : Type*} (f : N → N') : Expr T N → Expr T N'
  | .epsilon => .epsilon
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (f A)
  | .seq e₁ e₂ => .seq (e₁.mapNonterminal f) (e₂.mapNonterminal f)
  | .choice e₁ e₂ => .choice (e₁.mapNonterminal f) (e₂.mapNonterminal f)
  | .star e => .star (e.mapNonterminal f)
  | .not e => .not (e.mapNonterminal f)

variable {T : Type*} [Finite T]

/-- **The rules of two grammars together.** For grammars `G₁` and `G₂` over the same finite
terminal alphabet, `G₁.sumRules G₂` gives each nonterminal of the disjoint union `G₁.NT ⊕ G₂.NT`
its rule in `G₁` or in `G₂`, with the nonterminals of that rule renamed into the disjoint
union. -/
def Grammar.sumRules (G₁ G₂ : Grammar T) : G₁.NT ⊕ G₂.NT → Expr T (G₁.NT ⊕ G₂.NT) :=
  Sum.elim (fun A => (G₁.rules A).mapNonterminal Sum.inl)
    (fun B => (G₂.rules B).mapNonterminal Sum.inr)

/-- **The grammar with the rules of two grammars.** For grammars `G₁` and `G₂` over the same
finite terminal alphabet and an expression `e` over the disjoint union `G₁.NT ⊕ G₂.NT` of their
nonterminals, `G₁.sum G₂ e` has that disjoint union as its nonterminals, the rules
`G₁.sumRules G₂` of both grammars and the start expression `e`. -/
def Grammar.sum (G₁ G₂ : Grammar T) (e : Expr T (G₁.NT ⊕ G₂.NT)) : Grammar T where
  NT := G₁.NT ⊕ G₂.NT
  finiteNT := by
    have := G₁.finiteNT
    have := G₂.finiteNT
    infer_instance
  rules := G₁.sumRules G₂
  start := e

/-- **The grammar $A \leftarrow A$.** Over a finite terminal alphabet, the grammar with one
nonterminal $A$, the rule $A \leftarrow A$ and the start expression $A$. -/
def Grammar.selfLoop : Grammar T where
  NT := Unit
  rules := fun _ => .nonterminal ()
  start := .nonterminal ()

section Renaming

variable {S N M : Type*} {r : N → Expr S N} {s : M → Expr S M}
  {f : N → M} {e : Expr S N} {x : List S} {n : ℕ} {o : Option (List S)}

-- A rule-preserving renaming transports derivations in both directions, even when
-- some expressions have no derivation. For reflection, invert the renamed syntax.
private theorem evaluates_map_iff (hr : ∀ A, s (f A) = (r A).mapNonterminal f) :
    Evaluates s (e.mapNonterminal f) x n o ↔ Evaluates r e x n o := by
  constructor
  · intro h
    generalize he : e.mapNonterminal f = e' at h
    induction h generalizing e with
    | epsilon => cases e <;> cases he; exact .epsilon _
    | terminalSuccess => cases e <;> cases he; exact .terminalSuccess _ _
    | terminalFailure h => cases e <;> cases he; exact .terminalFailure h
    | nonterminal _ ih =>
      cases e <;> cases he
      exact .nonterminal (ih (hr _).symm)
    | seqSuccess _ _ ih₁ ih₂ =>
      cases e <;> cases he
      exact .seqSuccess (ih₁ rfl) (ih₂ rfl)
    | seqLeftFailure _ ih =>
      cases e <;> cases he
      exact .seqLeftFailure (ih rfl)
    | seqRightFailure _ _ ih₁ ih₂ =>
      cases e <;> cases he
      exact .seqRightFailure (ih₁ rfl) (ih₂ rfl)
    | choiceLeft _ ih =>
      cases e <;> cases he
      exact .choiceLeft (ih rfl)
    | choiceRight _ _ ih₁ ih₂ =>
      cases e <;> cases he
      exact .choiceRight (ih₁ rfl) (ih₂ rfl)
    | starContinue _ _ ih₁ ih₂ =>
      cases e <;> cases he
      exact .starContinue (ih₁ rfl) (ih₂ rfl)
    | starStop _ ih =>
      cases e <;> cases he
      exact .starStop (ih rfl)
    | notFailure _ ih =>
      cases e <;> cases he
      exact .notFailure (ih rfl)
    | notSuccess _ ih =>
      cases e <;> cases he
      exact .notSuccess (ih rfl)
  · intro h
    induction h with
    | epsilon => exact .epsilon _
    | terminalSuccess => exact .terminalSuccess _ _
    | terminalFailure h => exact .terminalFailure h
    | nonterminal _ ih => exact .nonterminal (by rw [hr]; exact ih)
    | seqSuccess _ _ ih₁ ih₂ => exact .seqSuccess ih₁ ih₂
    | seqLeftFailure _ ih => exact .seqLeftFailure ih
    | seqRightFailure _ _ ih₁ ih₂ => exact .seqRightFailure ih₁ ih₂
    | choiceLeft _ ih => exact .choiceLeft ih
    | choiceRight _ _ ih₁ ih₂ => exact .choiceRight ih₁ ih₂
    | starContinue _ _ ih₁ ih₂ => exact .starContinue ih₁ ih₂
    | starStop _ ih => exact .starStop ih
    | notFailure _ ih => exact .notFailure ih
    | notSuccess _ ih => exact .notSuccess ih

end Renaming

section Matching

-- Record the unconsumed suffix when composing matches.
private def Leaves {S N : Type*} (rules : N → Expr S N) (e : Expr S N) (x y : List S) : Prop :=
  ∃ n p, x = p ++ y ∧ Evaluates rules e x n (some p)

variable (g : Grammar T) {a b : Expr T g.NT} {w : List T}

private theorem matches_iff (e : Expr T g.NT) (x : List T) :
    Matches g.rules e x ↔ ∃ n p, Evaluates g.rules e x n (some p) :=
  (parsingExpressionGrammars T g).2.2.1 e x

private theorem fails_iff (e : Expr T g.NT) (x : List T) :
    Fails g.rules e x ↔ ∃ n, Evaluates g.rules e x n none :=
  (parsingExpressionGrammars T g).2.2.2.1 e x

private theorem mem_iff_matches (x : List T) : x ∈ g.language ↔ Matches g.rules g.start x :=
  Grammar.mem_language_iff.trans (matches_iff g _ _).symm

private theorem matches_not : Matches g.rules (.not a) w ↔ Fails g.rules a w := by
  rw [matches_iff g, fails_iff g]
  constructor
  · rintro ⟨_, _, h⟩
    cases h with | notSuccess h => exact ⟨_, h⟩
  · rintro ⟨_, h⟩
    exact ⟨_, _, .notSuccess h⟩

private theorem matches_seq :
    Matches g.rules (.seq a b) w ↔ ∃ z, Leaves g.rules a w z ∧ Matches g.rules b z := by
  simp only [matches_iff g]
  constructor
  · rintro ⟨_, _, h⟩
    cases h with
    | seqSuccess h₁ h₂ => exact ⟨_, ⟨_, _, List.append_assoc .., h₁⟩, _, _, h₂⟩
  · rintro ⟨z, ⟨_, p, rfl, h₁⟩, _, q, h₂⟩
    obtain ⟨y, rfl⟩ := g.interpretation_is_function.1 _ _ _ _ h₂
    rw [← List.append_assoc] at h₁ ⊢
    exact ⟨_, _, .seqSuccess h₁ h₂⟩

private theorem matches_and : Matches g.rules pegAnd(a) w ↔ Matches g.rules a w := by
  rw [matches_not g, fails_iff g, matches_iff g]
  constructor
  · rintro ⟨_, h⟩
    cases h with | notFailure h => exact ⟨_, _, h⟩
  · rintro ⟨_, p, h⟩
    obtain ⟨y, rfl⟩ := g.interpretation_is_function.1 _ _ _ _ h
    exact ⟨_, .notFailure h⟩

private theorem matches_and_seq :
    Matches g.rules (.seq pegAnd(a) b) w ↔ Matches g.rules a w ∧ Matches g.rules b w := by
  rw [matches_seq g, ← matches_and g (a := a), matches_iff g pegAnd(a)]
  constructor
  · rintro ⟨z, ⟨n, p, hw, h⟩, hb⟩
    refine ⟨⟨n, p, h⟩, ?_⟩
    cases h
    exact hw.symm ▸ hb
  · rintro ⟨⟨_, _, h⟩, hb⟩
    refine ⟨w, ⟨_, _, ?_, h⟩, hb⟩
    cases h
    rfl

private theorem matches_choice :
    Matches g.rules (.choice a b) w ↔
      Matches g.rules a w ∨ Fails g.rules a w ∧ Matches g.rules b w := by
  simp only [matches_iff g, fails_iff g]
  constructor
  · rintro ⟨_, _, h⟩
    cases h with
    | choiceLeft h => exact .inl ⟨_, _, h⟩
    | choiceRight h₁ h₂ => exact .inr ⟨⟨_, h₁⟩, _, _, h₂⟩
  · rintro (⟨_, _, h⟩ | ⟨⟨_, h₁⟩, _, _, h₂⟩)
    · obtain ⟨y, rfl⟩ := g.interpretation_is_function.1 _ _ _ _ h
      exact ⟨_, _, .choiceLeft h⟩
    · exact ⟨_, _, .choiceRight h₁ h₂⟩

private theorem fails_iff_of_complete (h : g.Complete) (x : List T) :
    Fails g.rules g.start x ↔ x ∉ g.language := by
  rw [fails_iff g, Grammar.mem_language_iff]
  constructor
  · rintro ⟨_, hf⟩ ⟨_, _, hs⟩
    cases (g.interpretation_is_function.2.1 _ _ _ _ _ _ hf hs).2
  · intro hn
    obtain ⟨n, _ | p, he⟩ := Grammar.complete_iff.mp h x
    · exact ⟨n, he⟩
    · exact (hn ⟨n, p, he⟩).elim

private theorem loop_not_evaluates {A : g.NT} (ha : g.rules A = .nonterminal A) (x : List T)
    (n : ℕ) (o : Option (List T)) : ¬ Evaluates g.rules (.nonterminal A) x n o := by
  induction n with
  | zero => intro h; cases h
  | succ _ ih =>
    intro h
    cases h with
    | nonterminal h => rw [ha] at h; exact ih h

private theorem not_handles_loop {A : g.NT} (ha : g.rules A = .nonterminal A) (x : List T)
    (e : Expr T g.NT) :
    ¬ Handles g.rules (.not (.nonterminal A)) x ∧
      ¬ Handles g.rules (.choice (.nonterminal A) e) x := by
  simp only [(parsingExpressionGrammars T g).2.2.2.2.1, matches_iff g, fails_iff g]
  constructor <;> rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h <;>
    exact loop_not_evaluates g ha _ _ _ (by assumption)

end Matching

/-- **Closure properties of parsing expression languages.** Let $G_1$ and $G_2$ be parsing
expression grammars over the same finite terminal alphabet $V_T$, with start expressions $e_S^1$
and $e_S^2$. Make their nonterminals disjoint, as the disjoint union of the two nonterminal types,
and let $G'$ have both rule sets (`G₁.sum G₂ e`, with start expression $e$).

- With start expression $\&e_S^1\,e_S^2$, $G'$ recognizes $L(G_1) \cap L(G_2)$.
- If $G_1$ is complete, then with start expression $e_S^1 / e_S^2$ it recognizes
  $L(G_1) \cup L(G_2)$, and with start expression $!e_S^1$ it recognizes $V_T^* \setminus L(G_1)$.

Completeness of $G_1$ cannot be dropped. Let $G_1$ be the grammar $A \leftarrow A$, with start
expression $A$, and let $G_2$ have the start expression $\varepsilon$. Then $L(G_1)$ is empty and
$L(G_2)$ is $V_T^*$, but in $G'$ the expressions $!A$ and $A / \varepsilon$ handle no input, so
they recognize the empty language rather than $V_T^* \setminus L(G_1) = V_T^*$ and
$L(G_1) \cup L(G_2) = V_T^*$.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§3.4)][ford2004parsing], the theorem that parsing expression languages are closed under union,
intersection and complement, whose proof gives these three start expressions. The source states
the union and complement cases without the completeness hypothesis and does not give the
counterexample. -/
theorem Grammar.closureProperties :
    (∀ G₁ G₂ : Grammar T,
      (G₁.sum G₂ (.seq pegAnd(G₁.start.mapNonterminal .inl)
          (G₂.start.mapNonterminal .inr))).language = G₁.language ⊓ G₂.language ∧
      (G₁.Complete →
        (G₁.sum G₂ (.choice (G₁.start.mapNonterminal .inl)
            (G₂.start.mapNonterminal .inr))).language = G₁.language ⊔ G₂.language ∧
        (G₁.sum G₂ (.not (G₁.start.mapNonterminal .inl))).language = G₁.languageᶜ)) ∧
    ∀ G₂ : Grammar T, G₂.start = .epsilon →
      (Grammar.selfLoop : Grammar T).language = ⊥ ∧ G₂.language = ⊤ ∧
      (∀ x : List T,
        ¬ Handles (Grammar.selfLoop.sumRules G₂)
            (.not ((Grammar.selfLoop : Grammar T).start.mapNonterminal .inl)) x ∧
        ¬ Handles (Grammar.selfLoop.sumRules G₂)
            (.choice ((Grammar.selfLoop : Grammar T).start.mapNonterminal .inl)
              (G₂.start.mapNonterminal .inr)) x) ∧
      (Grammar.selfLoop.sum G₂
          (.not ((Grammar.selfLoop : Grammar T).start.mapNonterminal .inl))).language = ⊥ ∧
      (Grammar.selfLoop.sum G₂
          (.choice ((Grammar.selfLoop : Grammar T).start.mapNonterminal .inl)
            (G₂.start.mapNonterminal .inr))).language = ⊥ := by
  constructor
  · intro G₁ G₂
    let G := G₁.sum G₂ .epsilon
    have h₁ : ∀ A, G.rules (Sum.inl A) = (G₁.rules A).mapNonterminal Sum.inl := fun _ => rfl
    have h₂ : ∀ B, G.rules (Sum.inr B) = (G₂.rules B).mapNonterminal Sum.inr := fun _ => rfl
    have left (x : List T) : Matches G.rules (G₁.start.mapNonterminal .inl) x ↔
        x ∈ G₁.language := by
      rw [matches_iff G, Grammar.mem_language_iff]
      exact exists_congr fun _ => exists_congr fun _ => evaluates_map_iff h₁
    have right (x : List T) : Matches G.rules (G₂.start.mapNonterminal .inr) x ↔
        x ∈ G₂.language := by
      rw [matches_iff G, Grammar.mem_language_iff]
      exact exists_congr fun _ => exists_congr fun _ => evaluates_map_iff h₂
    constructor
    · exact Language.ext fun x => (mem_iff_matches _ x).trans
        ((matches_and_seq G).trans ((left x).and (right x)))
    intro hc
    have fail (x : List T) : Fails G.rules (G₁.start.mapNonterminal .inl) x ↔
        x ∉ G₁.language := by
      rw [← fails_iff_of_complete G₁ hc, fails_iff G, fails_iff G₁]
      exact exists_congr fun _ => evaluates_map_iff h₁
    constructor
    · refine Language.ext fun x => (mem_iff_matches _ x).trans ((matches_choice G).trans ?_)
      refine ((left x).or ((fail x).and (right x))).trans ?_
      change _ ↔ x ∈ G₁.language ∨ x ∈ G₂.language
      by_cases h : x ∈ G₁.language <;> simp [h]
    · exact Language.ext fun x => (mem_iff_matches _ x).trans ((matches_not G).trans (fail x))
  · intro G₂ h₂
    let G₁ : Grammar T := .selfLoop
    let G := G₁.sum G₂ .epsilon
    have loop (x : List T) := not_handles_loop G (A := .inl ()) rfl x (G₂.start.mapNonterminal .inr)
    have unhandled (e : Expr T G.NT) (x : List T) (h : ¬ Handles G.rules e x) :
        x ∉ (G₁.sum G₂ e).language := fun hm =>
      h (((parsingExpressionGrammars T G).2.2.2.2.1 e x).mpr
        (.inl ((mem_iff_matches _ x).mp hm)))
    refine ⟨?_, ?_, loop, ?_, ?_⟩
    · refine Language.ext fun x => iff_false_intro ?_
      rw [Grammar.mem_language_iff]
      rintro ⟨_, _, h⟩
      exact loop_not_evaluates G₁ (A := ()) rfl _ _ _ h
    · refine Language.ext fun x => iff_true_intro ?_
      rw [Grammar.mem_language_iff, h₂]
      exact ⟨_, _, .epsilon _⟩
    · exact Language.ext fun x => iff_false_intro (unhandled _ x (loop x).1)
    · exact Language.ext fun x => iff_false_intro (unhandled _ x (loop x).2)

/-- **The rules of a grammar for $a^n b^n c^n$.** Over the terminals `0`, `1` and `2` of `Fin 3`,
for $a$, $b$ and $c$, and the nonterminals `0`, `1` and `2` of `Fin 3`, for $A$, $B$ and $D$, the
rules
$$A \leftarrow a A b / \varepsilon, \qquad B \leftarrow b B c / \varepsilon, \qquad
D \leftarrow \&(A\,!(a / b))\;a^*\,B\;!.,$$
where $.$, any terminal, is the prioritized choice `Expr.terminalChoice [0, 1, 2]` of the three
terminals. -/
def anbncnRules : Fin 3 → Expr (Fin 3) (Fin 3) :=
  ![.choice (.seq (.terminal 0) (.seq (.nonterminal 0) (.terminal 1))) .epsilon,
    .choice (.seq (.terminal 1) (.seq (.nonterminal 1) (.terminal 2))) .epsilon,
    .seq pegAnd(.seq (.nonterminal 0) (.not (.choice (.terminal 0) (.terminal 1))))
      (.seq (.star (.terminal 0))
        (.seq (.nonterminal 1) (.not (Expr.terminalChoice [0, 1, 2]))))]

/-- **A grammar for $a^n b^n c^n$.** The grammar over the terminals of `Fin 3` with the
nonterminals of `Fin 3`, the rules `anbncnRules` and the start expression $D$ (the nonterminal
`2`). -/
def anbncnGrammar : Grammar (Fin 3) where
  NT := Fin 3
  rules := anbncnRules
  start := .nonterminal 2

section Balanced

variable {S N : Type*} {r : N → Expr S N} {e d : Expr S N} {x y : List S} {a b : S} {A : N}

private theorem leaves_seq :
    Leaves r (.seq e d) x y ↔ ∃ z, Leaves r e x z ∧ Leaves r d z y := by
  constructor
  · rintro ⟨_, _, hx, h⟩
    cases h with
    | seqSuccess h₁ h₂ =>
      obtain rfl := List.append_cancel_left hx
      exact ⟨_, ⟨_, _, List.append_assoc .., h₁⟩, _, _, rfl, h₂⟩
  · rintro ⟨z, ⟨_, _, rfl, h₁⟩, _, _, rfl, h₂⟩
    rw [← List.append_assoc] at h₁ ⊢
    exact ⟨_, _, rfl, .seqSuccess h₁ h₂⟩

private theorem leaves_terminal : Leaves r (.terminal a) x y ↔ x = a :: y := by
  constructor
  · rintro ⟨_, _, hx, h⟩
    cases h
    exact hx
  · rintro rfl
    exact ⟨_, _, rfl, .terminalSuccess _ _⟩

-- Both recursive rules have the form A ← a A b / ε. A nonempty match
-- strips one `a` from the input and leaves one more `b` to be consumed.
private theorem balanced_step
    (hr : r A = .choice (.seq (.terminal a) (.seq (.nonterminal A) (.terminal b))) .epsilon) :
    Leaves r (.nonterminal A) x y ↔
      (∃ z, x = a :: z ∧ Leaves r (.nonterminal A) z (b :: y)) ∨
      (x = y ∧ ∃ n, Evaluates r (.seq (.terminal a) (.seq (.nonterminal A) (.terminal b)))
        x n none) := by
  have step : Leaves r (.seq (.terminal a) (.seq (.nonterminal A) (.terminal b))) x y ↔
      ∃ z, x = a :: z ∧ Leaves r (.nonterminal A) z (b :: y) := by
    simp [leaves_seq, leaves_terminal]
  rw [← step]
  constructor
  · rintro ⟨_, _, hx, h⟩
    cases h with
    | nonterminal h =>
      rw [hr] at h
      cases h with
      | choiceLeft h => exact .inl ⟨_, _, hx, h⟩
      | choiceRight hf h => cases h; exact .inr ⟨hx, _, hf⟩
  · rintro (⟨_, _, rfl, h⟩ | ⟨rfl, _, hf⟩)
    · exact ⟨_, _, rfl, .nonterminal (by rw [hr]; exact .choiceLeft h)⟩
    · exact ⟨_, [], rfl, .nonterminal (by rw [hr]; exact .choiceRight hf (.epsilon _))⟩

private theorem leaves_balanced
    (hr : r A = .choice (.seq (.terminal a) (.seq (.nonterminal A) (.terminal b))) .epsilon)
    (hab : b ≠ a) (hy : y.head? ≠ some a) :
    Leaves r (.nonterminal A) x y ↔ ∃ n, x = List.replicate n a ++ List.replicate n b ++ y := by
  have hba (z : List S) : (b :: z).head? ≠ some a := fun h => hab (Option.some.inj h)
  constructor
  · clear hy
    induction x generalizing y with
    | nil =>
      rw [balanced_step hr]
      rintro (⟨_, h, _⟩ | ⟨h, _⟩)
      · cases h
      · exact ⟨0, h⟩
    | cons c x ih =>
      rw [balanced_step hr]
      rintro (⟨z, h, hz⟩ | ⟨h, _⟩)
      · cases h
        obtain ⟨n, rfl⟩ := ih hz
        exact ⟨n + 1, by rw [List.replicate_succ, List.replicate_succ']; simp⟩
      · exact ⟨0, h⟩
  · rintro ⟨n, rfl⟩
    induction n generalizing y with
    | zero =>
      exact (balanced_step hr).mpr (.inr ⟨rfl, _, .seqLeftFailure (.terminalFailure hy)⟩)
    | succ n ih =>
      refine (balanced_step hr).mpr (.inl ⟨_, ?_, ih (hba y)⟩)
      rw [List.replicate_succ, List.replicate_succ']; simp

private theorem leaves_star (n : ℕ) (hy : y.head? ≠ some a) :
    Leaves r (.star (.terminal a)) (List.replicate n a ++ y) y := by
  induction n with
  | zero => exact ⟨_, [], rfl, .starStop (.terminalFailure hy)⟩
  | succ n ih =>
    obtain ⟨m, p, hp, h⟩ := ih
    rw [List.replicate_succ, List.cons_append, hp]
    rw [hp] at h
    exact ⟨_, _, rfl, .starContinue (p := [a]) (.terminalSuccess _ _) h⟩

end Balanced

section ThreeLetters

variable {x y : List (Fin 3)}

private theorem matches_guard :
    Matches anbncnRules (.not (.choice (.terminal 0) (.terminal 1))) y ↔
      y.head? ≠ some 0 ∧ y.head? ≠ some 1 := by
  refine (matches_not anbncnGrammar).trans ((fails_iff anbncnGrammar _ _).trans ?_)
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | choiceRight h₁ h₂ => cases h₁; cases h₂; exact ⟨by assumption, by assumption⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨_, .choiceRight (.terminalFailure h₀) (.terminalFailure h₁)⟩

private theorem matches_end :
    Matches anbncnRules (.not (Expr.terminalChoice [0, 1, 2])) y ↔ y = [] := by
  refine (matches_not anbncnGrammar).trans ((fails_iff anbncnGrammar _ _).trans ?_)
  constructor
  · rintro ⟨_, h⟩
    cases y with
    | nil => rfl
    | cons c cs =>
      have all : ∀ a : Fin 3, a ∈ [0, 1, 2] := by decide
      obtain ⟨_, hs⟩ := Expr.terminalChoice_success (rules := anbncnRules) cs (all c)
      cases (anbncnGrammar.interpretation_is_function.2.1 _ _ _ _ _ _ hs h).2
  · rintro rfl
    exact Expr.terminalChoice_failure [] (by simp)

private theorem matches_first_block (x : List (Fin 3)) :
    Matches anbncnRules pegAnd(.seq (.nonterminal 0) (.not (.choice (.terminal 0) (.terminal 1))))
        x ↔
      ∃ (n : ℕ) (y : List (Fin 3)), x = List.replicate n 0 ++ List.replicate n 1 ++ y ∧
        y.head? ≠ some 0 ∧ y.head? ≠ some 1 := by
  refine (matches_and anbncnGrammar).trans ((matches_seq anbncnGrammar).trans ?_)
  have ha (z : List (Fin 3)) (hz : z.head? ≠ some 0) :
      Leaves anbncnRules (.nonterminal 0) x z ↔
        ∃ n, x = List.replicate n 0 ++ List.replicate n 1 ++ z :=
    leaves_balanced rfl (by decide) hz
  constructor
  · rintro ⟨z, h, hm⟩
    obtain ⟨h₀, h₁⟩ := matches_guard.mp hm
    obtain ⟨n, hx⟩ := (ha z h₀).mp h
    exact ⟨n, z, hx, h₀, h₁⟩
  · rintro ⟨n, z, hx, h₀, h₁⟩
    exact ⟨z, (ha z h₀).mpr ⟨n, hx⟩, matches_guard.mpr ⟨h₀, h₁⟩⟩

-- With a fixed successful first operand, determinism fixes the second operand's input.
private theorem matches_after {a b : Expr (Fin 3) (Fin 3)} (h : Leaves anbncnRules a x y) :
    Matches anbncnRules (.seq a b) x ↔ Matches anbncnRules b y := by
  refine (matches_seq anbncnGrammar).trans ⟨?_, fun hb => ⟨y, h, hb⟩⟩
  rintro ⟨z, ⟨_, q, hx, hq⟩, hb⟩
  obtain ⟨_, p, rfl, hp⟩ := h
  obtain rfl := Option.some.inj (anbncnGrammar.interpretation_is_function.2.1 _ _ _ _ _ _ hp hq).2
  obtain rfl := List.append_cancel_left hx
  exact hb

private theorem matches_last_block (x : List (Fin 3)) :
    Matches anbncnRules (.seq (.nonterminal 1) (.not (Expr.terminalChoice [0, 1, 2]))) x ↔
      ∃ n, x = List.replicate n 1 ++ List.replicate n 2 := by
  refine (matches_seq anbncnGrammar).trans ?_
  have hb : Leaves anbncnRules (.nonterminal 1) x [] ↔
      ∃ n, x = List.replicate n 1 ++ List.replicate n 2 ++ [] :=
    leaves_balanced rfl (by decide) (by simp)
  simp only [List.append_nil] at hb
  constructor
  · rintro ⟨z, h, hm⟩
    obtain rfl := matches_end.mp hm
    exact hb.mp h
  · exact fun h => ⟨[], hb.mpr h, matches_end.mpr rfl⟩

private theorem run_length {a : Fin 3} {m n : ℕ} (hx : x.head? ≠ some a) (hy : y.head? ≠ some a)
    (h : List.replicate m a ++ x = List.replicate n a ++ y) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (hx (by rw [List.replicate_succ] at h; rw [show x = _ from h]; rfl)).elim
  | succ m ih =>
    cases n with
    | zero => exact (hy (by rw [List.replicate_succ] at h; rw [show y = _ from h.symm]; rfl)).elim
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact congrArg Nat.succ (ih h)

private theorem matches_tail (n : ℕ) (y : List (Fin 3)) (h₀ : y.head? ≠ some 0)
    (h₁ : y.head? ≠ some 1) :
    Matches anbncnRules
        (.seq (.star (.terminal 0))
          (.seq (.nonterminal 1) (.not (Expr.terminalChoice [0, 1, 2]))))
        (List.replicate n 0 ++ List.replicate n 1 ++ y) ↔ y = List.replicate n 2 := by
  have h : (List.replicate n 1 ++ y).head? ≠ some 0 := by
    cases n with
    | zero => exact h₀
    | succ n => rw [List.replicate_succ]; exact fun e => absurd (Option.some.inj e) (by decide)
  rw [List.append_assoc, matches_after (leaves_star n h), matches_last_block]
  constructor
  · rintro ⟨m, he⟩
    have hc : (List.replicate m (2 : Fin 3)).head? ≠ some 1 := by
      cases m <;> simp [List.replicate_succ]
    obtain rfl := run_length h₁ hc he
    exact List.append_cancel_left he
  · rintro rfl
    exact ⟨n, rfl⟩

end ThreeLetters

/-- **Parsing expression languages include languages that are not context-free.** Over the
terminals $a$, $b$ and $c$ (`0`, `1` and `2` of `Fin 3`), the grammar with the rules
$$A \leftarrow a A b / \varepsilon, \qquad B \leftarrow b B c / \varepsilon, \qquad
D \leftarrow \&(A\,!(a / b))\;a^*\,B\;!.$$
and the start expression $D$ (`anbncnGrammar`) recognizes $\{a^n b^n c^n \mid n \ge 0\}$
(`Cslib.Language.anbncnLang`). The predicate $\&(A\,!(a / b))$ succeeds exactly on the inputs
that begin with $a^n b^n$, for some $n \ge 0$, followed by neither $a$ nor $b$, and on such an input
$a^n b^n y$ the expression $a^* B\,!.$ succeeds exactly when $y$ is $c^n$. As $a^n b^n c^n$ is not
context-free, the class of parsing expression languages includes languages that are not
context-free.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§3.4)][ford2004parsing], the theorem that the class of parsing expression languages includes
non-context-free languages, whose proof gives a grammar for $a^n b^n c^n$. The source's grammar
has the predicate $\&(A\,!b)$, which also accepts the input $a$; the grammar here corrects it to
$\&(A\,!(a / b))$. The source does not prove that its grammar recognizes $a^n b^n c^n$. -/
theorem anbncnGrammar_language :
    (∀ x : List (Fin 3),
      Matches anbncnRules pegAnd(.seq (.nonterminal 0) (.not (.choice (.terminal 0) (.terminal 1))))
          x ↔
        ∃ (n : ℕ) (y : List (Fin 3)), x = List.replicate n 0 ++ List.replicate n 1 ++ y ∧
          y.head? ≠ some 0 ∧ y.head? ≠ some 1) ∧
    (∀ (n : ℕ) (y : List (Fin 3)), y.head? ≠ some 0 → y.head? ≠ some 1 →
      (Matches anbncnRules
          (.seq (.star (.terminal 0))
            (.seq (.nonterminal 1) (.not (Expr.terminalChoice [0, 1, 2]))))
          (List.replicate n 0 ++ List.replicate n 1 ++ y) ↔
        y = List.replicate n 2)) ∧
    anbncnGrammar.language = Cslib.Language.anbncnLang ∧
    ∃ L : Language (Fin 3), IsParsingExpressionLanguage L ∧ ¬ L.IsContextFree := by
  refine ⟨matches_first_block, matches_tail, ?_⟩
  suffices hl : anbncnGrammar.language = Cslib.Language.anbncnLang from
    ⟨hl, _, hl ▸ anbncnGrammar.isParsingExpressionLanguage_language,
      Cslib.Language.anbncnLang_not_isContextFree⟩
  refine Language.ext fun x => ?_
  have start : x ∈ anbncnGrammar.language ↔ Matches anbncnRules (anbncnRules 2) x := by
    refine Grammar.mem_language_iff.trans (Iff.trans ?_ (matches_iff anbncnGrammar _ x).symm)
    constructor
    · rintro ⟨_, _, h⟩
      cases h with | nonterminal h => exact ⟨_, _, h⟩
    · rintro ⟨_, _, h⟩
      exact ⟨_, _, .nonterminal h⟩
  let test : Expr (Fin 3) (Fin 3) :=
    .seq (.nonterminal 0) (.not (.choice (.terminal 0) (.terminal 1)))
  let rest : Expr (Fin 3) (Fin 3) :=
    .seq (.star (.terminal 0)) (.seq (.nonterminal 1) (.not (Expr.terminalChoice [0, 1, 2])))
  refine start.trans ((matches_and_seq anbncnGrammar (a := test) (b := rest)).trans ?_)
  have first := (matches_and anbncnGrammar (a := test) (w := x)).symm.trans (matches_first_block x)
  constructor
  · rintro ⟨ht, hr⟩
    obtain ⟨n, y, rfl, h₀, h₁⟩ := first.mp ht
    exact ⟨n, by rw [(matches_tail n y h₀ h₁).mp hr]⟩
  · rintro ⟨n, rfl⟩
    have h₀ : (List.replicate n (2 : Fin 3)).head? ≠ some 0 := by
      cases n <;> simp [List.replicate_succ]
    have h₁ : (List.replicate n (2 : Fin 3)).head? ≠ some 1 := by
      cases n <;> simp [List.replicate_succ]
    exact ⟨first.mpr ⟨n, _, rfl, h₀, h₁⟩, (matches_tail n _ h₀ h₁).mpr rfl⟩

end Cslib.PEG
