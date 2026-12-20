/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Reduced
public import Mathlib.Order.FixedPoints

/-!
# NULLABLE, FIRST, FOLLOW and predictive parsing tables

For a context-free grammar `g` with initial nonterminal `S`, this module defines the sets
`NULLABLE`, `FIRST(X)` and `FOLLOW(X)` of the symbols `X` of `g` as least fixed points
(`OrderHom.lfp`) of their defining inclusions, and the predictive parsing table built from
them. It proves that these least fixed points agree with the derivation-based definitions:
`NULLABLE` and `FIRST` for every grammar, `FOLLOW` for every grammar whose nonterminals are all
reachable from `S`.

* `FIRST` sets contain terminals only; nullability is recorded by `NULLABLE`.
* The end of the input is a terminal `$` taken as a parameter. An end marker
  (`Cslib.Language.IsEndMarker`) is such a terminal that occurs in no production, so that `S$`
  is the sentential form `[S, $]`. `FOLLOW` sets and the columns of the table range over all
  terminals, `$` included.
* A grammar is reduced (`Cslib.Language.IsTrim`) when every nonterminal is reachable from `S`
  and derives some terminal word. This is not `Cslib.Language.IsReduced`, which forbids empty
  and unit productions.

## Main definitions

* `Cslib.Language.IsReachable`, `Cslib.Language.IsProductive`, `Cslib.Language.IsTrim`:
  reachable and productive nonterminals, reduced grammars.
* `Cslib.Language.IsEndMarker`: end markers.
* `Cslib.Language.nullableSet`, `Cslib.Language.firstSet`, `Cslib.Language.followSet`:
  `NULLABLE`, `FIRST` and `FOLLOW` as least fixed points; `Cslib.Language.firstOfForm`: `FIRST`
  of a sentential form.
* `Cslib.Language.predictiveTable`, `Cslib.Language.IsConflictFree`: the predictive parsing
  table and the absence of conflicts in it.

## Main results

* `Cslib.Language.mem_nullableSet_iff`: `X ∈ NULLABLE ↔ X ⇒* ε`.
* `Cslib.Language.mem_firstSet_iff`: `a ∈ FIRST(X) ↔ X ⇒* aβ` for some `β`.
* `Cslib.Language.mem_followSet_iff`: if every nonterminal is reachable,
  `a ∈ FOLLOW(X) ↔ S$ ⇒* αXaβ` for some `α` and `β`.

## References

* S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
  *ITP 2019*, LIPIcs 141, 2019
-/

@[expose] public section

namespace Cslib.Language

variable {T : Type*}

/-! ### Reduced grammars and end markers -/

/-- **Reachable nonterminal.** A nonterminal $A$ of a context-free grammar $g$ with initial
nonterminal $S$ is reachable when $S \Rightarrow^* \alpha A \beta$ in $g$, in zero or more
rewriting steps, for some sentential forms $\alpha$ and $\beta$.

Source: derived here. -/
def IsReachable (g : ContextFreeGrammar T) (A : g.NT) : Prop :=
  ∃ α β : List (Symbol T g.NT),
    g.Derives [Symbol.nonterminal g.initial] (α ++ [Symbol.nonterminal A] ++ β)

/-- **Productive nonterminal.** A nonterminal $A$ of a context-free grammar $g$ is productive
when it derives some terminal word: $A \Rightarrow^* w$ in $g$ for some word $w$ of terminals.

Source: derived here. -/
def IsProductive (g : ContextFreeGrammar T) (A : g.NT) : Prop :=
  ∃ w : List T, w ∈ languageFrom g A

/-- **Reduced (trim) grammar.** A context-free grammar $g$ with initial nonterminal $S$ is
reduced when every nonterminal $A$ of $g$ is reachable from $S$, that is
$S \Rightarrow^* \alpha A \beta$ for some sentential forms $\alpha$ and $\beta$, and derives some
terminal word, that is $A \Rightarrow^* w$ for some word $w$ of terminals.

Source: derived here. -/
def IsTrim (g : ContextFreeGrammar T) : Prop :=
  ∀ A : g.NT, IsReachable g A ∧ IsProductive g A

/-- **End marker.** A terminal $\$$ is an end marker for a context-free grammar $g$ when it
occurs in the right-hand side of no production of $g$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Sections 2.2 and 2.3, where the end of the input is a lookahead
symbol $\mathrm{EOF}$ outside the terminals of the grammar. -/
def IsEndMarker (g : ContextFreeGrammar T) (eof : T) : Prop :=
  ∀ r ∈ g.rules, Symbol.terminal eof ∉ r.output

/-! ### NULLABLE -/

/-- **The NULLABLE operator.** For a context-free grammar $g$, the map sending a set $N$ of
symbols of $g$ to the set of nonterminals $A$ such that $g$ has a production
$A \to Y_1 \cdots Y_n$, with $n \ge 0$, whose symbols $Y_1, \dots, Y_n$ all lie in $N$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3 and Figure 2. -/
def nullableStep (g : ContextFreeGrammar T) (N : Set (Symbol T g.NT)) : Set (Symbol T g.NT) :=
  {X | ∃ r ∈ g.rules, X = Symbol.nonterminal r.input ∧ ∀ Y ∈ r.output, Y ∈ N}

theorem nullableStep_monotone (g : ContextFreeGrammar T) : Monotone (nullableStep g) := by
  rintro N N' hN X ⟨r, hr, hX, hY⟩
  exact ⟨r, hr, hX, fun Y hYr ↦ hN (hY Y hYr)⟩

/-- **NULLABLE.** For a context-free grammar $g$, $\mathrm{NULLABLE}$ is the least fixed point of
the NULLABLE operator in the complete lattice of sets of symbols of $g$ ordered by inclusion:
the least set $N$ of symbols of $g$ such that $A \in N$ for every production
$A \to Y_1 \cdots Y_n$ of $g$, with $n \ge 0$, whose symbols $Y_1, \dots, Y_n$ all lie in $N$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3 and Figure 2. -/
def nullableSet (g : ContextFreeGrammar T) : Set (Symbol T g.NT) :=
  OrderHom.lfp ⟨nullableStep g, nullableStep_monotone g⟩

section Nullable

variable {g : ContextFreeGrammar T}

theorem nullableStep_nullableSet : nullableStep g (nullableSet g) = nullableSet g :=
  OrderHom.map_lfp ⟨nullableStep g, nullableStep_monotone g⟩

theorem nullableSet_subset {N : Set (Symbol T g.NT)} (h : nullableStep g N ⊆ N) :
    nullableSet g ⊆ N :=
  OrderHom.lfp_le _ h

theorem nonterminal_mem_nullableSet {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    (h : ∀ Y ∈ r.output, Y ∈ nullableSet g) : Symbol.nonterminal r.input ∈ nullableSet g := by
  rw [← nullableStep_nullableSet]
  exact ⟨r, hr, rfl, h⟩

@[simp]
theorem terminal_notMem_nullableSet (a : T) : Symbol.terminal a ∉ nullableSet g := by
  intro h
  have hsub : nullableSet g ⊆ {X | ∃ A, X = Symbol.nonterminal A} :=
    nullableSet_subset fun X ⟨r, _, hX, _⟩ ↦ ⟨r.input, hX⟩
  obtain ⟨A, hA⟩ := hsub h
  cases hA

theorem derives_nil_of_forall_derives_nil {α : List (Symbol T g.NT)}
    (h : ∀ Y ∈ α, g.Derives [Y] []) : g.Derives α [] := by
  induction α with
  | nil => rfl
  | cons Y α ih =>
    simpa using derives_append (h Y List.mem_cons_self)
      (ih fun Z hZ ↦ h Z (List.mem_cons_of_mem Y hZ))

theorem derives_nil_of_mem_nullableSet {X : Symbol T g.NT} (hX : X ∈ nullableSet g) :
    g.Derives [X] [] := by
  have hsub : nullableSet g ⊆ {X | g.Derives [X] []} := by
    refine nullableSet_subset ?_
    rintro X ⟨r, hr, rfl, hY⟩
    exact ContextFreeGrammar.Produces.trans_derives ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      (derives_nil_of_forall_derives_nil hY)
  exact hsub hX

private theorem forall_mem_nullableSet_of_yields {α : List (Symbol T g.NT)} {w : List T}
    (h : Yields g α w) (hw : w = []) : ∀ Y ∈ α, Y ∈ nullableSet g := by
  induction h with
  | nil => simp
  | terminal a _ _ => simp at hw
  | nonterminal hr _ _ ihout ihrest =>
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.mp hw
    intro Y hY
    rcases List.mem_cons.mp hY with rfl | hY
    · exact nonterminal_mem_nullableSet hr (ihout h₁)
    · exact ihrest h₂ Y hY

theorem forall_mem_nullableSet_iff (α : List (Symbol T g.NT)) :
    (∀ Y ∈ α, Y ∈ nullableSet g) ↔ g.Derives α [] :=
  ⟨fun h ↦ derives_nil_of_forall_derives_nil fun Y hY ↦ derives_nil_of_mem_nullableSet (h Y hY),
    fun h ↦ forall_mem_nullableSet_of_yields (yields_of_derives (w := []) h) rfl⟩

/-- **NULLABLE agrees with derivations of the empty word.** For every context-free grammar $g$
and every symbol $X$ of $g$, terminal or nonterminal, $X$ lies in $\mathrm{NULLABLE}$, the least
fixed point of its defining inclusions, if and only if $X \Rightarrow^* \varepsilon$ in $g$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3, which describes a nullable symbol informally as one
that can derive the empty word and defines $\mathrm{NULLABLE}$ by the rules of Figure 2; that
these rules give exactly the symbols deriving the empty word is derived here. -/
theorem mem_nullableSet_iff (X : Symbol T g.NT) : X ∈ nullableSet g ↔ g.Derives [X] [] := by
  simpa using forall_mem_nullableSet_iff (g := g) [X]

theorem nonterminal_mem_nullableSet_iff (A : g.NT) :
    Symbol.nonterminal A ∈ nullableSet g ↔ Nullable g A := by
  rw [mem_nullableSet_iff]
  exact Iff.rfl

end Nullable

/-! ### FIRST -/

/-- **The FIRST operator.** For a context-free grammar $g$, the map sending an assignment $F$ of a
set of terminals to each symbol of $g$ to the assignment whose value at a symbol $X$ is the set
of terminals $a$ such that $X = a$, or $X$ is a nonterminal $A$ and $g$ has a production
$A \to Y_1 \cdots Y_n$ with $Y_1, \dots, Y_{i-1} \in \mathrm{NULLABLE}$ and $a \in F(Y_i)$ for
some $i$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3 and Figure 3. -/
def firstStep (g : ContextFreeGrammar T) (F : Symbol T g.NT → Set T) (X : Symbol T g.NT) :
    Set T :=
  {a | X = Symbol.terminal a ∨ ∃ r ∈ g.rules, X = Symbol.nonterminal r.input ∧
    ∃ (p : List (Symbol T g.NT)) (Y : Symbol T g.NT) (q : List (Symbol T g.NT)),
      r.output = p ++ Y :: q ∧ (∀ Z ∈ p, Z ∈ nullableSet g) ∧ a ∈ F Y}

theorem firstStep_monotone (g : ContextFreeGrammar T) : Monotone (firstStep g) := by
  intro F F' hF X a ha
  rcases ha with ha | ⟨r, hr, hX, p, Y, q, hout, hp, haY⟩
  · exact Or.inl ha
  · exact Or.inr ⟨r, hr, hX, p, Y, q, hout, hp, hF Y haY⟩

/-- **FIRST.** For a context-free grammar $g$, $\mathrm{FIRST}$ assigns to each symbol $X$ of $g$
a set $\mathrm{FIRST}(X)$ of terminals. It is the least fixed point of the FIRST operator in the
complete lattice of such assignments ordered pointwise by inclusion: the least assignment $F$
such that $a \in F(a)$ for every terminal $a$, and $F(Y_i) \subseteq F(A)$ for every production
$A \to Y_1 \cdots Y_n$ of $g$ and every $i$ with $Y_1, \dots, Y_{i-1} \in \mathrm{NULLABLE}$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3 and Figure 3. -/
def firstSet (g : ContextFreeGrammar T) : Symbol T g.NT → Set T :=
  OrderHom.lfp ⟨firstStep g, firstStep_monotone g⟩

/-- **FIRST of a sentential form.** For a context-free grammar $g$ and a sentential form
$\alpha = Y_1 \cdots Y_n$ of $g$, $\mathrm{FIRST}(\alpha)$ is the set of terminals $a$ such that
$a \in \mathrm{FIRST}(Y_i)$ for some $i$ with $Y_1, \dots, Y_{i-1} \in \mathrm{NULLABLE}$. It is
a set of terminals and never records the empty word.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3 and Figure 3 (rule FirstGamma). -/
def firstOfForm (g : ContextFreeGrammar T) (α : List (Symbol T g.NT)) : Set T :=
  {a | ∃ (p : List (Symbol T g.NT)) (Y : Symbol T g.NT) (q : List (Symbol T g.NT)),
    α = p ++ Y :: q ∧ (∀ Z ∈ p, Z ∈ nullableSet g) ∧ a ∈ firstSet g Y}

section First

variable {g : ContextFreeGrammar T}

theorem firstStep_firstSet : firstStep g (firstSet g) = firstSet g :=
  OrderHom.map_lfp ⟨firstStep g, firstStep_monotone g⟩

theorem firstSet_le {F : Symbol T g.NT → Set T} (h : firstStep g F ≤ F) : firstSet g ≤ F :=
  OrderHom.lfp_le _ h

theorem firstSet_terminal (b : T) : firstSet g (Symbol.terminal b) = {b} := by
  apply Set.Subset.antisymm
  · have hle : firstSet g ≤ fun X ↦ {a | ∀ c, X = Symbol.terminal c → a = c} := by
      refine firstSet_le ?_
      rintro X a (rfl | ⟨r, -, rfl, -⟩) c hc
      · exact Symbol.terminal.inj hc
      · cases hc
    exact fun a ha ↦ hle _ ha b rfl
  · rintro a rfl
    rw [← firstStep_firstSet]
    exact Or.inl rfl

theorem mem_firstSet_of_mem_firstOfForm {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {a : T}
    (ha : a ∈ firstOfForm g r.output) : a ∈ firstSet g (Symbol.nonterminal r.input) := by
  rw [← firstStep_firstSet]
  exact Or.inr ⟨r, hr, rfl, ha⟩

@[simp]
theorem firstOfForm_nil : firstOfForm g [] = ∅ := by
  ext a
  simp [firstOfForm]

theorem mem_firstOfForm_cons {Y : Symbol T g.NT} {α : List (Symbol T g.NT)} {a : T} :
    a ∈ firstOfForm g (Y :: α) ↔
      a ∈ firstSet g Y ∨ (Y ∈ nullableSet g ∧ a ∈ firstOfForm g α) := by
  constructor
  · rintro ⟨p, Z, q, h, hp, ha⟩
    cases p with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact Or.inl ha
    | cons Z' p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact Or.inr ⟨hp _ List.mem_cons_self, p, Z, q, rfl,
        fun W hW ↦ hp W (List.mem_cons_of_mem _ hW), ha⟩
  · rintro (ha | ⟨hY, p, Z, q, rfl, hp, ha⟩)
    · exact ⟨[], Y, α, rfl, by simp, ha⟩
    · exact ⟨Y :: p, Z, q, rfl, List.forall_mem_cons.mpr ⟨hY, hp⟩, ha⟩

theorem mem_firstOfForm_append {α β : List (Symbol T g.NT)} {a : T} :
    a ∈ firstOfForm g (α ++ β) ↔
      a ∈ firstOfForm g α ∨ ((∀ Z ∈ α, Z ∈ nullableSet g) ∧ a ∈ firstOfForm g β) := by
  induction α with
  | nil => simp
  | cons Y α ih =>
    rw [List.cons_append, mem_firstOfForm_cons, ih, mem_firstOfForm_cons, List.forall_mem_cons]
    tauto

@[simp]
theorem firstOfForm_singleton (X : Symbol T g.NT) : firstOfForm g [X] = firstSet g X := by
  ext a
  simp [mem_firstOfForm_cons]

-- Rewriting a nonterminal by one of its productions only shrinks `FIRST` of a form.
theorem firstOfForm_rewrite_subset {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    (u v : List (Symbol T g.NT)) :
    firstOfForm g (u ++ r.output ++ v) ⊆ firstOfForm g (u ++ Symbol.nonterminal r.input :: v) := by
  intro a ha
  rw [List.append_assoc, mem_firstOfForm_append, mem_firstOfForm_append] at ha
  rw [mem_firstOfForm_append, mem_firstOfForm_cons]
  rcases ha with ha | ⟨hu, ha | ⟨hn, ha⟩⟩
  · exact Or.inl ha
  · exact Or.inr ⟨hu, Or.inl (mem_firstSet_of_mem_firstOfForm hr ha)⟩
  · exact Or.inr ⟨hu, Or.inr ⟨nonterminal_mem_nullableSet hr hn, ha⟩⟩

theorem exists_derives_of_mem_firstSet {X : Symbol T g.NT} {a : T} (ha : a ∈ firstSet g X) :
    ∃ β, g.Derives [X] (Symbol.terminal a :: β) := by
  have hle : firstSet g ≤ fun X ↦ {a | ∃ β, g.Derives [X] (Symbol.terminal a :: β)} := by
    refine firstSet_le ?_
    rintro X a (rfl | ⟨r, hr, rfl, p, Y, q, hout, hp, β, hβ⟩)
    · exact ⟨[], ContextFreeGrammar.Derives.refl _⟩
    · refine ⟨β ++ q, ContextFreeGrammar.Produces.trans_derives
        ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ ?_⟩
      rw [hout]
      simpa using derives_append ((forall_mem_nullableSet_iff p).mp hp) (hβ.append_right q)
  exact hle X ha

theorem exists_derives_of_mem_firstOfForm {α : List (Symbol T g.NT)} {a : T}
    (ha : a ∈ firstOfForm g α) : ∃ β, g.Derives α (Symbol.terminal a :: β) := by
  obtain ⟨p, Y, q, rfl, hp, ha⟩ := ha
  obtain ⟨β, hβ⟩ := exists_derives_of_mem_firstSet ha
  exact ⟨β ++ q, by
    simpa using derives_append ((forall_mem_nullableSet_iff p).mp hp) (hβ.append_right q)⟩

theorem mem_firstOfForm_of_derives {α β : List (Symbol T g.NT)} {a : T}
    (h : g.Derives α (Symbol.terminal a :: β)) : a ∈ firstOfForm g α := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact mem_firstOfForm_cons.mpr (Or.inl (by simp [firstSet_terminal]))
  | head hstep _ ih =>
    obtain ⟨r, hr, hrw⟩ := hstep
    obtain ⟨u, v, rfl, rfl⟩ := hrw.exists_parts
    simpa using firstOfForm_rewrite_subset hr u v ih

theorem mem_firstOfForm_iff (α : List (Symbol T g.NT)) (a : T) :
    a ∈ firstOfForm g α ↔ ∃ β, g.Derives α (Symbol.terminal a :: β) :=
  ⟨exists_derives_of_mem_firstOfForm, fun ⟨_, h⟩ ↦ mem_firstOfForm_of_derives h⟩

/-- **FIRST agrees with its derivation-based definition.** For every context-free grammar $g$,
every symbol $X$ of $g$, terminal or nonterminal, and every terminal $a$,
$a \in \mathrm{FIRST}(X)$, for $\mathrm{FIRST}$ the least fixed point of its defining inclusions,
if and only if $X \Rightarrow^* a \beta$ in $g$ for some sentential form $\beta$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3, which describes $\mathrm{FIRST}(X)$ informally as the
terminals that can begin a word, a sequence of terminals, derived from $X$, and defines it by the
rules of Figure 3. The characterization above, through derivations of sentential forms, is
derived here; it can differ from that informal description when some nonterminal derives no
word. -/
theorem mem_firstSet_iff (X : Symbol T g.NT) (a : T) :
    a ∈ firstSet g X ↔ ∃ β, g.Derives [X] (Symbol.terminal a :: β) := by
  rw [← firstOfForm_singleton, mem_firstOfForm_iff]

end First

/-! ### FOLLOW -/

/-- **The FOLLOW operator.** For a context-free grammar $g$ with initial nonterminal $S$ and a
terminal $\$$ marking the end of the input, the map sending an assignment $F$ of a set of
terminals to each symbol of $g$ to the assignment whose value at a symbol $X$ is the set of
terminals $a$ such that $X = S$ and $a = \$$, or $g$ has a production $A \to \alpha X \beta$
with $a \in \mathrm{FIRST}(\beta)$, or with every symbol of $\beta$ in $\mathrm{NULLABLE}$ and
$a \in F(A)$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3 and Figure 4, which state these rules for nonterminals
$X$. -/
def followStep (g : ContextFreeGrammar T) (eof : T) (F : Symbol T g.NT → Set T)
    (X : Symbol T g.NT) : Set T :=
  {a | (X = Symbol.nonterminal g.initial ∧ a = eof) ∨
    ∃ r ∈ g.rules, ∃ α β : List (Symbol T g.NT), r.output = α ++ X :: β ∧
      (a ∈ firstOfForm g β ∨
        ((∀ Z ∈ β, Z ∈ nullableSet g) ∧ a ∈ F (Symbol.nonterminal r.input)))}

theorem followStep_monotone (g : ContextFreeGrammar T) (eof : T) :
    Monotone (followStep g eof) := by
  intro F F' hF X a ha
  rcases ha with ha | ⟨r, hr, α, β, hout, hβ | ⟨hβ, hA⟩⟩
  · exact Or.inl ha
  · exact Or.inr ⟨r, hr, α, β, hout, Or.inl hβ⟩
  · exact Or.inr ⟨r, hr, α, β, hout, Or.inr ⟨hβ, hF _ hA⟩⟩

/-- **FOLLOW.** For a context-free grammar $g$ with initial nonterminal $S$ and a terminal $\$$
marking the end of the input, $\mathrm{FOLLOW}$ assigns to each symbol $X$ of $g$, terminal or
nonterminal, a set $\mathrm{FOLLOW}(X)$ of terminals, which may contain $\$$. It is the least
fixed point of the FOLLOW operator in the complete lattice of such assignments ordered pointwise
by inclusion: the least assignment $F$ such that $\$ \in F(S)$ and, for every production
$A \to \alpha X \beta$ of $g$, $\mathrm{FIRST}(\beta) \subseteq F(X)$, and
$F(A) \subseteq F(X)$ if every symbol of $\beta$ is in $\mathrm{NULLABLE}$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3 and Figure 4, which state these rules for nonterminals
$X$. -/
def followSet (g : ContextFreeGrammar T) (eof : T) : Symbol T g.NT → Set T :=
  OrderHom.lfp ⟨followStep g eof, followStep_monotone g eof⟩

section Follow

variable {g : ContextFreeGrammar T} {eof : T}

theorem followStep_followSet : followStep g eof (followSet g eof) = followSet g eof :=
  OrderHom.map_lfp ⟨followStep g eof, followStep_monotone g eof⟩

theorem followSet_le {F : Symbol T g.NT → Set T} (h : followStep g eof F ≤ F) :
    followSet g eof ≤ F :=
  OrderHom.lfp_le _ h

theorem eof_mem_followSet_initial : eof ∈ followSet g eof (Symbol.nonterminal g.initial) := by
  rw [← followStep_followSet]
  exact Or.inl ⟨rfl, rfl⟩

theorem mem_followSet_of_mem_firstOfForm {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    {α β : List (Symbol T g.NT)} {X : Symbol T g.NT} (hout : r.output = α ++ X :: β) {a : T}
    (ha : a ∈ firstOfForm g β) : a ∈ followSet g eof X := by
  rw [← followStep_followSet]
  exact Or.inr ⟨r, hr, α, β, hout, Or.inl ha⟩

theorem mem_followSet_of_mem_followSet {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    {α β : List (Symbol T g.NT)} {X : Symbol T g.NT} (hout : r.output = α ++ X :: β)
    (hβ : ∀ Z ∈ β, Z ∈ nullableSet g) {a : T}
    (ha : a ∈ followSet g eof (Symbol.nonterminal r.input)) : a ∈ followSet g eof X := by
  rw [← followStep_followSet]
  exact Or.inr ⟨r, hr, α, β, hout, Or.inr ⟨hβ, ha⟩⟩

private theorem exists_derives_of_mem_followSet (hg : ∀ A : g.NT, IsReachable g A)
    {X : Symbol T g.NT} {a : T} (ha : a ∈ followSet g eof X) :
    ∃ α β : List (Symbol T g.NT),
      g.Derives [Symbol.nonterminal g.initial, Symbol.terminal eof]
        (α ++ [X, Symbol.terminal a] ++ β) := by
  have hle : followSet g eof ≤ fun X ↦ {a | ∃ α β : List (Symbol T g.NT),
      g.Derives [Symbol.nonterminal g.initial, Symbol.terminal eof]
        (α ++ [X, Symbol.terminal a] ++ β)} := by
    refine followSet_le ?_
    rintro X a (⟨rfl, rfl⟩ | ⟨r, hr, α, β, hout, hfirst | ⟨hnull, μ, ν, hder⟩⟩)
    · exact ⟨[], [], by simpa using ContextFreeGrammar.Derives.refl _⟩
    · obtain ⟨μ, ν, hreach⟩ := hg r.input
      obtain ⟨γ, hγ⟩ := exists_derives_of_mem_firstOfForm hfirst
      refine ⟨μ ++ α, γ ++ (ν ++ [Symbol.terminal eof]), ?_⟩
      have h₁ : g.Derives [Symbol.nonterminal g.initial, Symbol.terminal eof]
          (μ ++ [Symbol.nonterminal r.input] ++ (ν ++ [Symbol.terminal eof])) := by
        simpa using hreach.append_right [Symbol.terminal eof]
      have h₂ := h₁.trans_produces
        ⟨r, hr, r.rewrites_of_exists_parts μ (ν ++ [Symbol.terminal eof])⟩
      have h₃ := (hγ.append_right (ν ++ [Symbol.terminal eof])).append_left (μ ++ α ++ [X])
      rw [hout] at h₂
      simpa using h₂.trans (by simpa using h₃)
    · refine ⟨μ ++ α, ν, ?_⟩
      have hder' : g.Derives [Symbol.nonterminal g.initial, Symbol.terminal eof]
          (μ ++ [Symbol.nonterminal r.input] ++ (Symbol.terminal a :: ν)) := by
        simpa using hder
      have h₂ := hder'.trans_produces
        ⟨r, hr, r.rewrites_of_exists_parts μ (Symbol.terminal a :: ν)⟩
      have h₃ := (((forall_mem_nullableSet_iff β).mp hnull).append_right
        (Symbol.terminal a :: ν)).append_left (μ ++ α ++ [X])
      rw [hout] at h₂
      simpa using (by simpa using h₂ : g.Derives _ _).trans (by simpa using h₃)
  exact hle X ha

private theorem append_append_eq_append_cons {β : Type*} {u m v α δ : List β} {X : β}
    (h : u ++ m ++ v = α ++ X :: δ) :
    (∃ u', u = α ++ X :: u' ∧ δ = u' ++ m ++ v) ∨
      (∃ m₁ m₂, m = m₁ ++ X :: m₂ ∧ α = u ++ m₁ ∧ δ = m₂ ++ v) ∨
        ∃ v', v = v' ++ X :: δ ∧ α = u ++ m ++ v' := by
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, rfl⟩ | ⟨c', h₁, h₂⟩
  · exact Or.inr (Or.inr ⟨a', rfl, rfl⟩)
  · rcases c' with _ | ⟨X', c'⟩
    · simp only [List.nil_append, List.append_nil] at h₁ h₂
      subst h₁ h₂
      exact Or.inr (Or.inr ⟨[], by simp, by simp⟩)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h₂
      rcases List.append_eq_append_iff.mp h₁ with ⟨a', rfl, rfl⟩ | ⟨c₂, rfl, h₃⟩
      · exact Or.inr (Or.inl ⟨a', c', rfl, rfl, rfl⟩)
      · rcases c₂ with _ | ⟨X'', c₂⟩
        · simp only [List.nil_append] at h₃
          subst h₃
          exact Or.inr (Or.inl ⟨[], c', by simp, by simp, rfl⟩)
        · obtain ⟨rfl, rfl⟩ := List.cons.inj h₃
          exact Or.inl ⟨c₂, by simp, by simp⟩

private theorem mem_followSet_of_derives {γ : List (Symbol T g.NT)}
    (h : g.Derives [Symbol.nonterminal g.initial, Symbol.terminal eof] γ) :
    ∀ (α δ : List (Symbol T g.NT)) (X : Symbol T g.NT) (a : T), γ = α ++ X :: δ →
      a ∈ firstOfForm g δ → a ∈ followSet g eof X := by
  induction h with
  | refl =>
    intro α δ X a hγ ha
    rcases α with _ | ⟨Y, _ | ⟨Y', α⟩⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hγ
      rw [mem_firstOfForm_cons, firstSet_terminal, firstOfForm_nil] at ha
      rcases ha with rfl | ⟨-, ha⟩
      · exact eof_mem_followSet_initial
      · exact ha.elim
    · obtain ⟨-, hγ⟩ := List.cons.inj hγ
      obtain ⟨rfl, rfl⟩ := List.cons.inj hγ
      simp at ha
    · simp at hγ
  | tail _ hstep ih =>
    intro α δ X a hγ ha
    obtain ⟨r, hr, hrw⟩ := hstep
    obtain ⟨u, v, rfl, rfl⟩ := hrw.exists_parts
    rcases append_append_eq_append_cons hγ with
      ⟨u', rfl, rfl⟩ | ⟨m₁, m₂, hout, rfl, rfl⟩ | ⟨v', rfl, rfl⟩
    · exact ih α (u' ++ Symbol.nonterminal r.input :: v) X a (by simp)
        (firstOfForm_rewrite_subset hr u' v ha)
    · rcases mem_firstOfForm_append.mp ha with ha | ⟨hnull, ha⟩
      · exact mem_followSet_of_mem_firstOfForm hr hout ha
      · exact mem_followSet_of_mem_followSet hr hout hnull
          (ih u v (Symbol.nonterminal r.input) a (by simp) ha)
    · exact ih (u ++ Symbol.nonterminal r.input :: v') δ X a (by simp) ha

/-- **FOLLOW agrees with its derivation-based definition.** Let $g$ be a context-free grammar
with initial nonterminal $S$ in which every nonterminal is reachable from $S$, and let $\$$ be any
terminal, marking the end of the input. For every symbol $X$ of $g$, terminal or nonterminal, and
every terminal $a$, possibly $\$$, $a \in \mathrm{FOLLOW}(X)$, for $\mathrm{FOLLOW}$ the least
fixed point of its defining inclusions, if and only if $S\$ \Rightarrow^* \alpha X a \beta$ in
$g$ for some sentential forms $\alpha$ and $\beta$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.3, which describes $\mathrm{FOLLOW}(X)$ informally as
the terminals that can appear immediately after a word, a sequence of terminals, derived from $X$,
and defines it by the rules of Figure 4. The characterization above, through derivations of
sentential forms from $S\$$, is derived here. -/
theorem mem_followSet_iff (hg : ∀ A : g.NT, IsReachable g A) (X : Symbol T g.NT) (a : T) :
    a ∈ followSet g eof X ↔ ∃ α β : List (Symbol T g.NT),
      g.Derives [Symbol.nonterminal g.initial, Symbol.terminal eof]
        (α ++ [X, Symbol.terminal a] ++ β) := by
  refine ⟨exists_derives_of_mem_followSet hg, fun ⟨α, β, h⟩ ↦ ?_⟩
  exact mem_followSet_of_derives h α (Symbol.terminal a :: β) X a (by simp)
    (mem_firstOfForm_cons.mpr (Or.inl (by simp [firstSet_terminal])))

end Follow

/-! ### The predictive parsing table -/

/-- **Predictive parsing table.** For a context-free grammar $g$ and a terminal $\$$ marking the
end of the input, the entry $M[A, a]$ of the predictive parsing table at a nonterminal $A$ and a
terminal $a$, possibly $\$$, is the set of productions $A \to \alpha$ of $g$ such that
$a \in \mathrm{FIRST}(\alpha)$, or every symbol of $\alpha$ is in $\mathrm{NULLABLE}$ and
$a \in \mathrm{FOLLOW}(A)$.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Sections 2.3 and 2.4, Figure 5 (the LOOKAHEAD relation). -/
def predictiveTable (g : ContextFreeGrammar T) (eof : T) (A : g.NT) (a : T) :
    Set (ContextFreeRule T g.NT) :=
  {r | r ∈ g.rules ∧ r.input = A ∧
    (a ∈ firstOfForm g r.output ∨
      ((∀ Z ∈ r.output, Z ∈ nullableSet g) ∧ a ∈ followSet g eof (Symbol.nonterminal A)))}

/-- **Conflict-free predictive parsing table.** For a context-free grammar $g$ and a terminal
$\$$ marking the end of the input, the predictive parsing table $M$ of $g$ has no conflicts when
every entry $M[A, a]$, for a nonterminal $A$ and a terminal $a$, contains at most one production.

Source: S. Lasser, C. Casinghino, K. Fisher and C. Roux, "A verified LL(1) parser generator",
*ITP 2019*, LIPIcs 141, 2019, Section 2.4. -/
def IsConflictFree (g : ContextFreeGrammar T) (eof : T) : Prop :=
  ∀ (A : g.NT) (a : T), (predictiveTable g eof A a).Subsingleton

end Cslib.Language
