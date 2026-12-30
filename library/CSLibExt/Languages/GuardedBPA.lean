/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.GreibachNormalForm
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Mathlib.Data.Finset.Union

/-!
# Guarded Basic Process Algebra in Greibach normal form

Each action replaces the first process variable with a word. The resulting labelled
transition system uses CSLib's homogeneous simulation and similarity on words.
-/

@[expose] public section

namespace Cslib

/-- A finite guarded Basic Process Algebra specification in Greibach normal form.
For each variable $X$ in the finite type $V$, the equation for $X$ offers a finite
nonempty set of actions from $A$, with one continuation word per action.
Different actions may share a word, which may be empty. The variable type may be empty.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for
Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>;
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.3.1, pp. 9–10, for the Greibach form,
transition rule and simulation relation (not read; unverified). -/
structure GuardedBPA (V A : Type*) [Finite V] where
  /-- The finite set of action labels offered by each variable. -/
  labels : V → Finset A
  /-- Each variable offers at least one action. -/
  nonempty : ∀ X, (labels X).Nonempty
  /-- The word following the given action in the equation for a variable. -/
  continuation : ∀ X, ↥(labels X) → List V

namespace GuardedBPA

variable {V A : Type*} [Finite V] (B : GuardedBPA V A)

/-- The transition system of a finite guarded BPA specification. States are finite words
of variables. The empty word has no transition. A word $Xq$ can take exactly the actions
$a$ offered by $X$, reaching $p_{X,a} q$, the continuation followed by the untouched suffix.
Concatenating the empty word with $q$ gives $q$, and concatenating $Xp$ with $q$ gives
$X(pq)$.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for
Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>;
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.3.1, pp. 9–10, for the Greibach form,
transition rule and simulation relation (not read; unverified). -/
def lts : LTS (List V) A where
  Tr
    | [], _, _ => False
    | X :: q, a, r => ∃ h : a ∈ B.labels X, r = B.continuation X ⟨a, h⟩ ++ q

/-- A relation on words of a finite guarded BPA specification is a simulation exactly
when, for each related pair $(Xp,q)$ and action $a$ of $X$, the right word $q$ can take
the same action to some $q'$ with $(p_{X,a}p,q')$ in the relation. There is no obligation
when the left word is empty.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for
Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>;
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.3.1, pp. 9–10, for the Greibach form,
transition rule and simulation relation (not read; unverified). -/
theorem isHomSimulation_iff (R : List V → List V → Prop) :
    B.lts.IsHomSimulation R ↔
      ∀ (X : V) (p q : List V), R (X :: p) q → ∀ a : ↥(B.labels X),
        ∃ q', B.lts.Tr q a.val q' ∧ R (B.continuation X a ++ p) q' := by
  constructor
  · intro h X p q hr a
    exact h hr a.val _ ⟨a.property, rfl⟩
  · intro h p q hr a p' step
    cases p with
    | nil => cases step
    | cons X p =>
      obtain ⟨ha, rfl⟩ := step
      exact h X p q hr ⟨a, ha⟩

private theorem greatest :
    IsGreatest {R | B.lts.IsHomSimulation R} B.lts.HomSimilarity := by
  constructor
  · intro p q related a p' step
    obtain ⟨R, h, sim⟩ := related
    obtain ⟨q', move, h'⟩ := sim h a p' step
    exact ⟨q', move, R, h', sim⟩
  · exact fun R sim p q h => ⟨R, h, sim⟩

/-- In any finite guarded BPA specification the empty word is simulated by every word.
The greatest simulation contains $(\varepsilon,q)$ for every $q$.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for
Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>;
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.3.1, pp. 9–10, for the Greibach form,
transition rule and simulation relation (not read; unverified). -/
theorem nil_homSimilarity (q : List V) : B.lts.HomSimilarity [] q := by
  have h : B.lts.IsHomSimulation (fun p _ => p = []) := by
    rw [B.isHomSimulation_iff]
    intro X p q he
    cases he
  exact (B.greatest.2 h) [] q rfl

/-- In a finite guarded BPA specification a word admits a transition exactly when it is
nonempty. Each variable offers a nonempty set of actions. -/
theorem exists_tr_iff (p : List V) : (∃ a q, B.lts.Tr p a q) ↔ p ≠ [] := by
  cases p with
  | nil => exact iff_of_false (fun ⟨_, _, h⟩ => h) (fun h => h rfl)
  | cons X p =>
    obtain ⟨a, ha⟩ := B.nonempty X
    exact iff_of_true ⟨a, _, ha, rfl⟩ (List.cons_ne_nil _ _)

/-- In a finite guarded BPA specification the empty word can simulate a word $p$ if and
only if $p$ itself is empty. -/
theorem homSimilarity_nil_iff (p : List V) : B.lts.HomSimilarity p [] ↔ p = [] := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨a, q, step⟩ := (B.exists_tr_iff p).mpr hn
    obtain ⟨_, move, _⟩ := B.greatest.1 h a q step
    cases move
  · rintro rfl
    exact B.nil_homSimilarity []

section Grammar

variable {N : Type} [Finite N] (S : GuardedBPA N A)

/-- The context-free grammar of a guarded BPA specification with a chosen initial variable.
Variables are nonterminals. Each action at a variable gives a production from that variable
to the action as a terminal followed by the continuation as nonterminals. -/
noncomputable abbrev toGrammar (initial : N) : ContextFreeGrammar A where
  NT := N
  initial := initial
  rules := by
    classical
    letI := Fintype.ofFinite N
    exact Finset.univ.biUnion fun X => (S.labels X).attach.image fun a =>
      ⟨X, Symbol.terminal a.val :: (S.continuation X a).map Symbol.nonterminal⟩

private theorem mem_rules (initial : N) (r : ContextFreeRule A N) :
    r ∈ (S.toGrammar initial).rules ↔
      ∃ (X : N) (a : ↥(S.labels X)),
        (⟨X, Symbol.terminal a.val :: (S.continuation X a).map Symbol.nonterminal⟩ :
          ContextFreeRule A N) = r := by
  classical
  simp only [toGrammar, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
    Finset.mem_attach, true_and]

/-- For any initial variable the grammar of a guarded BPA specification is in Greibach
normal form. Every production begins with a terminal, even for an empty continuation. -/
theorem isGreibachNormalForm_toGrammar (initial : N) :
    Language.IsGreibachNormalForm (S.toGrammar initial) := by
  constructor
  · intro r hr
    obtain ⟨X, a, rfl⟩ := (S.mem_rules initial r).mp hr
    exact Or.inr ⟨a.val, S.continuation X a, rfl⟩
  · right
    intro r hr
    obtain ⟨X, a, rfl⟩ := (S.mem_rules initial r).mp hr
    exact List.cons_ne_nil _ _

/-- For a guarded BPA specification with any initial variable, a word $p$ takes an action
$a$ to $q$ exactly when one grammar step rewrites the nonterminals of $p$ to the terminal
$a$ followed by the nonterminals of $q$. -/
theorem tr_iff_produces (initial : N) (p : List N) (a : A) (q : List N) :
    S.lts.Tr p a q ↔ (S.toGrammar initial).Produces (p.map Symbol.nonterminal)
      (Symbol.terminal a :: q.map Symbol.nonterminal) := by
  constructor
  · cases p with
    | nil => exact False.elim
    | cons X p =>
      rintro ⟨h, rfl⟩
      refine ⟨_, (S.mem_rules initial _).mpr ⟨X, ⟨a, h⟩, rfl⟩, ?_⟩
      rw [List.map_append]
      exact ContextFreeRule.Rewrites.head _
  · rintro ⟨r, hr, h⟩
    obtain ⟨X, b, rfl⟩ := (S.mem_rules initial r).mp hr
    obtain ⟨u, v, hp, hq⟩ := h.exists_parts
    cases p with
    | nil => simp at hp
    | cons Y p =>
      cases u with
      | cons z u =>
        have hz := (List.cons.inj hp).1
        have ha := (List.cons.inj hq).1
        cases hz.trans ha.symm
      | nil =>
        simp only [List.nil_append, List.cons_append, List.map_cons, List.cons.injEq,
          Symbol.nonterminal.injEq, Symbol.terminal.injEq] at hp hq
        obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨rfl, he⟩ := hq
        refine ⟨b.property, ?_⟩
        apply List.map_injective_iff.mpr (show Function.Injective
          (Symbol.nonterminal : N → Symbol A N) from fun _ _ h => Symbol.nonterminal.inj h)
        rw [List.map_append]
        exact he

end Grammar

end GuardedBPA

end Cslib
