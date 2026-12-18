/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Languages.ContextFree.Deterministic
import CSLibExt.Computability.Decidability.PCPBinary

/-!
# Observation consistency is undecidable for one-turn deterministic pushdown automata

Komenda and Masopust, *Hierarchical Supervisory Control Under Partial Observation: Normality*,
IEEE Trans. Automat. Control 68 (2023), 7286–7298 (arXiv:2203.01444v3, Theorem 19), show that
observation consistency of a prefix-closed language is undecidable when the language is given by a
one-turn deterministic pushdown automaton. The proof reduces the Post correspondence problem.

Pushdown automata `Cslib.Automata.PDA` carry their types of states and stack symbols, so they are
not inputs of computable functions. An instance of the problem is therefore given as concrete
data, `EncodedInstance`: a pushdown automaton with natural numbers as states, stack symbols and
input letters, listed by its finitely many transitions, together with a list of accepting states
and the lists of letters forming the alphabet, the high-level events and the observable events.
Since the problem is a promise problem (the input is promised to be a one-turn deterministic
pushdown automaton accepting a prefix-closed language), undecidability says that no predicate
decidable by a multi-stack machine agrees with observation consistency on all valid instances.

Only the observation-consistency half of the source's Theorem 19 is proved: the source's argument
for modified observation consistency does not cover the prefix-closed language it builds.

## Main definitions

* `proj`, `IsPrefixClosed`, `ObservationConsistent`: natural projections, prefix-closed languages
  and observation consistency.
* `acceptsByFinalState`, `IsOneTurn`: acceptance by final state and one-turn pushdown automata.
* `EncodedInstance`, with `EncodedInstance.toPDA`, `EncodedInstance.language` and
  `EncodedInstance.IsValid`: the encoded instances of the problem.

## Main results

* `not_tm2Decidable_observationConsistent`: no predicate decidable by a multi-stack machine agrees
  with observation consistency on all valid instances.

## Proof

The Post correspondence problem over the Booleans, undecidable by
`Cslib.Decidability.not_tm2Decidable_pcp_bool`, many-one reduces to the failure of observation
consistency on valid instances. The letters are the Booleans `0` and `1`, the branch markers
`◇ = 2` and `◇' = 3`, the end markers `@ = 4` and `# = 5`, and one letter for each domino, its
code shifted by `6`. For a list `P` of dominoes, the automaton accepts, by final state with every
state accepting, the words `◇` and `◇'` and the prefixes of the words `◇ i₁ ⋯ iₘ (t₁ ⋯ tₘ)ᴿ @` and
`◇' i₁ ⋯ iₘ (b₁ ⋯ bₘ)ᴿ #` with `m ≥ 1`, where `i₁, …, iₘ` are the letters of dominoes
`(t₁, b₁), …, (tₘ, bₘ)` of `P` and `ᴿ` is reversal. It has no `ε`-moves, is deterministic and is
one-turn: on each domino letter it pushes the reversed top or bottom of that domino, and then it
pops its stack against the Boolean letters. The high-level events are `0`, `1`, `@`, `#` and the
domino letters; the observable events are `0`, `1`, `◇`, `◇'` and the domino letters.

A solution of `P` with domino letters `i₁ ⋯ iₘ` and common top and bottom `w` gives the high-level
strings `x @` and `x #`, where `x = i₁ ⋯ iₘ wᴿ`, with the same high-level observable part `x`;
their only preimages start with `◇` and with `◇'`, so the language is not observation consistent.
Conversely, let `P` have no solution, and let `u, u'` be accepted words whose projections `t, t'`
onto the high-level events have the same high-level observable part. Call an accepted word
complete when it ends with its end marker; the high-level projection of an incomplete accepted
word consists of high-level observable events. If neither `u` nor `u'` is complete, then `t = t'`
and `u` serves as both preimages. If only `u'` is complete, then its prefix without the end marker
and `u'` itself serve, and symmetrically. Complete words `u, u'` have the same domino sequence,
which is not a solution, so they lie in the same branch and are equal.

Unlike the source, the branch marker comes first, so that the automaton knows which side of the
dominoes to push, and dominoes rather than their positions in `P` are the letters. The direction
from no solution to observation consistency chooses both preimages, as observation consistency
allows, instead of going through modified observation consistency as the source does.

## References

* [J. Komenda and T. Masopust, *Hierarchical Supervisory Control under Partial Observation:
  Normality* (Appendix A, Theorem 19)][komenda2023normality]
-/

@[expose] public section

namespace Cslib.SupervisoryControl.ObservationConsistency

open Cslib.Automata Cslib.Decidability

section Languages

variable {α : Type*} [DecidableEq α]

/-- **Natural projection.** For a finite set $A$ of letters, the projection $R : \Sigma^* \to
A^*$ deletes from a word every letter outside $A$, keeping the remaining letters in order. -/
def proj (A : Finset α) (w : List α) : List α :=
  w.filter fun a => a ∈ A

/-- **Prefix-closed language.** A language $L$ is prefix-closed when every prefix of a word of
$L$ again lies in $L$. -/
def IsPrefixClosed (L : Language α) : Prop :=
  ∀ w ∈ L, ∀ u : List α, u <+: w → u ∈ L

/-- **Observation consistency.** Let $\Sigma_{hi}$ be a set of high-level events and $\Sigma_o$
a set of observable events, let $Q$ be the projection onto $\Sigma_{hi}$, $P$ the projection
onto $\Sigma_o$, and $P_{hi}$ the projection onto $\Sigma_{hi} \cap \Sigma_o$. A language $L$ is
observation consistent when for all $t, t' \in Q(L)$ with $P_{hi}(t) = P_{hi}(t')$ there are
$s, s' \in L$ with $Q(s) = t$, $Q(s') = t'$ and $P(s) = P(s')$.
(Komenda and Masopust define this for prefix-closed languages $L$.) -/
def ObservationConsistent (hi o : Finset α) (L : Language α) : Prop :=
  ∀ t t' : List α, (∃ u ∈ L, proj hi u = t) → (∃ u' ∈ L, proj hi u' = t') →
    proj (hi ∩ o) t = proj (hi ∩ o) t' →
      ∃ s ∈ L, ∃ s' ∈ L, proj hi s = t ∧ proj hi s' = t' ∧ proj o s = proj o s'

end Languages

section Automata

variable {T σ Γ : Type*}

/-- **Language accepted by final state.** For a pushdown automaton $M$ and a set $F$ of
accepting states, the language accepted by final state consists of the words $w$ such that the
initial configuration of $M$ on $w$ derives, in zero or more steps, a configuration whose state
lies in $F$ and which has no remaining input; its stack contents are arbitrary. -/
def acceptsByFinalState (M : PDA T σ Γ) (F : Set σ) : Language T :=
  {w | ∃ c : PDA.Config T σ Γ, M.Derives (M.initConfig w) c ∧ c.input = [] ∧ c.state ∈ F}

/-- **One-turn pushdown automaton.** A pushdown automaton $M$ is one-turn when along every
computation from an initial configuration its stack first only grows and then only shrinks:
once a step has made the stack shorter, no later step makes it longer. Steps that keep the stack
height are allowed in both phases. -/
def IsOneTurn (M : PDA T σ Γ) : Prop :=
  ∀ (w : List T) (c₁ c₂ c₃ c₄ : PDA.Config T σ Γ),
    M.Derives (M.initConfig w) c₁ → PDA.Step M c₁ c₂ → M.Derives c₂ c₃ → PDA.Step M c₃ c₄ →
      c₂.stack.length < c₁.stack.length → c₄.stack.length ≤ c₃.stack.length

end Automata

/-- **Encoded instance of the observation-consistency problem.** A pushdown automaton whose states,
stack symbols and input letters are natural numbers, given by a list of transitions
$((q, a, \gamma), (q', u))$, meaning that in state $q$, reading the input option $a$ (a letter, or
none for an $\varepsilon$-move) with top stack symbol $\gamma$, it may move to state $q'$ and
replace $\gamma$ by the list $u$; together with a start state, an initial stack symbol, a list
of accepting states, and lists of letters forming the alphabet $\Sigma$, the high-level events
$\Sigma_{hi}$ and the observable events $\Sigma_o$. -/
structure EncodedInstance where
  /-- The transitions `((q, a, γ), (q', u))`. -/
  trans : List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ))
  /-- The start state. -/
  start : ℕ
  /-- The initial stack symbol. -/
  startStack : ℕ
  /-- The accepting states. -/
  accept : List ℕ
  /-- The letters of the alphabet `Σ`. -/
  alphabet : List ℕ
  /-- The high-level events `Σ_hi`. -/
  high : List ℕ
  /-- The observable events `Σ_o`. -/
  observable : List ℕ

namespace EncodedInstance

/-- **Encoded instances as tuples.** The bijection between encoded instances and tuples of their
transition list, start state, initial stack symbol, accepting states, alphabet, high-level events
and observable events. -/
def equivProd : EncodedInstance ≃
    List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ where
  toFun I := (I.trans, I.start, I.startStack, I.accept, I.alphabet, I.high, I.observable)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encoded instances are coded by natural numbers through their tuple of components. -/
instance instPrimcodable : Primcodable EncodedInstance :=
  Primcodable.ofEquiv _ equivProd

/-- **Pushdown automaton of an instance.** The pushdown automaton with states, stack symbols and
input letters in $\mathbb{N}$ whose transitions from state $q$ on input option $a$ with top
symbol $\gamma$ are the pairs $(q', u)$ with $((q, a, \gamma), (q', u))$ listed in the instance,
and whose start state and initial stack symbol are those of the instance. -/
def toPDA (I : EncodedInstance) : PDA ℕ ℕ ℕ where
  step q a γ := ((I.trans.filter fun e => e.1 = ((q, a), γ)).map Prod.snd).toFinset
  start := I.start
  startStack := I.startStack

/-- **Language of an instance.** The language accepted, by final state, by the pushdown automaton
of the instance with the listed accepting states. -/
def language (I : EncodedInstance) : Language ℕ :=
  acceptsByFinalState I.toPDA {q | q ∈ I.accept}

/-- **Valid instance.** An instance is valid when its pushdown automaton is finitely supported,
deterministic and one-turn, its language is prefix-closed and uses only letters of the alphabet
$\Sigma$, and the high-level and observable events are subsets of $\Sigma$. -/
def IsValid (I : EncodedInstance) : Prop :=
  I.toPDA.FinitelySupported ∧ I.toPDA.IsDeterministic ∧ IsOneTurn I.toPDA ∧
    IsPrefixClosed I.language ∧ (∀ w ∈ I.language, ∀ a ∈ w, a ∈ I.alphabet) ∧
    (∀ a ∈ I.high, a ∈ I.alphabet) ∧ ∀ a ∈ I.observable, a ∈ I.alphabet

end EncodedInstance

/-! ### General facts on encoded automata -/

private theorem mem_step_toPDA {I : EncodedInstance} {q : ℕ} {a : Option ℕ} {γ : ℕ}
    {y : ℕ × List ℕ} : y ∈ I.toPDA.step q a γ ↔ (((q, a), γ), y) ∈ I.trans := by
  simp only [EncodedInstance.toPDA, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, y'⟩, ⟨he, rfl⟩, rfl⟩
    exact he
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

private theorem finitelySupported_toPDA (I : EncodedInstance) : I.toPDA.FinitelySupported := by
  refine ⟨insert I.start (I.trans.map fun e => e.2.1).toFinset,
    insert I.startStack (I.trans.flatMap fun e => e.2.2).toFinset,
    (I.trans.filterMap fun e => e.1.1.2).toFinset, Finset.mem_insert_self _ _,
    Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro q _ opt γ _ y hy
    rw [mem_step_toPDA] at hy
    exact ⟨Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hy, rfl⟩)),
      fun γ' hγ' => Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, hy, hγ'⟩))⟩
  · intro q _ a ha γ _
    refine Finset.eq_empty_of_forall_notMem fun y hy => ha ?_
    rw [mem_step_toPDA] at hy
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hy, rfl⟩)

/-- A computation on the input `u ++ v` either consumes all of `u` at some point, or is mirrored
step by step by a computation on the input `u` alone. -/
private theorem derives_truncate {T σ Γ : Type*} {M : PDA T σ Γ} {c c' : PDA.Config T σ Γ}
    (h : M.Derives c c') (u v : List T) (hc : c.input = u ++ v) :
    ∃ c'' : PDA.Config T σ Γ, M.Derives ⟨c.state, u, c.stack⟩ c'' ∧
      (c''.input = [] ∨ c' = ⟨c''.state, c''.input ++ v, c''.stack⟩) := by
  induction h with
  | refl => exact ⟨_, .refl, .inr (by cases c; simp_all)⟩
  | tail _ hstep ih =>
    obtain ⟨c'', hd, hc'' | hb⟩ := ih
    · exact ⟨c'', hd, .inl hc''⟩
    · obtain ⟨q₀, w₀, s₀⟩ := c''
      cases hstep with
      | epsilon hm =>
        simp only [PDA.Config.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨_, hd.tail (.epsilon hm), .inr rfl⟩
      | consume hm =>
        simp only [PDA.Config.mk.injEq] at hb
        obtain ⟨rfl, hw, rfl⟩ := hb
        cases w₀ with
        | nil => exact ⟨_, hd, .inl rfl⟩
        | cons a' w₀ =>
          simp only [List.cons_append, List.cons.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨_, hd.tail (.consume hm), .inr rfl⟩

/-! ### The reduction from the Post correspondence problem -/

/-- The letter of a domino: its code shifted past the letters `0, …, 5`. -/
private def idxLetter (d : Post.Domino Bool) : ℕ := Encodable.encode d + 6

/-- The stack symbol of a Boolean letter; `0` is the bottom symbol. -/
private def stackSym (b : Bool) : ℕ := b.toNat + 1

/-- The branch marker: `2` for the branch of tops (`false`), `3` for the branch of bottoms. -/
private def markLetter (β : Bool) : ℕ := β.toNat + 2

/-- The end marker: `4` for the branch of tops, `5` for the branch of bottoms. -/
private def endLetter (β : Bool) : ℕ := β.toNat + 4

/-- Phase `k` of branch `β`: `0` after the marker, `1` while reading domino letters, `2` while
popping and `3` after the end marker. The start state is `0`. -/
private def stateOf (β : Bool) (k : ℕ) : ℕ := 2 * k + β.toNat + 1

/-- The top word (`β = false`) or the bottom word (`β = true`) of a domino. -/
private def side (β : Bool) (d : Post.Domino Bool) : List Bool := bif β then d.2 else d.1

/-- The stack symbols pushed on reading the letter of a domino. -/
private def pushed (β : Bool) (d : Post.Domino Bool) : List ℕ := (side β d).reverse.map stackSym

/-- The transitions of branch `β` that do not read a domino letter. -/
private def fixedTrans (β : Bool) : List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) :=
  (((0, some (markLetter β)), 0), (stateOf β 0, [0])) ::
    [1, 2].flatMap fun k => (((stateOf β k, some (endLetter β)), 0), (stateOf β 3, [0])) ::
      [false, true].map fun b => (((stateOf β k, some b.toNat), stackSym b), (stateOf β 2, []))

/-- The transitions of branch `β` that read the letter of the domino `d`. -/
private def idxTrans (β : Bool) (d : Post.Domino Bool) :
    List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) :=
  (((stateOf β 0, some (idxLetter d)), 0), (stateOf β 1, pushed β d ++ [0])) ::
    [0, 1, 2].map fun γ =>
      (((stateOf β 1, some (idxLetter d)), γ), (stateOf β 1, pushed β d ++ [γ]))

/-- The transitions of the automaton built from the list of dominoes `P`. -/
private def transitions (P : List (Post.Domino Bool)) :
    List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) :=
  [false, true].flatMap fun β => fixedTrans β ++ P.flatMap (idxTrans β)

/-- The instance built from the list of dominoes `P`. -/
private def pcpInstance (P : List (Post.Domino Bool)) : EncodedInstance where
  trans := transitions P
  start := 0
  startStack := 0
  accept := List.range 9
  alphabet := List.range 6 ++ P.map idxLetter
  high := [0, 1, 4, 5] ++ P.map idxLetter
  observable := [0, 1, 2, 3] ++ P.map idxLetter

private theorem stateOf_inj {β β' : Bool} {k k' : ℕ} :
    stateOf β k = stateOf β' k' ↔ β = β' ∧ k = k' := by
  unfold stateOf
  cases β <;> cases β' <;> simp <;> omega

private theorem stateOf_ne_zero (β : Bool) (k : ℕ) : stateOf β k ≠ 0 := by
  unfold stateOf
  omega

private theorem transitions_cases {P : List (Post.Domino Bool)}
    {x : ((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)} (h : x ∈ transitions P) :
    ∃ β : Bool, x = (((0, some (markLetter β)), 0), (stateOf β 0, [0])) ∨
      (∃ k, (k = 1 ∨ k = 2) ∧
        x = (((stateOf β k, some (endLetter β)), 0), (stateOf β 3, [0]))) ∨
      (∃ k b, (k = 1 ∨ k = 2) ∧
        x = (((stateOf β k, some b.toNat), stackSym b), (stateOf β 2, []))) ∨
      (∃ d ∈ P, x = (((stateOf β 0, some (idxLetter d)), 0), (stateOf β 1, pushed β d ++ [0]))) ∨
      (∃ d ∈ P, ∃ γ ≤ 2,
        x = (((stateOf β 1, some (idxLetter d)), γ), (stateOf β 1, pushed β d ++ [γ]))) := by
  simp only [transitions, fixedTrans, idxTrans, List.mem_flatMap, List.mem_append,
    List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at h
  obtain ⟨β, -, h⟩ := h
  refine ⟨β, ?_⟩
  rcases h with (rfl | ⟨k, hk, rfl | ⟨b, -, rfl⟩⟩) | ⟨d, hd, rfl | ⟨γ, hγ, rfl⟩⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨k, hk, rfl⟩)
  · exact .inr (.inr (.inl ⟨k, b, hk, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨d, hd, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨d, hd, γ, by omega, rfl⟩)))

private theorem notMem_transitions_none {P : List (Post.Domino Bool)} {q γ : ℕ}
    {y : ℕ × List ℕ} : (((q, none), γ), y) ∉ transitions P := by
  intro h
  obtain ⟨β, h | ⟨k, -, h⟩ | ⟨k, b, -, h⟩ | ⟨d, -, h⟩ | ⟨d, -, γ', -, h⟩⟩ :=
    transitions_cases h <;> simp at h

private theorem transitions_from_start {P : List (Post.Domino Bool)} {a γ q' : ℕ}
    {u : List ℕ} (h : (((0, some a), γ), (q', u)) ∈ transitions P) :
    ∃ β, a = markLetter β ∧ γ = 0 ∧ q' = stateOf β 0 ∧ u = [0] := by
  obtain ⟨β, h | ⟨k, -, h⟩ | ⟨k, b, -, h⟩ | ⟨d, -, h⟩ | ⟨d, -, γ', -, h⟩⟩ :=
    transitions_cases h <;> simp only [Prod.mk.injEq, Option.some.injEq] at h
  · exact ⟨β, h.1.1.2, h.1.2, h.2.1, h.2.2⟩
  all_goals exact absurd h.1.1.1.symm (stateOf_ne_zero _ _)

private theorem transitions_from_marked {P : List (Post.Domino Bool)} {β : Bool} {a γ q' : ℕ}
    {u : List ℕ} (h : (((stateOf β 0, some a), γ), (q', u)) ∈ transitions P) :
    ∃ d ∈ P, a = idxLetter d ∧ γ = 0 ∧ q' = stateOf β 1 ∧ u = pushed β d ++ [0] := by
  obtain ⟨β', h | ⟨k, hk, h⟩ | ⟨k, b, hk, h⟩ | ⟨d, hd, h⟩ | ⟨d, -, γ', -, h⟩⟩ :=
    transitions_cases h <;> simp only [Prod.mk.injEq, Option.some.injEq, stateOf_inj] at h
  · exact absurd h.1.1.1 (stateOf_ne_zero _ _)
  · exact absurd h.1.1.1.2 (by omega)
  · exact absurd h.1.1.1.2 (by omega)
  · obtain ⟨⟨⟨⟨rfl, -⟩, ha⟩, hγ⟩, hq, hu⟩ := h
    exact ⟨d, hd, ha, hγ, hq, hu⟩
  · exact absurd h.1.1.1.2 (by omega)

private theorem transitions_from_reading {P : List (Post.Domino Bool)} {β : Bool}
    {k a γ q' : ℕ} {u : List ℕ} (hk : k = 1 ∨ k = 2)
    (h : (((stateOf β k, some a), γ), (q', u)) ∈ transitions P) :
    (∃ b, a = b.toNat ∧ γ = stackSym b ∧ q' = stateOf β 2 ∧ u = []) ∨
      (a = endLetter β ∧ γ = 0 ∧ q' = stateOf β 3 ∧ u = [0]) ∨
      (k = 1 ∧ ∃ d ∈ P, a = idxLetter d ∧ γ ≤ 2 ∧ q' = stateOf β 1 ∧ u = pushed β d ++ [γ]) := by
  obtain ⟨β', h | ⟨k', -, h⟩ | ⟨k', b, -, h⟩ | ⟨d, hd, h⟩ | ⟨d, hd, γ', hγ', h⟩⟩ :=
    transitions_cases h <;> simp only [Prod.mk.injEq, Option.some.injEq, stateOf_inj] at h
  · exact absurd h.1.1.1 (stateOf_ne_zero _ _)
  · obtain ⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hγ⟩, hq, hu⟩ := h
    exact .inr (.inl ⟨ha, hγ, hq, hu⟩)
  · obtain ⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hγ⟩, hq, hu⟩ := h
    exact .inl ⟨b, ha, hγ, hq, hu⟩
  · exact absurd h.1.1.1.2 (by omega)
  · obtain ⟨⟨⟨⟨rfl, rfl⟩, ha⟩, rfl⟩, hq, hu⟩ := h
    exact .inr (.inr ⟨rfl, d, hd, ha, hγ', hq, hu⟩)

private theorem notMem_transitions_final {P : List (Post.Domino Bool)} {β : Bool} {a γ : ℕ}
    {y : ℕ × List ℕ} : (((stateOf β 3, some a), γ), y) ∉ transitions P := by
  intro h
  obtain ⟨β', h | ⟨k, hk, h⟩ | ⟨k, b, hk, h⟩ | ⟨d, -, h⟩ | ⟨d, -, γ', -, h⟩⟩ :=
    transitions_cases h <;> simp only [Prod.mk.injEq, Option.some.injEq, stateOf_inj] at h
  · exact stateOf_ne_zero _ _ h.1.1.1
  · exact absurd h.1.1.1.2 (by omega)
  · exact absurd h.1.1.1.2 (by omega)
  · exact absurd h.1.1.1.2 (by omega)
  · exact absurd h.1.1.1.2 (by omega)

private theorem toNat_injective : Function.Injective Bool.toNat :=
  Function.LeftInverse.injective Bool.ofNat_toNat

private theorem idxLetter_injective : Function.Injective idxLetter :=
  fun _ _ h => Encodable.encode_injective (by unfold idxLetter at h; omega)

private theorem stackSym_injective : Function.Injective stackSym :=
  fun _ _ h => toNat_injective (by unfold stackSym at h; omega)

private theorem markLetter_injective : Function.Injective markLetter :=
  fun _ _ h => toNat_injective (by unfold markLetter at h; omega)

private theorem endLetter_injective : Function.Injective endLetter :=
  fun _ _ h => toNat_injective (by unfold endLetter at h; omega)

private theorem six_le_idxLetter (d : Post.Domino Bool) : 6 ≤ idxLetter d :=
  Nat.le_add_left _ _

private theorem markLetter_bounds (β : Bool) : 2 ≤ markLetter β ∧ markLetter β < 4 := by
  have := Bool.toNat_lt β
  unfold markLetter
  omega

private theorem endLetter_bounds (β : Bool) : 4 ≤ endLetter β ∧ endLetter β < 6 := by
  have := Bool.toNat_lt β
  unfold endLetter
  omega

private theorem stackSym_ne_zero (b : Bool) : stackSym b ≠ 0 :=
  Nat.succ_ne_zero _

private theorem stackSym_le_two (b : Bool) : stackSym b ≤ 2 := by
  have := Bool.toNat_lt b
  unfold stackSym
  omega

/-! ### The reachable configurations -/

/-- Nonempty sequences of dominoes of `P`. -/
private def IsSeq (P s : List (Post.Domino Bool)) : Prop :=
  s ≠ [] ∧ ∀ d ∈ s, d ∈ P

/-- The tops (`β = false`) or the bottoms (`β = true`) of a sequence of dominoes. -/
private def sideWord (β : Bool) (s : List (Post.Domino Bool)) : List Bool :=
  s.flatMap (side β)

/-- The longest word of branch `β` for the sequence `s`, without its markers. -/
private def core (β : Bool) (s : List (Post.Domino Bool)) : List ℕ :=
  s.map idxLetter ++ (sideWord β s).reverse.map Bool.toNat

/-- The configurations, with state `q` and stack `stk`, that the automaton of `P` reaches after
reading the word `v`. -/
private def Reach (P : List (Post.Domino Bool)) (v : List ℕ) (q : ℕ) (stk : List ℕ) : Prop :=
  (v = [] ∧ q = 0 ∧ stk = [0]) ∨
  ∃ β, (v = [markLetter β] ∧ q = stateOf β 0 ∧ stk = [0]) ∨
    ∃ s, IsSeq P s ∧
      ((∃ k x y, (k = 1 ∧ x = [] ∨ k = 2) ∧ q = stateOf β k ∧ (sideWord β s).reverse = x ++ y ∧
          v = markLetter β :: s.map idxLetter ++ x.map Bool.toNat ∧
          stk = y.map stackSym ++ [0]) ∨
        (v = markLetter β :: core β s ++ [endLetter β] ∧ q = stateOf β 3 ∧ stk = [0]))

private theorem reach_step {P : List (Post.Domino Bool)} {v : List ℕ} {q γ : ℕ}
    {stk : List ℕ} {a q' : ℕ} {u : List ℕ} (h : Reach P v q (γ :: stk))
    (ht : (((q, some a), γ), (q', u)) ∈ transitions P) : Reach P (v ++ [a]) q' (u ++ stk) := by
  rcases h with ⟨rfl, rfl, hs⟩ | ⟨β, ⟨rfl, rfl, hs⟩ | ⟨s, hs, ⟨k, x, y, hkx, rfl, hxy, rfl, hstk⟩ |
    ⟨rfl, rfl, -⟩⟩⟩
  · obtain ⟨β, rfl, rfl, rfl, rfl⟩ := transitions_from_start ht
    obtain ⟨-, rfl⟩ := List.cons.inj hs
    exact .inr ⟨β, .inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨d, hd, rfl, rfl, rfl, rfl⟩ := transitions_from_marked ht
    obtain ⟨-, rfl⟩ := List.cons.inj hs
    refine .inr ⟨β, .inr ⟨[d], ⟨List.cons_ne_nil _ _, by simpa using hd⟩,
      .inl ⟨1, [], (side β d).reverse, .inl ⟨rfl, rfl⟩, rfl, by simp [sideWord], by simp,
        by simp [pushed]⟩⟩⟩
  · have hk : k = 1 ∨ k = 2 := by omega
    rcases transitions_from_reading hk ht with ⟨b, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, d, hd, rfl, hγ, rfl, rfl⟩
    · cases y with
      | nil => exact absurd (List.cons.inj hstk).1 (stackSym_ne_zero b)
      | cons b' y =>
        obtain ⟨hb, rfl⟩ := List.cons.inj hstk
        obtain rfl := stackSym_injective hb
        exact .inr ⟨β, .inr ⟨s, hs, .inl ⟨2, x ++ [b], y, .inr rfl, rfl, by simp [hxy], by simp,
          by simp⟩⟩⟩
    · cases y with
      | nil =>
        obtain ⟨-, rfl⟩ := List.cons.inj hstk
        refine .inr ⟨β, .inr ⟨s, hs, .inr ⟨?_, rfl, rfl⟩⟩⟩
        simp [core, hxy]
      | cons b' y => exact absurd (List.cons.inj hstk).1.symm (stackSym_ne_zero b')
    · obtain rfl : x = [] := hkx.elim And.right fun h => absurd h (by omega)
      rw [List.nil_append] at hxy
      subst hxy
      refine .inr ⟨β, .inr ⟨s ++ [d], ⟨by simp, fun d' hd' => ?_⟩,
        .inl ⟨1, [], (sideWord β (s ++ [d])).reverse, .inl ⟨rfl, rfl⟩, rfl, by simp, by simp, ?_⟩⟩⟩
      · rcases List.mem_append.mp hd' with h | h
        · exact hs.2 d' h
        · rw [List.mem_singleton.mp h]
          exact hd
      · rw [List.append_assoc, List.singleton_append, hstk]
        simp [sideWord, pushed, List.flatMap_append]
  · exact absurd ht notMem_transitions_final

private theorem reach_of_derives {P : List (Post.Domino Bool)} {w : List ℕ}
    {c : PDA.Config ℕ ℕ ℕ}
    (h : (pcpInstance P).toPDA.Derives ((pcpInstance P).toPDA.initConfig w) c) :
    ∃ v, w = v ++ c.input ∧ Reach P v c.state c.stack := by
  induction h with
  | refl => exact ⟨[], rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | tail _ hstep ih =>
    obtain ⟨v, hw, hr⟩ := ih
    cases hstep with
    | epsilon hm => exact absurd (mem_step_toPDA.mp hm) notMem_transitions_none
    | consume hm => exact ⟨v ++ [_], by simpa using hw, reach_step hr (mem_step_toPDA.mp hm)⟩

private theorem state_lt_of_reach {P : List (Post.Domino Bool)} {v : List ℕ} {q : ℕ}
    {stk : List ℕ} (h : Reach P v q stk) : q < 9 := by
  rcases h with ⟨-, rfl, -⟩ | ⟨β, ⟨-, rfl, -⟩ | ⟨s, -, ⟨k, x, y, hk, rfl, -⟩ | ⟨-, rfl, -⟩⟩⟩
  · omega
  all_goals
    have := Bool.toNat_lt β
    unfold stateOf
    omega

/-! ### Accepted words -/

private theorem mem_transitions_of_fixedTrans {P : List (Post.Domino Bool)} {β : Bool}
    {x : ((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)} (h : x ∈ fixedTrans β) : x ∈ transitions P :=
  List.mem_flatMap.mpr ⟨β, by cases β <;> simp, List.mem_append_left _ h⟩

private theorem mem_transitions_of_idxTrans {P : List (Post.Domino Bool)} {β : Bool}
    {d : Post.Domino Bool} {x : ((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)} (hd : d ∈ P)
    (h : x ∈ idxTrans β d) : x ∈ transitions P :=
  List.mem_flatMap.mpr ⟨β, by cases β <;> simp,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, h⟩)⟩

private theorem step_of_mem {P : List (Post.Domino Bool)} {q a γ q' : ℕ} {u w stk : List ℕ}
    (h : (((q, some a), γ), (q', u)) ∈ transitions P) :
    PDA.Step (pcpInstance P).toPDA ⟨q, a :: w, γ :: stk⟩ ⟨q', w, u ++ stk⟩ :=
  .consume (mem_step_toPDA.mpr h)

private theorem mem_transitions_mark {P : List (Post.Domino Bool)} (β : Bool) :
    (((0, some (markLetter β)), 0), (stateOf β 0, [0])) ∈ transitions P :=
  mem_transitions_of_fixedTrans (β := β) (by simp [fixedTrans])

private theorem mem_transitions_end {P : List (Post.Domino Bool)} (β : Bool) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    (((stateOf β k, some (endLetter β)), 0), (stateOf β 3, [0])) ∈ transitions P :=
  mem_transitions_of_fixedTrans (β := β) (by rcases hk with rfl | rfl <;> simp [fixedTrans])

private theorem mem_transitions_pop {P : List (Post.Domino Bool)} (β b : Bool) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    (((stateOf β k, some b.toNat), stackSym b), (stateOf β 2, [])) ∈ transitions P :=
  mem_transitions_of_fixedTrans (β := β)
    (by rcases hk with rfl | rfl <;> cases b <;> simp [fixedTrans])

private theorem mem_transitions_first {P : List (Post.Domino Bool)} (β : Bool)
    {d : Post.Domino Bool} (hd : d ∈ P) :
    (((stateOf β 0, some (idxLetter d)), 0), (stateOf β 1, pushed β d ++ [0])) ∈
      transitions P :=
  mem_transitions_of_idxTrans (β := β) hd List.mem_cons_self

private theorem mem_transitions_next {P : List (Post.Domino Bool)} (β : Bool)
    {d : Post.Domino Bool} {γ : ℕ} (hd : d ∈ P) (hγ : γ ≤ 2) :
    (((stateOf β 1, some (idxLetter d)), γ), (stateOf β 1, pushed β d ++ [γ])) ∈
      transitions P :=
  mem_transitions_of_idxTrans (β := β) hd (by simp [idxTrans]; omega)

private theorem derives_indices {P : List (Post.Domino Bool)} {β : Bool} (r : List ℕ) :
    ∀ t s : List (Post.Domino Bool), (∀ d ∈ t, d ∈ P) →
      (pcpInstance P).toPDA.Derives
        ⟨stateOf β 1, t.map idxLetter ++ r, (sideWord β s).reverse.map stackSym ++ [0]⟩
        ⟨stateOf β 1, r, (sideWord β (s ++ t)).reverse.map stackSym ++ [0]⟩
  | [], s, _ => by simpa using Relation.ReflTransGen.refl
  | d :: t, s, ht => by
    obtain ⟨γ, rest, hγ, hrest⟩ : ∃ γ rest, γ ≤ 2 ∧
        (sideWord β s).reverse.map stackSym ++ [0] = γ :: rest := by
      cases (sideWord β s).reverse with
      | nil => exact ⟨0, [], by omega, rfl⟩
      | cons b z => exact ⟨stackSym b, z.map stackSym ++ [0], stackSym_le_two b, rfl⟩
    have h1 : PDA.Step (pcpInstance P).toPDA
        ⟨stateOf β 1, (d :: t).map idxLetter ++ r, γ :: rest⟩
        ⟨stateOf β 1, t.map idxLetter ++ r, pushed β d ++ [γ] ++ rest⟩ :=
      step_of_mem (mem_transitions_next β (ht d List.mem_cons_self) hγ)
    have h2 := derives_indices (β := β) r t (s ++ [d]) fun d' hd' =>
      ht d' (List.mem_cons_of_mem _ hd')
    rw [hrest]
    refine .head h1 ?_
    rw [List.append_assoc, List.singleton_append, ← hrest]
    simpa [sideWord, pushed, List.flatMap_append] using h2

private theorem derives_pop {P : List (Post.Domino Bool)} {β : Bool} :
    ∀ (z : List Bool) (k : ℕ), (k = 1 ∨ k = 2) →
      (pcpInstance P).toPDA.Derives
        ⟨stateOf β k, z.map Bool.toNat ++ [endLetter β], z.map stackSym ++ [0]⟩
        ⟨stateOf β 3, [], [0]⟩
  | [], _, hk => .single (step_of_mem (stk := []) (mem_transitions_end β hk))
  | b :: z, _, hk => .head (step_of_mem (mem_transitions_pop β b hk)) (derives_pop z 2 (.inr rfl))

private theorem mem_language_full {P : List (Post.Domino Bool)} {β : Bool}
    {s : List (Post.Domino Bool)} (hs : IsSeq P s) :
    markLetter β :: core β s ++ [endLetter β] ∈ (pcpInstance P).language := by
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil hs.1
  refine ⟨⟨stateOf β 3, [], [0]⟩, ?_, rfl, ?_⟩
  · have h1 : PDA.Step (pcpInstance P).toPDA
        ((pcpInstance P).toPDA.initConfig (markLetter β :: core β (d :: t) ++ [endLetter β]))
        ⟨stateOf β 0, core β (d :: t) ++ [endLetter β], [0]⟩ :=
      step_of_mem (stk := []) (mem_transitions_mark β)
    have h2 : PDA.Step (pcpInstance P).toPDA ⟨stateOf β 0, core β (d :: t) ++ [endLetter β], [0]⟩
        ⟨stateOf β 1, t.map idxLetter ++ ((sideWord β (d :: t)).reverse.map Bool.toNat ++
          [endLetter β]), (sideWord β [d]).reverse.map stackSym ++ [0]⟩ := by
      have := step_of_mem (w := t.map idxLetter ++ ((sideWord β (d :: t)).reverse.map
        Bool.toNat ++ [endLetter β])) (stk := [])
        (mem_transitions_first β (hs.2 d List.mem_cons_self))
      simpa [core, sideWord, pushed] using this
    have h3 := derives_indices (P := P) (β := β)
      ((sideWord β (d :: t)).reverse.map Bool.toNat ++ [endLetter β]) t [d]
      fun d' hd' => hs.2 d' (List.mem_cons_of_mem _ hd')
    have h4 := derives_pop (P := P) (β := β) (sideWord β (d :: t)).reverse 1 (.inl rfl)
    exact .head h1 (.head h2 (h3.trans (by simpa using h4)))
  · have := Bool.toNat_lt β
    change stateOf β 3 ∈ List.range 9
    rw [List.mem_range, stateOf]
    omega

private theorem language_cases {P : List (Post.Domino Bool)} {w : List ℕ}
    (hw : w ∈ (pcpInstance P).language) :
    w = [] ∨
      (∃ (β : Bool) (s : List (Post.Domino Bool)) (x : List Bool), (∀ d ∈ s, d ∈ P) ∧
        w = markLetter β :: s.map idxLetter ++ x.map Bool.toNat) ∨
      ∃ (β : Bool) (s : List (Post.Domino Bool)), IsSeq P s ∧
        w = markLetter β :: core β s ++ [endLetter β] := by
  obtain ⟨c, hc, hin, -⟩ := hw
  obtain ⟨v, rfl, hr⟩ := reach_of_derives hc
  rw [hin, List.append_nil]
  rcases hr with ⟨rfl, -, -⟩ | ⟨β, ⟨rfl, -, -⟩ | ⟨s, hs, ⟨k, x, y, -, -, -, rfl, -⟩ |
    ⟨rfl, -, -⟩⟩⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨β, [], [], by simp, by simp⟩)
  · exact .inr (.inl ⟨β, s, x, hs.2, rfl⟩)
  · exact .inr (.inr ⟨β, s, hs, rfl⟩)

/-! ### Validity of the instance -/

private theorem isPrefixClosed_language (P : List (Post.Domino Bool)) :
    IsPrefixClosed (pcpInstance P).language := by
  rintro w ⟨c, hc, hin, -⟩ u ⟨v, rfl⟩
  obtain ⟨c', hc', hc'in⟩ := derives_truncate hc u v rfl
  have hin' : c'.input = [] := by
    rcases hc'in with h | rfl
    · exact h
    · exact (List.append_eq_nil_iff.mp hin).1
  obtain ⟨v', -, hr⟩ := reach_of_derives hc'
  exact ⟨c', hc', hin', List.mem_range.mpr (state_lt_of_reach hr)⟩

private theorem mem_alphabet {P : List (Post.Domino Bool)} {w : List ℕ}
    (hw : w ∈ (pcpInstance P).language) {a : ℕ} (ha : a ∈ w) : a ∈ (pcpInstance P).alphabet := by
  have hsmall : ∀ n, n < 6 → n ∈ (pcpInstance P).alphabet :=
    fun n hn => List.mem_append_left _ (List.mem_range.mpr hn)
  have hletter : ∀ s : List (Post.Domino Bool), (∀ d ∈ s, d ∈ P) → ∀ x : List Bool,
      ∀ a ∈ s.map idxLetter ++ x.map Bool.toNat, a ∈ (pcpInstance P).alphabet := by
    intro s hs x a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      exact List.mem_append_right _ (List.mem_map_of_mem (hs d hd))
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact hsmall _ (by have := Bool.toNat_lt b; omega)
  rcases language_cases hw with rfl | ⟨β, s, x, hs, rfl⟩ | ⟨β, s, hs, rfl⟩
  · simp at ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact hsmall _ (by have := markLetter_bounds β; omega)
    · exact hletter s hs x a ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact hsmall _ (by have := markLetter_bounds β; omega)
    rcases List.mem_append.mp ha with ha | ha
    · exact hletter s hs.2 _ a ha
    · rw [List.mem_singleton.mp ha]
      exact hsmall _ (endLetter_bounds β).2

private theorem transitions_functional {P : List (Post.Domino Bool)} {q a γ : ℕ}
    {y₁ y₂ : ℕ × List ℕ} (h₁ : (((q, some a), γ), y₁) ∈ transitions P)
    (h₂ : (((q, some a), γ), y₂) ∈ transitions P) : y₁ = y₂ := by
  obtain ⟨q₁, u₁⟩ := y₁
  obtain ⟨q₂, u₂⟩ := y₂
  obtain ⟨β, h | ⟨k, hk, h⟩ | ⟨k, b, hk, h⟩ | ⟨d, -, h⟩ | ⟨d, -, γ', -, h⟩⟩ :=
    transitions_cases h₁ <;> simp only [Prod.mk.injEq, Option.some.injEq] at h <;>
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := h
  · obtain ⟨β', hβ, -, rfl, rfl⟩ := transitions_from_start h₂
    rw [markLetter_injective hβ]
  · rcases transitions_from_reading hk h₂ with ⟨b, hb, -⟩ | ⟨-, -, rfl, rfl⟩ |
      ⟨-, d, -, hd, -⟩
    · have := endLetter_bounds β
      have := Bool.toNat_lt b
      omega
    · rfl
    · have := endLetter_bounds β
      have := six_le_idxLetter d
      omega
  · rcases transitions_from_reading hk h₂ with ⟨-, -, -, rfl, rfl⟩ | ⟨hb, -⟩ |
      ⟨-, d, -, hd, -⟩
    · rfl
    · have := endLetter_bounds β
      have := Bool.toNat_lt b
      omega
    · have := six_le_idxLetter d
      have := Bool.toNat_lt b
      omega
  · obtain ⟨d', -, hd, -, rfl, rfl⟩ := transitions_from_marked h₂
    rw [idxLetter_injective hd]
  · rcases transitions_from_reading (.inl rfl) h₂ with ⟨b, hb, -⟩ | ⟨hb, -⟩ |
      ⟨-, d', -, hd, -, rfl, rfl⟩
    · have := six_le_idxLetter d
      have := Bool.toNat_lt b
      omega
    · have := six_le_idxLetter d
      have := endLetter_bounds β
      omega
    · rw [idxLetter_injective hd]

private theorem isDeterministic_pcpInstance (P : List (Post.Domino Bool)) :
    (pcpInstance P).toPDA.IsDeterministic := by
  have hnone : ∀ q γ, (pcpInstance P).toPDA.step q none γ = ∅ := fun q γ =>
    Finset.eq_empty_of_forall_notMem fun y hy =>
      notMem_transitions_none (mem_step_toPDA.mp hy)
  refine ⟨fun q γ => by simp [hnone], fun q a γ => Finset.card_le_one.mpr ?_,
    fun q γ h => by simp [hnone] at h⟩
  intro y₁ h₁ y₂ h₂
  exact transitions_functional (mem_step_toPDA.mp h₁) (mem_step_toPDA.mp h₂)

/-- Steps that shrink the stack lead to the popping states `5, …, 8`, which only step to
popping states and never grow the stack. -/
private theorem transitions_height {P : List (Post.Domino Bool)} {q : ℕ} {a : Option ℕ}
    {γ q' : ℕ} {u : List ℕ} (h : (((q, a), γ), (q', u)) ∈ transitions P) :
    (u = [] → 5 ≤ q') ∧ (5 ≤ q → 5 ≤ q' ∧ u.length ≤ 1) := by
  obtain ⟨β, h | ⟨k, hk, h⟩ | ⟨k, b, hk, h⟩ | ⟨d, -, h⟩ | ⟨d, -, γ', -, h⟩⟩ :=
    transitions_cases h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨⟨⟨rfl, -⟩, -⟩, rfl, rfl⟩ := h <;> have := Bool.toNat_lt β
  · exact ⟨fun hu => absurd hu (List.cons_ne_nil _ _), fun hq => absurd hq (by omega)⟩
  · exact ⟨fun hu => absurd hu (List.cons_ne_nil _ _),
      fun _ => ⟨by unfold stateOf; omega, by simp⟩⟩
  · exact ⟨fun _ => by unfold stateOf; omega, fun _ => ⟨by unfold stateOf; omega, by simp⟩⟩
  · exact ⟨fun hu => absurd (List.append_eq_nil_iff.mp hu).2 (List.cons_ne_nil _ _),
      fun hq => absurd hq (by unfold stateOf; omega)⟩
  · exact ⟨fun hu => absurd (List.append_eq_nil_iff.mp hu).2 (List.cons_ne_nil _ _),
      fun hq => absurd hq (by unfold stateOf; omega)⟩

private theorem isOneTurn_pcpInstance (P : List (Post.Domino Bool)) :
    IsOneTurn (pcpInstance P).toPDA := by
  have key : ∀ {c c' : PDA.Config ℕ ℕ ℕ}, PDA.Step (pcpInstance P).toPDA c c' →
      (c'.stack.length < c.stack.length → 5 ≤ c'.state) ∧
        (5 ≤ c.state → 5 ≤ c'.state ∧ c'.stack.length ≤ c.stack.length) := by
    intro c c' h
    cases h with
    | epsilon hm => exact absurd (mem_step_toPDA.mp hm) notMem_transitions_none
    | consume hm =>
      obtain ⟨h₁, h₂⟩ := transitions_height (mem_step_toPDA.mp hm)
      simp only [List.length_append, List.length_cons]
      refine ⟨fun hlt => h₁ (List.eq_nil_of_length_eq_zero (by omega)), fun hq => ?_⟩
      have := h₂ hq
      exact ⟨this.1, by omega⟩
  intro w c₁ c₂ c₃ c₄ _ h₁₂ h₂₃ h₃₄ hlt
  have hc₂ := (key h₁₂).1 hlt
  have hc₃ : 5 ≤ c₃.state := by
    clear h₃₄
    induction h₂₃ with
    | refl => exact hc₂
    | tail _ hstep ih => exact ((key hstep).2 ih).1
  exact ((key h₃₄).2 hc₃).2

private theorem isValid_pcpInstance (P : List (Post.Domino Bool)) : (pcpInstance P).IsValid := by
  refine ⟨finitelySupported_toPDA _, isDeterministic_pcpInstance P, isOneTurn_pcpInstance P,
    isPrefixClosed_language P, fun _ hw _ ha => mem_alphabet hw ha, ?_, ?_⟩
  all_goals
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · refine List.mem_append_left _ (List.mem_range.mpr ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · exact List.mem_append_right _ h

/-! ### Observation consistency of the instance -/

private theorem proj_nil (A : Finset ℕ) : proj A [] = [] :=
  rfl

private theorem proj_append (A : Finset ℕ) (u v : List ℕ) :
    proj A (u ++ v) = proj A u ++ proj A v :=
  List.filter_append ..

private theorem proj_cons_of_mem {A : Finset ℕ} {a : ℕ} (h : a ∈ A) (w : List ℕ) :
    proj A (a :: w) = a :: proj A w :=
  List.filter_cons_of_pos (by simpa using h)

private theorem proj_cons_of_notMem {A : Finset ℕ} {a : ℕ} (h : a ∉ A) (w : List ℕ) :
    proj A (a :: w) = proj A w :=
  List.filter_cons_of_neg (by simpa using h)

private theorem proj_of_forall_mem {A : Finset ℕ} {w : List ℕ} (h : ∀ a ∈ w, a ∈ A) :
    proj A w = w :=
  List.filter_eq_self.mpr fun a ha => by simpa using h a ha

private theorem proj_inter_proj (A B : Finset ℕ) (w : List ℕ) :
    proj (A ∩ B) (proj A w) = proj (A ∩ B) w := by
  unfold proj
  rw [List.filter_filter]
  refine List.filter_congr fun a _ => ?_
  by_cases ha : a ∈ A <;> simp [ha]

private theorem core_inj {β β' : Bool} {s s' : List (Post.Domino Bool)}
    (h : core β s = core β' s') : s = s' ∧ sideWord β s = sideWord β' s' := by
  have key : ∀ (β : Bool) (s : List (Post.Domino Bool)),
      (core β s).filter (fun a => 6 ≤ a) = s.map idxLetter := by
    intro β s
    have h₁ : (s.map idxLetter).filter (fun a => 6 ≤ a) = s.map idxLetter :=
      List.filter_eq_self.mpr fun a ha => by
        obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
        simpa using six_le_idxLetter d
    have h₂ : ((sideWord β s).reverse.map Bool.toNat).filter (fun a => 6 ≤ a) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
        have := Bool.toNat_lt b
        simp only [decide_eq_true_eq]
        omega
    rw [core, List.filter_append, h₁, h₂, List.append_nil]
  have hs : s = s' := by
    have := congrArg (List.filter fun a => 6 ≤ a) h
    rw [key, key] at this
    exact List.map_injective_iff.mpr idxLetter_injective this
  subst hs
  exact ⟨rfl, List.reverse_injective
    (List.map_injective_iff.mpr toNat_injective (List.append_cancel_left h))⟩

private theorem markLetter_notMem_high (P : List (Post.Domino Bool)) (β : Bool) :
    markLetter β ∉ (pcpInstance P).high.toFinset := by
  have := markLetter_bounds β
  rw [List.mem_toFinset]
  intro h
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · obtain ⟨d, -, hd⟩ := List.mem_map.mp h
    have := six_le_idxLetter d
    omega

private theorem markLetter_mem_observable (P : List (Post.Domino Bool)) (β : Bool) :
    markLetter β ∈ (pcpInstance P).observable.toFinset := by
  have := markLetter_bounds β
  refine List.mem_toFinset.mpr (List.mem_append_left _ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem endLetter_mem_high (P : List (Post.Domino Bool)) (β : Bool) :
    endLetter β ∈ (pcpInstance P).high.toFinset := by
  have := endLetter_bounds β
  refine List.mem_toFinset.mpr (List.mem_append_left _ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem endLetter_notMem_observable (P : List (Post.Domino Bool)) (β : Bool) :
    endLetter β ∉ (pcpInstance P).observable.toFinset := by
  have := endLetter_bounds β
  rw [List.mem_toFinset]
  intro h
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · obtain ⟨d, -, hd⟩ := List.mem_map.mp h
    have := six_le_idxLetter d
    omega

/-- Domino letters and Boolean letters are high-level and observable. -/
private theorem mem_high_observable {P s : List (Post.Domino Bool)} (hs : ∀ d ∈ s, d ∈ P)
    (x : List Bool) :
    ∀ a ∈ s.map idxLetter ++ x.map Bool.toNat,
      a ∈ (pcpInstance P).high.toFinset ∧ a ∈ (pcpInstance P).observable.toFinset := by
  intro a ha
  simp only [List.mem_toFinset]
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact ⟨List.mem_append_right _ (List.mem_map_of_mem (hs d hd)),
      List.mem_append_right _ (List.mem_map_of_mem (hs d hd))⟩
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    cases b <;> simp [pcpInstance]

private theorem observationConsistent_iff (P : List (Post.Domino Bool)) :
    ObservationConsistent (pcpInstance P).high.toFinset (pcpInstance P).observable.toFinset
      (pcpInstance P).language ↔ ¬Post.PCP P := by
  set hi := (pcpInstance P).high.toFinset
  set o := (pcpInstance P).observable.toFinset
  have hmk : ∀ β, markLetter β ∉ hi := markLetter_notMem_high P
  have hmk' : ∀ β, markLetter β ∉ hi ∩ o := fun β h => hmk β (Finset.mem_inter.mp h).1
  have hmko : ∀ β, markLetter β ∈ o := markLetter_mem_observable P
  have hek : ∀ β, endLetter β ∈ hi := endLetter_mem_high P
  have heko : ∀ β, endLetter β ∉ o := endLetter_notMem_observable P
  have hek' : ∀ β, endLetter β ∉ hi ∩ o := fun β h => heko β (Finset.mem_inter.mp h).2
  have hword : ∀ A : Finset ℕ, (∀ a, a ∈ hi → a ∈ o → a ∈ A) →
      ∀ s : List (Post.Domino Bool), (∀ d ∈ s, d ∈ P) → ∀ x : List Bool,
        proj A (s.map idxLetter ++ x.map Bool.toNat) = s.map idxLetter ++ x.map Bool.toNat :=
    fun A hA s hs x => proj_of_forall_mem fun a ha =>
      hA a (mem_high_observable hs x a ha).1 (mem_high_observable hs x a ha).2
  have hhi : ∀ a, a ∈ hi → a ∈ o → a ∈ hi := fun _ h _ => h
  have ho : ∀ a, a ∈ hi → a ∈ o → a ∈ o := fun _ _ h => h
  have hio : ∀ a, a ∈ hi → a ∈ o → a ∈ hi ∩ o := fun _ h h' => Finset.mem_inter.mpr ⟨h, h'⟩
  have hcore : ∀ A : Finset ℕ, (∀ a, a ∈ hi → a ∈ o → a ∈ A) →
      ∀ β s, IsSeq P s → proj A (core β s) = core β s :=
    fun A hA β s hs => hword A hA s hs.2 _
  have hfull : ∀ β s, IsSeq P s →
      proj hi (markLetter β :: core β s ++ [endLetter β]) = core β s ++ [endLetter β] ∧
        proj o (markLetter β :: core β s ++ [endLetter β]) = markLetter β :: core β s ∧
        proj (hi ∩ o) (markLetter β :: core β s ++ [endLetter β]) = core β s := by
    intro β s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [proj_append, proj_cons_of_notMem (hmk β), hcore hi hhi β s hs,
        proj_cons_of_mem (hek β), proj_nil]
    · rw [proj_append, proj_cons_of_mem (hmko β), hcore o ho β s hs,
        proj_cons_of_notMem (heko β), proj_nil, List.append_nil]
    · rw [proj_append, proj_cons_of_notMem (hmk' β), hcore (hi ∩ o) hio β s hs,
        proj_cons_of_notMem (hek' β), proj_nil, List.append_nil]
  have hdich : ∀ w ∈ (pcpInstance P).language, proj hi w = proj (hi ∩ o) w ∨
      ∃ β s, IsSeq P s ∧ w = markLetter β :: core β s ++ [endLetter β] := by
    intro w hw
    rcases language_cases hw with rfl | ⟨β, s, x, hs, rfl⟩ | ⟨β, s, hs, rfl⟩
    · exact .inl rfl
    · left
      rw [List.cons_append, proj_cons_of_notMem (hmk β), proj_cons_of_notMem (hmk' β),
        hword hi hhi s hs x, hword (hi ∩ o) hio s hs x]
    · exact .inr ⟨β, s, hs, rfl⟩
  have hprefix : ∀ β s, IsSeq P s → markLetter β :: core β s ∈ (pcpInstance P).language :=
    fun β s hs => isPrefixClosed_language P _ (mem_language_full hs) _ ⟨[endLetter β], rfl⟩
  constructor
  · rintro hOC ⟨s, hne, hmem, htb⟩
    have hs : IsSeq P s := ⟨hne, hmem⟩
    have hc : core true s = core false s := by
      rw [core, core, show sideWord true s = sideWord false s from htb.symm]
    obtain ⟨s₁, hs₁, s₂, hs₂, h₁, h₂, h₁₂⟩ := hOC (core false s ++ [endLetter false])
      (core false s ++ [endLetter true]) ⟨_, mem_language_full hs, (hfull false s hs).1⟩
      ⟨_, mem_language_full hs, by rw [(hfull true s hs).1, hc]⟩
      (by rw [proj_append, proj_append, hcore _ hio false s hs, proj_cons_of_notMem (hek' _),
        proj_cons_of_notMem (hek' _)])
    have hE : ∀ (w : List ℕ) (β : Bool), w ∈ (pcpInstance P).language → endLetter β ∈ proj hi w →
        ∃ β' t, IsSeq P t ∧ w = markLetter β' :: core β' t ++ [endLetter β'] := by
      intro w β hw hmem
      refine (hdich w hw).resolve_left fun hN => hek' β ?_
      rw [hN] at hmem
      simpa using (List.mem_filter.mp hmem).2
    obtain ⟨β₁, t₁, ht₁, rfl⟩ := hE s₁ false hs₁ (by rw [h₁]; simp)
    obtain ⟨β₂, t₂, ht₂, rfl⟩ := hE s₂ true hs₂ (by rw [h₂]; simp)
    rw [(hfull β₁ t₁ ht₁).1] at h₁
    rw [(hfull β₂ t₂ ht₂).1] at h₂
    rw [(hfull β₁ t₁ ht₁).2.1, (hfull β₂ t₂ ht₂).2.1] at h₁₂
    have e₁ := endLetter_injective (List.singleton_inj.mp (List.append_inj' h₁ rfl).2)
    have e₂ := endLetter_injective (List.singleton_inj.mp (List.append_inj' h₂ rfl).2)
    have e₁₂ := markLetter_injective (List.cons.inj h₁₂).1
    subst e₁ e₂
    exact absurd e₁₂ (by decide)
  · rintro hnp t t' ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ hc
    rw [proj_inter_proj, proj_inter_proj] at hc
    rcases hdich u hu with hN | ⟨β, s, hs, rfl⟩ <;>
      rcases hdich u' hu' with hN' | ⟨β', s', hs', rfl⟩
    · exact ⟨u, hu, u, hu, rfl, by rw [hN, hN', hc], rfl⟩
    · refine ⟨_, hprefix β' s' hs', _, hu', ?_, rfl, ?_⟩
      · rw [proj_cons_of_notMem (hmk β'), hcore hi hhi β' s' hs', hN, hc,
          (hfull β' s' hs').2.2]
      · rw [proj_cons_of_mem (hmko β'), hcore o ho β' s' hs', (hfull β' s' hs').2.1]
    · refine ⟨_, hu, _, hprefix β s hs, rfl, ?_, ?_⟩
      · rw [proj_cons_of_notMem (hmk β), hcore hi hhi β s hs, hN', ← hc,
          (hfull β s hs).2.2]
      · rw [proj_cons_of_mem (hmko β), hcore o ho β s hs, (hfull β s hs).2.1]
    · rw [(hfull β s hs).2.2, (hfull β' s' hs').2.2] at hc
      obtain ⟨rfl, hsw⟩ := core_inj hc
      by_cases hββ : β = β'
      · subst hββ
        exact ⟨_, hu, _, hu, rfl, rfl, rfl⟩
      · refine absurd ⟨s, hs.1, hs.2, ?_⟩ hnp
        cases β <;> cases β'
        · exact absurd rfl hββ
        · exact hsw
        · exact hsw.symm
        · exact absurd rfl hββ

/-! ### Computability of the reduction -/

private theorem primrec_pcpInstance : Primrec pcpInstance := by
  have hidx : Primrec idxLetter := Primrec.nat_add.comp Primrec.encode (Primrec.const 6)
  have hletters : Primrec fun P : List (Post.Domino Bool) => P.map idxLetter :=
    Primrec.list_map Primrec.id (hidx.comp Primrec.snd).to₂
  have hstate : ∀ k, Primrec fun p : Bool × Post.Domino Bool => stateOf p.1 k :=
    fun k => (Primrec.dom_finite fun β => stateOf β k).comp Primrec.fst
  have hpushed : Primrec fun p : Bool × Post.Domino Bool => pushed p.1 p.2 :=
    Primrec.list_map (Primrec.list_reverse.comp (Primrec.cond Primrec.fst
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))
      ((Primrec.dom_finite stackSym).comp Primrec.snd).to₂
  have hkey : ∀ k, Primrec fun p : Bool × Post.Domino Bool =>
      (stateOf p.1 k, some (idxLetter p.2)) :=
    fun k => Primrec.pair (hstate k) (Primrec.option_some.comp (hidx.comp Primrec.snd))
  have hidxTrans : Primrec₂ idxTrans :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.pair (hkey 0) (Primrec.const 0))
      (Primrec.pair (hstate 1) (Primrec.list_append.comp hpushed (Primrec.const [0]))))
      (Primrec.list_map (Primrec.const [0, 1, 2])
        (Primrec.pair (Primrec.pair ((hkey 1).comp Primrec.fst) Primrec.snd)
          (Primrec.pair ((hstate 1).comp Primrec.fst) (Primrec.list_append.comp
            (hpushed.comp Primrec.fst)
            (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))).to₂)
  have htrans : Primrec transitions :=
    Primrec.list_flatMap (Primrec.const [false, true]) (Primrec.list_append.comp
      ((Primrec.dom_finite fixedTrans).comp Primrec.snd)
      (Primrec.list_flatMap Primrec.fst
        (hidxTrans.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)).to₂
  exact ((Primrec.of_equiv_symm (e := EncodedInstance.equivProd)).comp
    (Primrec.pair htrans (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0)
      (Primrec.pair (Primrec.const (List.range 9))
        (Primrec.pair (Primrec.list_append.comp (Primrec.const (List.range 6)) hletters)
          (Primrec.pair (Primrec.list_append.comp (Primrec.const [0, 1, 4, 5]) hletters)
            (Primrec.list_append.comp (Primrec.const [0, 1, 2, 3]) hletters)))))))).of_eq
    fun _ => rfl

/-! ### The main theorem -/

open EncodedInstance in
/-- **Observation consistency is undecidable for one-turn deterministic pushdown automata.**
It is undecidable, given a one-turn deterministic pushdown automaton accepting (by final state) a
prefix-closed language $L$ over an alphabet $\Sigma$, and subalphabets
$\Sigma_{hi}, \Sigma_o \subseteq \Sigma$, whether $L$ is observation consistent: no predicate on
encoded instances that is decidable by a multi-stack machine agrees with observation
consistency of the language on every valid instance.
Source: J. Komenda and T. Masopust, *Hierarchical Supervisory Control Under Partial
Observation: Normality*, IEEE Trans. Automat. Control 68 (2023), no. 12, 7286–7298,
doi:10.1109/TAC.2023.3257232; arXiv:2203.01444v3, Theorem 19 (observation-consistency part). -/
theorem not_tm2Decidable_observationConsistent :
    ¬∃ p : EncodedInstance → Prop, TM2Decidable p ∧
      ∀ I : EncodedInstance, I.IsValid →
        (p I ↔ ObservationConsistent I.high.toFinset I.observable.toFinset I.language) := by
  rintro ⟨p, hp, hagree⟩
  refine not_tm2Decidable_pcp_bool (tm2Decidable_of_manyOneReducible
    ⟨pcpInstance, primrec_pcpInstance.to_comp, fun P => ?_⟩ hp.not)
  have h := (hagree _ (isValid_pcpInstance P)).trans (observationConsistent_iff P)
  exact ⟨fun hP hp' => h.mp hp' hP, fun hn => Classical.byContradiction fun hP => hn (h.mpr hP)⟩

end Cslib.SupervisoryControl.ObservationConsistency
