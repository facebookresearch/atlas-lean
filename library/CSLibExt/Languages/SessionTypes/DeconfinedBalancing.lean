/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PFunctor.Univariate.M
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# Balanced type configurations of deconfined global types

Deconfined global types (Dagnino, Giannini and Dezani-Ciancaglini) split each asynchronous
communication into an output `p q!{λᵢ; Gᵢ}` and a separate input `p q?{λᵢ; Gᵢ}`. A type
configuration `G ∥ M` pairs a global type with a queue of pending messages. This module
formalizes:

1. global types as the regular (finitely many distinct subterms), possibly infinite terms of
   the coinductive grammar `G ::= End | p q!{λᵢ; Gᵢ}_{i ∈ I} | p q?{λᵢ; Gᵢ}_{i ∈ I}`, with
   `I` finite and nonempty, `p ≠ q` and pairwise distinct labels: these are the elements of
   the final coalgebra `PFunctor.M` of the polynomial functor of the grammar whose set of
   subterms is finite;
2. message queues, as lists of messages `⟨p, λ, q⟩` together with the equivalence `≡` that
   swaps adjacent messages unless they have the same sender and the same receiver;
3. the inductive readability judgment `G ⊢read M`.

The (weak) balancing judgment `⊢ G ∥ M`, the largest relation closed under the balancing rules,
is `balancing` below.

## Implementation notes

`balancing` is the union of the relations `R` with `R ⊆ BalancingStep checksReads R`. Since a
step's premises occur only positively, `BalancingStep checksReads` is monotone in the relation
(`BalancingStep.mono`), so the union is itself such a relation and contains all the others.

## References

- F. Dagnino, P. Giannini, M. Dezani-Ciancaglini, *Deconfined Global Types for Asynchronous
  Sessions*, Logical Methods in Computer Science 19(1), 2023, Article 3,
  doi:10.46298/lmcs-19(1:3)2023 (arXiv:2111.11984): Section 2 (message queues and `≡`),
  Section 3.1 (global types) and Section 4.2 (weak balancing, Figure 9; balancing and,
  at its bottom, readability, Figure 11).
-/

@[expose] public section

namespace Cslib.SessionTypes.Deconfined

variable {P L : Type}

/-- The data of a choice `p q!{λᵢ; …}_{i ∈ I}` or `p q?{λᵢ; …}_{i ∈ I}`: a sender `p`, a receiver
`q ≠ p` and a finite nonempty set of labels, which indexes the branches (so the labels of the
branches are pairwise distinct). -/
structure Choice (P L : Type) where
  /-- The sender `p`. -/
  sender : P
  /-- The receiver `q`. -/
  receiver : P
  /-- The labels `λᵢ`, `i ∈ I`, which index the branches. -/
  labels : Finset L
  /-- The sender and the receiver differ. -/
  sender_ne_receiver : sender ≠ receiver
  /-- The index set `I` is nonempty. -/
  labels_nonempty : labels.Nonempty

/-- The head constructor of a deconfined global type: `End` (`done`), an output choice
`p q!{λᵢ; …}_{i ∈ I}` (`out c`) or an input choice `p q?{λᵢ; …}_{i ∈ I}` (`inp c`), each choice
carrying its data `c`: the sender `p`, the receiver `q` and the label set `I`. The continuations
are not part of the head. -/
inductive Head (P L : Type) where
  /-- The terminated protocol `End`. -/
  | done
  /-- An output choice `p q!{λᵢ; Gᵢ}_{i ∈ I}`: `p` sends some `λₖ` to `q`. -/
  | out (c : Choice P L)
  /-- An input choice `p q?{λᵢ; Gᵢ}_{i ∈ I}`: `q` receives some `λₖ` from `p`. -/
  | inp (c : Choice P L)

/-- The branches below a head constructor: none for `End`, one per label for a choice. -/
def Head.Branch : Head P L → Type
  | .done => PEmpty
  | .out c => c.labels
  | .inp c => c.labels

/-- The polynomial functor of the grammar of deconfined global types. -/
def shape (P L : Type) : PFunctor where
  A := Head P L
  B := Head.Branch

/-- Possibly infinite terms of the grammar of deconfined global types, generated coinductively:
the final coalgebra of `shape P L`. -/
abbrev PreGlobalType (P L : Type) : Type := (shape P L).M

/-- `PreGlobalType.Subterm G G'`: the term `G'` is a subterm of `G`, reached from `G` by
finitely many steps from a term to one of its continuations. -/
def PreGlobalType.Subterm (G G' : PreGlobalType P L) : Prop :=
  Relation.ReflTransGen (fun a b : PreGlobalType P L => ∃ i, a.children i = b) G G'

/-- A term is regular if it has finitely many distinct subterms. -/
def PreGlobalType.Regular (G : PreGlobalType P L) : Prop :=
  {G' | G.Subterm G'}.Finite

/-- Deconfined global types: the regular, possibly infinite terms of the grammar
`G ::= End | p q!{λᵢ; Gᵢ}_{i ∈ I} | p q?{λᵢ; Gᵢ}_{i ∈ I}`. -/
def GlobalType (P L : Type) : Type := {G : PreGlobalType P L // G.Regular}

/-- The head constructor of a global type together with its continuations, which are again
regular. -/
def GlobalType.dest (G : GlobalType P L) :
    Σ h : Head P L, (h.Branch → GlobalType P L) :=
  ⟨G.1.head, fun i => ⟨G.1.children i,
    G.2.subset fun _ h => Relation.ReflTransGen.head ⟨i, rfl⟩ h⟩⟩

/-- A message `⟨p, λ, q⟩`: participant `p` has sent label `λ` to participant `q`. -/
structure Message (P L : Type) where
  /-- The sender `p`. -/
  sender : P
  /-- The label `λ`. -/
  label : L
  /-- The receiver `q`. -/
  receiver : P

/-- One step of the queue equivalence: swap two adjacent messages unless they have the same
sender and the same receiver. -/
inductive QueueSwap : List (Message P L) → List (Message P L) → Prop where
  /-- `M₁ · m · m' · M₂ ⟶ M₁ · m' · m · M₂` when `m`, `m'` do not share both sender and
  receiver. -/
  | swap (M₁ M₂ : List (Message P L)) (m m' : Message P L)
      (h : ¬ (m.sender = m'.sender ∧ m.receiver = m'.receiver)) :
      QueueSwap (M₁ ++ m :: m' :: M₂) (M₁ ++ m' :: m :: M₂)

/-- The equivalence `≡` on message queues: the equivalence closure of `QueueSwap`. Message
queues are finite sequences of messages taken modulo `≡`. -/
def QueueEquiv (M M' : List (Message P L)) : Prop :=
  Relation.EqvGen QueueSwap M M'

/-- The readability judgment `G ⊢read M` (the rules at the bottom of Figure 11 of the source),
defined inductively by four rules:

- `G ⊢read ∅`;
- `p q!{λᵢ; Gᵢ} ⊢read M` if `Gᵢ ⊢read M` for all `i ∈ I`;
- `p q?{λᵢ; Gᵢ} ⊢read M` if `M ≡ ⟨p, λₕ, q⟩ · M'` for some `h ∈ I` and `Gᵢ ⊢read M'` for all
  `i ∈ I`;
- `p q?{λᵢ; Gᵢ} ⊢read M` if no `⟨p, λᵢ, q⟩`, `i ∈ I`, is on top of `M` modulo `≡`, and
  `Gᵢ ⊢read M` for all `i ∈ I`. -/
inductive Reads : GlobalType P L → List (Message P L) → Prop where
  /-- `G ⊢read ∅`. -/
  | empty (G : GlobalType P L) : Reads G []
  /-- `p q!{λᵢ; Gᵢ} ⊢read M` if `Gᵢ ⊢read M` for all `i ∈ I`. -/
  | out {G : GlobalType P L} {c : Choice P L} {k : c.labels → GlobalType P L}
      {M : List (Message P L)} (hG : G.dest = ⟨.out c, k⟩) (h : ∀ i, Reads (k i) M) :
      Reads G M
  /-- `p q?{λᵢ; Gᵢ} ⊢read M` if `M ≡ ⟨p, λₕ, q⟩ · M'` for some `h ∈ I` and `Gᵢ ⊢read M'` for all
  `i ∈ I`. -/
  | inpMatch {G : GlobalType P L} {c : Choice P L} {k : c.labels → GlobalType P L}
      {M M' : List (Message P L)} (hG : G.dest = ⟨.inp c, k⟩) (j : c.labels)
      (hM : QueueEquiv M (⟨c.sender, j, c.receiver⟩ :: M')) (h : ∀ i, Reads (k i) M') :
      Reads G M
  /-- `p q?{λᵢ; Gᵢ} ⊢read M` if no `⟨p, λᵢ, q⟩`, `i ∈ I`, is on top of `M` modulo `≡`, and
  `Gᵢ ⊢read M` for all `i ∈ I`. -/
  | inpNoMatch {G : GlobalType P L} {c : Choice P L} {k : c.labels → GlobalType P L}
      {M : List (Message P L)} (hG : G.dest = ⟨.inp c, k⟩)
      (hM : ∀ (j : c.labels) (M' : List (Message P L)),
        ¬ QueueEquiv M (⟨c.sender, j, c.receiver⟩ :: M'))
      (h : ∀ i, Reads (k i) M) :
      Reads G M

/-- One unfolding of the balancing rules (Figure 11 of the source; Figure 9 without the
readability side conditions): `BalancingStep checksReads R G M` holds if `G ∥ M` is the
conclusion of a rule whose premises `G' ∥ M'` lie in `R` and, when `checksReads` holds, whose
readability side conditions hold.

- `⊢ End ∥ ∅`;
- `⊢ p q!{λᵢ; Gᵢ} ∥ M` if `⊢ Gᵢ ∥ M · ⟨p, λᵢ, q⟩` and `Gᵢ ⊢read M` for all `i ∈ I`;
- `⊢ p q?{λᵢ; Gᵢ} ∥ M` with `M ≡ ⟨p, λₕ, q⟩ · M'`, `h ∈ I`, if `⊢ Gₕ ∥ M'` and `Gᵢ ⊢read M'`
  for all `i ∈ I`. -/
def BalancingStep (checksReads : Bool) (R : GlobalType P L → List (Message P L) → Prop)
    (G : GlobalType P L) (M : List (Message P L)) : Prop :=
  match G.dest with
  | ⟨.done, _⟩ => M = []
  | ⟨.out c, k⟩ => ∀ i : c.labels,
      R (k i) (M ++ [⟨c.sender, i, c.receiver⟩]) ∧ (checksReads = true → Reads (k i) M)
  | ⟨.inp c, k⟩ => ∃ (j : c.labels) (M' : List (Message P L)),
      QueueEquiv M (⟨c.sender, j, c.receiver⟩ :: M') ∧ R (k j) M' ∧
        ∀ i : c.labels, checksReads = true → Reads (k i) M'

-- `BalancingStep` is monotone in the relation: its premises occur only positively.
theorem BalancingStep.mono {checksReads : Bool}
    {R S : GlobalType P L → List (Message P L) → Prop} (hRS : ∀ G M, R G M → S G M)
    {G : GlobalType P L} {M : List (Message P L)} (h : BalancingStep checksReads R G M) :
    BalancingStep checksReads S G M := by
  revert h
  unfold BalancingStep
  generalize G.dest = d
  rcases d with ⟨_ | c | c, k⟩
  · exact id
  · exact fun h i => ⟨hRS _ _ (h i).1, (h i).2⟩
  · rintro ⟨j, M', hM, hR, hr⟩
    exact ⟨j, M', hM, hRS _ _ hR, hr⟩

/-- **Balancing of type configurations** (Dagnino, Giannini and Dezani-Ciancaglini, *Deconfined
Global Types for Asynchronous Sessions*, LMCS 2023, Section 4.2, Figures 9 and 11). The
balancing judgment `⊢ G ∥ M` on type configurations, a regular deconfined global type `G` with
a message queue `M` (modulo `≡`), is the largest relation closed under the rules

- `⊢ End ∥ ∅`;
- `⊢ p q!{λᵢ; Gᵢ}_{i ∈ I} ∥ M` if `⊢ Gᵢ ∥ M · ⟨p, λᵢ, q⟩` and `Gᵢ ⊢read M` for all `i ∈ I`;
- `⊢ p q?{λᵢ; Gᵢ}_{i ∈ I} ∥ ⟨p, λₕ, q⟩ · M` for some `h ∈ I` if `⊢ Gₕ ∥ M` and `Gᵢ ⊢read M`
  for all `i ∈ I`,

that is, the coinductive interpretation of these rules: a relation `B` with `B ⊆ step B` that
contains every relation `R` with `R ⊆ step R`. With `checksReads = true` this is balancing;
with `checksReads = false` the readability side conditions are dropped and this is weak
balancing. A configuration `G ∥ M` is (weakly) balanced if `(balancing checksReads).1 G M`. -/
def balancing (checksReads : Bool) :
    {B : GlobalType P L → List (Message P L) → Prop //
      (∀ G M, B G M → BalancingStep checksReads B G M) ∧
      ∀ R : GlobalType P L → List (Message P L) → Prop,
        (∀ G M, R G M → BalancingStep checksReads R G M) → ∀ G M, R G M → B G M} :=
  ⟨fun G M => ∃ R : GlobalType P L → List (Message P L) → Prop,
      (∀ G M, R G M → BalancingStep checksReads R G M) ∧ R G M,
    fun G M ⟨R, hR, hGM⟩ => (hR G M hGM).mono fun _ _ h => ⟨R, hR, h⟩,
    fun R hR _ _ h => ⟨R, hR, h⟩⟩

end Cslib.SessionTypes.Deconfined
