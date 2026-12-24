/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# The interval abstract domain and its Galois insertion

The interval abstract domain abstracts sets of numbers by closed extended intervals $[a, b]$, with
$a \in T \cup \{-\infty\}$, $b \in T \cup \{+\infty\}$ and $a \le b$, together with a bottom
element $\bot$, ordered by inclusion. For the integers or the reals it is a complete lattice,
related to the powerset by a Galois insertion: the abstraction of a nonempty set $S$ is
$[\inf S, \sup S]$, that of the empty set is $\bot$, and the abstraction of the concretization of
an interval is the interval itself. It lifts pointwise to the non-relational boxes of intervals
over a set of program variables.

## Main definitions

* `Cslib.AbstractInterpretation.intervalAbstractDomain`: the complete lattice of intervals, its
  Galois insertion with the powerset, and the concretization of the boxes over a finite set of
  variables.

## Main results

* `Cslib.AbstractInterpretation.IntervalLattice.strictMono_abstraction_Icc` and
  `Cslib.AbstractInterpretation.IntervalLattice.strictAnti_abstraction_Ici`: the integer interval
  lattice has an infinite strictly ascending chain and an infinite strictly descending chain.

## Conventions

The domain is defined over any nonempty conditionally complete linear order $T$ with no least or
greatest element, a generalization made here; the page's integers and reals are instances.
-/

@[expose] public section

noncomputable section

namespace Cslib.AbstractInterpretation

section Domain

variable {T : Type*} [ConditionallyCompleteLinearOrder T]

-- A nonempty closed extended interval `[lower, upper]`: a lower endpoint in `T ∪ {−∞}`, an upper
-- endpoint in `T ∪ {+∞}`, and `lower ≤ upper` in `T ∪ {−∞, +∞}`; the docstring of
-- `intervalAbstractDomain` states the domain.
@[ext]
structure ExtInterval (T : Type*) [ConditionallyCompleteLinearOrder T] where
  lower : WithBot T
  upper : WithTop T
  lower_le_upper : lower.map ((↑) : T → WithTop T) ≤ (upper : WithBot (WithTop T))

attribute [nolint docBlame] ExtInterval ExtInterval.lower ExtInterval.upper

namespace ExtInterval

-- Intervals are ordered by inclusion: `[a, b] ≤ [c, d]` when `c ≤ a` and `b ≤ d`.
instance instPartialOrder : PartialOrder (ExtInterval T) where
  le I J := J.lower ≤ I.lower ∧ I.upper ≤ J.upper
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := ExtInterval.ext (le_antisymm h₂.1 h₁.1) (le_antisymm h₁.2 h₂.2)

theorem le_def {I J : ExtInterval T} : I ≤ J ↔ J.lower ≤ I.lower ∧ I.upper ≤ J.upper :=
  Iff.rfl

end ExtInterval

-- The interval lattice: `⊥` or a nonempty interval.
abbrev IntervalLattice (T : Type*) [ConditionallyCompleteLinearOrder T] : Type _ :=
  WithBot (ExtInterval T)

attribute [nolint docBlame] IntervalLattice

namespace IntervalLattice

-- The concretization `γ`: `γ ⊥ = ∅` and `γ [a, b] = {t | a ≤ t ≤ b}`.
def concretization (I : IntervalLattice T) : Set T :=
  WithBot.recBotCoe ∅ (fun J => {t | J.lower ≤ t ∧ (t : WithTop T) ≤ J.upper}) I

attribute [nolint docBlame] concretization

@[simp]
theorem concretization_bot : concretization (⊥ : IntervalLattice T) = ∅ :=
  rfl

theorem mem_concretization_coe {J : ExtInterval T} {t : T} :
    t ∈ concretization (J : IntervalLattice T) ↔ J.lower ≤ t ∧ (t : WithTop T) ≤ J.upper :=
  Iff.rfl

-- The lower endpoint of the abstraction of `S`: the infimum of `S` in `T ∪ {−∞}`.
def lowerBound (S : Set T) : WithBot T :=
  sInf (((↑) : T → WithBot T) '' S)

-- The upper endpoint of the abstraction of `S`: the supremum of `S` in `T ∪ {+∞}`.
def upperBound (S : Set T) : WithTop T :=
  sSup (((↑) : T → WithTop T) '' S)

attribute [nolint docBlame] lowerBound upperBound

theorem le_lowerBound_iff {S : Set T} (hS : S.Nonempty) {l : WithBot T} :
    l ≤ lowerBound S ↔ ∀ s ∈ S, l ≤ s := by
  rw [lowerBound, le_isGLB_iff (WithBot.isGLB_sInf' (hS.image _)), mem_lowerBounds,
    Set.forall_mem_image]

theorem upperBound_le_iff {S : Set T} (hS : S.Nonempty) {u : WithTop T} :
    upperBound S ≤ u ↔ ∀ s ∈ S, (s : WithTop T) ≤ u := by
  rw [upperBound, isLUB_le_iff (WithTop.isLUB_sSup' (hS.image _)), mem_upperBounds,
    Set.forall_mem_image]

theorem lowerBound_le_upperBound {S : Set T} (hS : S.Nonempty) :
    (lowerBound S).map ((↑) : T → WithTop T) ≤
      ((upperBound S : WithTop T) : WithBot (WithTop T)) := by
  refine WithBot.le_coe_iff.2 fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := WithBot.map_eq_some_iff.1 hx
  obtain ⟨s, hs⟩ := hS
  have h₁ : (a : WithBot T) ≤ s := ha ▸ (le_lowerBound_iff ⟨s, hs⟩).1 le_rfl s hs
  exact (WithTop.coe_le_coe.2 (WithBot.coe_le_coe.1 h₁)).trans
    ((upperBound_le_iff ⟨s, hs⟩).1 le_rfl s hs)

open Classical in
-- The abstraction `α`: `α ∅ = ⊥` and `α S = [inf S, sup S]` for a nonempty set `S`.
def abstraction (S : Set T) : IntervalLattice T :=
  if hS : S.Nonempty then
    ((⟨lowerBound S, upperBound S, lowerBound_le_upperBound hS⟩ : ExtInterval T) :
      IntervalLattice T)
  else ⊥

attribute [nolint docBlame] abstraction

theorem abstraction_empty : abstraction (∅ : Set T) = ⊥ := by
  rw [abstraction, dite_eq_right Set.not_nonempty_empty]

theorem gc : GaloisConnection (abstraction (T := T)) concretization := by
  intro S I
  by_cases hS : S.Nonempty
  · rw [abstraction, dite_eq_left hS]
    induction I using WithBot.recBotCoe with
    | bot =>
      refine ⟨fun h => absurd h (WithBot.not_coe_le_bot _), fun h => ?_⟩
      obtain ⟨s, hs⟩ := hS
      exact absurd (h hs) (Set.notMem_empty s)
    | coe J =>
      rw [WithBot.coe_le_coe, ExtInterval.le_def]
      change J.lower ≤ lowerBound S ∧ upperBound S ≤ J.upper ↔ _
      rw [le_lowerBound_iff hS, upperBound_le_iff hS]
      exact ⟨fun h s hs => ⟨h.1 s hs, h.2 s hs⟩,
        fun h => ⟨fun s hs => (h hs).1, fun s hs => (h hs).2⟩⟩
  · rw [abstraction, dite_eq_right hS, Set.not_nonempty_iff_eq_empty.1 hS]
    exact ⟨fun _ => Set.empty_subset _, fun _ => bot_le⟩

variable [NoMinOrder T] [NoMaxOrder T] [Nonempty T]

omit [NoMinOrder T] [NoMaxOrder T] in
theorem concretization_coe_nonempty (J : ExtInterval T) :
    (concretization (J : IntervalLattice T)).Nonempty := by
  obtain ⟨l, u, h⟩ := J
  induction l using WithBot.recBotCoe with
  | coe a => exact ⟨a, le_rfl, WithBot.coe_le_coe.1 h⟩
  | bot =>
    induction u using WithTop.recTopCoe with
    | top =>
      obtain ⟨t⟩ := ‹Nonempty T›
      exact ⟨t, bot_le, le_top⟩
    | coe b => exact ⟨b, bot_le, le_rfl⟩

theorem le_abstraction_concretization (I : IntervalLattice T) :
    I ≤ abstraction (concretization I) := by
  induction I using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe J =>
    have hne := concretization_coe_nonempty J
    rw [abstraction, dite_eq_left hne, WithBot.coe_le_coe, ExtInterval.le_def]
    change lowerBound _ ≤ J.lower ∧ J.upper ≤ upperBound _
    obtain ⟨l, u, h⟩ := J
    constructor
    · induction l using WithBot.recBotCoe with
      | coe a => exact (le_lowerBound_iff hne).1 le_rfl a ⟨le_rfl, WithBot.coe_le_coe.1 h⟩
      | bot =>
        -- The concretization of `[−∞, u]` has no lower bound in `T`.
        refine not_lt.1 fun hlt => ?_
        obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.1 hlt.ne'
        have hlow := (le_lowerBound_iff hne).1 hm.le
        obtain ⟨t, ht⟩ := hne
        obtain ⟨m', hm'⟩ := exists_lt m
        have hmem : m' ∈ concretization ((⟨⊥, u, h⟩ : ExtInterval T) : IntervalLattice T) :=
          ⟨bot_le,
            (WithTop.coe_le_coe.2 (hm'.le.trans (WithBot.coe_le_coe.1 (hlow t ht)))).trans ht.2⟩
        exact (WithBot.coe_le_coe.1 (hlow m' hmem)).not_gt hm'
    · induction u using WithTop.recTopCoe with
      | coe b =>
        refine (upperBound_le_iff hne).1 le_rfl b ⟨?_, le_rfl⟩
        induction l using WithBot.recBotCoe with
        | bot => exact bot_le
        | coe a => exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 h))
      | top =>
        -- The concretization of `[l, +∞]` has no upper bound in `T`.
        refine not_lt.1 fun hlt => ?_
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hlt.ne
        have hup := (upperBound_le_iff hne).1 hm.ge
        obtain ⟨t, ht⟩ := hne
        obtain ⟨m', hm'⟩ := exists_gt m
        have hmem : m' ∈ concretization ((⟨l, ⊤, h⟩ : ExtInterval T) : IntervalLattice T) :=
          ⟨ht.1.trans (WithBot.coe_le_coe.2 ((WithTop.coe_le_coe.1 (hup t ht)).trans hm'.le)),
            le_top⟩
        exact (WithTop.coe_le_coe.1 (hup m' hmem)).not_gt hm'

-- The Galois insertion between `(Set T, ⊆)` and the interval lattice.
def galoisInsertion : GaloisInsertion (abstraction (T := T)) concretization :=
  gc.toGaloisInsertion le_abstraction_concretization

attribute [nolint docBlame] galoisInsertion

-- The complete-lattice structure that the Galois insertion lifts from the powerset
-- (`GaloisInsertion.liftCompleteLattice`), with the page's `⊥` and `⊤ = [−∞, +∞]`.
abbrev completeLattice : CompleteLattice (IntervalLattice T) :=
  { galoisInsertion.liftCompleteLattice with
    top := ((⟨⊥, ⊤, bot_le⟩ : ExtInterval T) : IntervalLattice T)
    le_top := fun I => by
      induction I using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe J => exact WithBot.coe_le_coe.2 ⟨bot_le, le_top⟩
    bot := ⊥
    bot_le := fun _ => bot_le }

attribute [nolint docBlame] completeLattice

-- The complete lattice of intervals: the first part of `intervalAbstractDomain`.
instance instCompleteLattice : CompleteLattice (IntervalLattice T) :=
  completeLattice

theorem coe_sup_coe {I J K : ExtInterval T} (hl : K.lower = min I.lower J.lower)
    (hu : K.upper = max I.upper J.upper) : (I : IntervalLattice T) ⊔ J = K := by
  refine isLUB_pair.unique ⟨?_, fun L hL => ?_⟩
  · rintro _ (rfl | rfl)
    · exact WithBot.coe_le_coe.2 ⟨hl ▸ min_le_left _ _, hu ▸ le_max_left _ _⟩
    · exact WithBot.coe_le_coe.2 ⟨hl ▸ min_le_right _ _, hu ▸ le_max_right _ _⟩
  · have hI : (I : IntervalLattice T) ≤ L := hL (Set.mem_insert _ _)
    have hJ : (J : IntervalLattice T) ≤ L := hL (Set.mem_insert_of_mem _ rfl)
    induction L using WithBot.recBotCoe with
    | bot => exact absurd hI (WithBot.not_coe_le_bot _)
    | coe L =>
      obtain ⟨hI₁, hI₂⟩ := WithBot.coe_le_coe.1 hI
      obtain ⟨hJ₁, hJ₂⟩ := WithBot.coe_le_coe.1 hJ
      exact WithBot.coe_le_coe.2 ⟨hl ▸ le_min hI₁ hJ₁, hu ▸ max_le hI₂ hJ₂⟩

theorem coe_inf_coe {I J K : ExtInterval T} (hl : K.lower = max I.lower J.lower)
    (hu : K.upper = min I.upper J.upper) : (I : IntervalLattice T) ⊓ J = K := by
  refine isGLB_pair.unique ⟨?_, fun L hL => ?_⟩
  · rintro _ (rfl | rfl)
    · exact WithBot.coe_le_coe.2 ⟨hl ▸ le_max_left _ _, hu ▸ min_le_left _ _⟩
    · exact WithBot.coe_le_coe.2 ⟨hl ▸ le_max_right _ _, hu ▸ min_le_right _ _⟩
  · have hI : L ≤ (I : IntervalLattice T) := hL (Set.mem_insert _ _)
    have hJ : L ≤ (J : IntervalLattice T) := hL (Set.mem_insert_of_mem _ rfl)
    induction L using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe L =>
      obtain ⟨hI₁, hI₂⟩ := WithBot.coe_le_coe.1 hI
      obtain ⟨hJ₁, hJ₂⟩ := WithBot.coe_le_coe.1 hJ
      exact WithBot.coe_le_coe.2 ⟨hl ▸ max_le hI₁ hJ₁, hu ▸ le_min hI₂ hJ₂⟩

theorem coe_inf_coe_eq_bot {I J : ExtInterval T}
    (h : ¬(max I.lower J.lower).map ((↑) : T → WithTop T) ≤
      ((min I.upper J.upper : WithTop T) : WithBot (WithTop T))) :
    (I : IntervalLattice T) ⊓ J = ⊥ := by
  refine isGLB_pair.unique ⟨fun _ _ => bot_le, fun L hL => ?_⟩
  have hI : L ≤ (I : IntervalLattice T) := hL (Set.mem_insert _ _)
  have hJ : L ≤ (J : IntervalLattice T) := hL (Set.mem_insert_of_mem _ rfl)
  induction L using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe L =>
    obtain ⟨hI₁, hI₂⟩ := WithBot.coe_le_coe.1 hI
    obtain ⟨hJ₁, hJ₂⟩ := WithBot.coe_le_coe.1 hJ
    refine absurd (((Monotone.withBot_map fun _ _ h => WithTop.coe_le_coe.2 h)
      (max_le hI₁ hJ₁)).trans (L.lower_le_upper.trans (WithBot.coe_le_coe.2 (le_min hI₂ hJ₂))))
      h

/-- **The integer interval lattice has infinite ascending height.** Let $\mathcal I(\mathbb Z)$ be
the lattice of integer intervals ordered by inclusion $\sqsubseteq$, with strict order $\sqsubset$,
and let $\alpha$ be its abstraction map, which sends a nonempty set $S \subseteq \mathbb Z$ to the
interval $[\inf S, \sup S]$. For $n \in \mathbb N$, the abstraction of
$\{z \in \mathbb Z \mid 0 \le z \le n\}$ is the interval $[0, n]$, and these intervals form an
infinite strictly ascending chain: $[0, m] \sqsubset [0, n]$ whenever $m < n$.

Source: as stated on the repository page [Interval abstract domain and Galois
insertion](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/ComputerScience/programming-language-semantics/abstract-interpretation/numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md),
which credits [P. Cousot and R. Cousot, *Abstract interpretation: a unified lattice model for static
analysis of programs by construction or approximation of fixpoints* (Section 7)][cousot1977abstract]
and [A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*
(Section 4.2)][mine2017tutorialjournal] (not read; unverified). -/
theorem strictMono_abstraction_Icc :
    StrictMono fun n : ℕ => abstraction (Set.Icc (0 : ℤ) n) := by
  intro m n hmn
  dsimp only
  have hm : (Set.Icc (0 : ℤ) m).Nonempty := ⟨0, le_rfl, by omega⟩
  refine lt_of_le_of_ne (gc.monotone_l (Set.Icc_subset_Icc le_rfl (by omega))) fun he => ?_
  -- `n` lies in `γ (α [0, n]) = γ (α [0, m])`, so it is at most the upper endpoint `m`.
  have hn := gc.le_u_l (Set.Icc (0 : ℤ) n) ⟨by omega, le_rfl⟩
  rw [← he, abstraction, dite_eq_left hm] at hn
  have hup : upperBound (Set.Icc (0 : ℤ) m) ≤ ((m : ℤ) : WithTop ℤ) :=
    (upperBound_le_iff hm).2 fun s hs => WithTop.coe_le_coe.2 hs.2
  have := WithTop.coe_le_coe.1 ((mem_concretization_coe.1 hn).2.trans hup)
  omega

/-- **The integer interval lattice has infinite descending height.** Let $\mathcal I(\mathbb Z)$ be
the lattice of integer intervals ordered by inclusion $\sqsubseteq$, with strict order $\sqsubset$,
and let $\alpha$ be its abstraction map, which sends a nonempty set $S \subseteq \mathbb Z$ to the
interval $[\inf S, \sup S]$, with $\sup S = +\infty$ when $S$ has no upper bound. For
$n \in \mathbb N$, the abstraction of $\{z \in \mathbb Z \mid z \ge n\}$ is the interval
$[n, +\infty]$, and these intervals form an infinite strictly descending chain:
$[n, +\infty] \sqsubset [m, +\infty]$ whenever $m < n$.

Source: as stated on the repository page [Interval abstract domain and Galois
insertion](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/ComputerScience/programming-language-semantics/abstract-interpretation/numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md),
which credits [P. Cousot and R. Cousot, *Abstract interpretation: a unified lattice model for static
analysis of programs by construction or approximation of fixpoints* (Section 7)][cousot1977abstract]
and [A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*
(Section 4.2)][mine2017tutorialjournal] (not read; unverified). -/
theorem strictAnti_abstraction_Ici :
    StrictAnti fun n : ℕ => abstraction (Set.Ici (n : ℤ)) := by
  intro m n hmn
  dsimp only
  have hn : (Set.Ici (n : ℤ)).Nonempty := ⟨n, Set.mem_Ici.2 le_rfl⟩
  refine lt_of_le_of_ne (gc.monotone_l (Set.Ici_subset_Ici.2 (by omega))) fun he => ?_
  -- `m` lies in `γ (α [m, +∞]) = γ (α [n, +∞])`, so it is at least the lower endpoint `n`.
  have hm := gc.le_u_l (Set.Ici (m : ℤ)) (Set.mem_Ici.2 le_rfl)
  rw [← he, abstraction, dite_eq_left hn] at hm
  have hlow : ((n : ℤ) : WithBot ℤ) ≤ lowerBound (Set.Ici (n : ℤ)) :=
    (le_lowerBound_iff hn).2 fun s hs => WithBot.coe_le_coe.2 hs
  have := WithBot.coe_le_coe.1 (hlow.trans (mem_concretization_coe.1 hm).1)
  omega

end IntervalLattice

-- The non-relational box domain over a finite set `V` of variables: `⊥_V` or a map
-- `V → ExtInterval T`.
@[nolint unusedArguments docBlame]
abbrev IntervalBox (V T : Type*) [ConditionallyCompleteLinearOrder T] [Finite V] : Type _ :=
  WithBot (V → ExtInterval T)

-- The concretization of a box: `γ_V ⊥_V = ∅` and `γ_V ρ = {σ | ∀ v, σ v ∈ γ (ρ v)}`.
def IntervalBox.concretization {V : Type*} [Finite V] (B : IntervalBox V T) : Set (V → T) :=
  WithBot.recBotCoe ∅
    (fun ρ => {σ | ∀ v, σ v ∈ IntervalLattice.concretization (ρ v : IntervalLattice T)}) B

attribute [nolint docBlame] IntervalBox.concretization

end Domain

/-- **Interval abstract domain and Galois insertion.** Let $T$ be the integers $\mathbb Z$ or the
reals $\mathbb R$ (the definition here allows, more generally, any nonempty conditionally complete
linear order with no least or greatest element), and $\overline T = T \cup \{-\infty, +\infty\}$
with $-\infty < t < +\infty$ for all $t \in T$. The *interval lattice*

$$\mathcal I(T) = \{\bot\} \cup \{[a, b] \mid a \in T \cup \{-\infty\},\ b \in T \cup \{+\infty\},\
a \le b\}$$

(`IntervalLattice T`, with nonempty intervals `ExtInterval T`) is ordered by $\bot \sqsubseteq I$
for all $I$ and $[a, b] \sqsubseteq [c, d] \iff c \le a \land b \le d$, with top element
$\top = [-\infty, +\infty]$. On nonempty intervals, binary joins and meets are
$[a, b] \sqcup [c, d] = [\min(a, c), \max(b, d)]$, and $[a, b] \sqcap [c, d] =
[\max(a, c), \min(b, d)]$ if $\max(a, c) \le \min(b, d)$ and $\bot$ otherwise
(`IntervalLattice.coe_sup_coe`, `IntervalLattice.coe_inf_coe`,
`IntervalLattice.coe_inf_coe_eq_bot`). Arbitrary suprema and infima exist, making $\mathcal I(T)$
a complete lattice. For $T = \mathbb Z$ it has infinite ascending and descending height: the chains
$[0, 0] \sqsubset [0, 1] \sqsubset [0, 2] \sqsubset \cdots$ and
$[0, +\infty] \sqsupset [1, +\infty] \sqsupset [2, +\infty] \sqsupset \cdots$ are strict
(`IntervalLattice.strictMono_abstraction_Icc`, `IntervalLattice.strictAnti_abstraction_Ici`).

The concretization and abstraction maps between $(\mathcal P(T), \subseteq)$ and $\mathcal I(T)$
are $\gamma(\bot) = \emptyset$, $\gamma([a, b]) = \{t \in T \mid a \le t \le b\}$
(`IntervalLattice.concretization`), $\alpha(\emptyset) = \bot$ and
$\alpha(S) = [\inf S, \sup S]$ for $S \neq \emptyset$, with $\inf S = -\infty$ when $S$ has no
lower bound and $\sup S = +\infty$ when it has no upper bound (`IntervalLattice.abstraction`).
They form a Galois insertion (`IntervalLattice.galoisInsertion`):
$\alpha(S) \sqsubseteq I \iff S \subseteq \gamma(I)$, and $\alpha \circ \gamma = \mathrm{id}$.

For a finite set $V$ of program variables, the *non-relational box domain* $\mathcal I(T)^V$
(`IntervalBox V T`) consists of $\bot_V$ together with all total maps
$\rho : V \to \mathcal I(T) \setminus \{\bot\}$, with concretization $\gamma_V(\bot_V) = \emptyset$
and $\gamma_V(\rho) = \{\sigma : V \to T \mid \forall v \in V,\ \sigma(v) \in \gamma(\rho(v))\}$
(`IntervalBox.concretization`).

Source: the interval domain over $\mathbb Z$ or $\mathbb R$ is in [P. Cousot and R. Cousot,
*Abstract interpretation: a unified lattice model for static analysis of programs by construction
or approximation of fixpoints* (Section 7) (not read; unverified)][cousot1977abstract].

Source: the interval domain over $\mathbb Z$ or $\mathbb R$ is in [A. Miné, *Tutorial on Static
Inference of Numeric Invariants by Abstract Interpretation* (Section 4.2)
(not read; unverified)][mine2017tutorialjournal]. -/
def intervalAbstractDomain (T V : Type*) [ConditionallyCompleteLinearOrder T] [NoMinOrder T]
    [NoMaxOrder T] [Nonempty T] [Finite V] :
    CompleteLattice (IntervalLattice T) ×
      GaloisInsertion (IntervalLattice.abstraction (T := T)) IntervalLattice.concretization ×
      (IntervalBox V T → Set (V → T)) :=
  ⟨IntervalLattice.completeLattice, IntervalLattice.galoisInsertion, IntervalBox.concretization⟩

end Cslib.AbstractInterpretation
