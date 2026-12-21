/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.FixedPoints.Finset

/-!
# Houdini: exact candidate elimination and the greatest inductive subset

Fix a type of stores `S`, an entry predicate `I` and a loop guard `G` on `S`, a relation
`T s t` for a normally completed body step, and a finite type `ι` of candidate names, each
interpreted as a predicate `p i : S → Prop`. Names, not predicates, are compared for
membership, so distinct names may have the same interpretation. For an active set
`A : Finset ι`, candidate `i` passes the exact check `Keep I G T p A i` when every entry store
satisfies `p i` and every guarded body step from a store satisfying all active candidates ends in
a store satisfying `p i`. One round, `exactFilter I G T p A`, keeps the members of `A` that pass,
all checked against the same `A`. Houdini starts from the whole candidate set and iterates
rounds; `active I G T p n` is the active set after `n` rounds.

## Main definitions

- `Houdini.Keep`: the exact initiation and preservation check of one candidate.
- `Houdini.exactFilter`: one round, filtering the active set by `Keep`.
- `Houdini.active`: the active set after `n` rounds from the whole candidate set.

## Main results

- `Houdini.exactFilter_subset`, `Houdini.exactFilter_mono`: a round is contracting and monotone.
- `Houdini.exactFilter_eq_self_iff`: a set is fixed by a round exactly when the conjunction of its
  candidates holds at entry and is preserved by every guarded body step.
- `Houdini.greatest_subset`: the active set after `|ι|` rounds is fixed and contains every fixed
  set of candidates.
- `Houdini.first_eq_le_card`: stopping at the first round that changes nothing returns that set.
  There are at most `|ι|` strict reductions before the final equality check.

## References

- C. Flanagan, R. Joshi and K. R. M. Leino, *Annotation Inference for Modular Checkers*,
  Information Processing Letters (2001), §§1–2.
- C. Flanagan and K. R. M. Leino, *Houdini, an Annotation Assistant for ESC/Java*, FME 2001, §2.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.Houdini

variable {S ι : Type*} (I G : S → Prop) (T : S → S → Prop) (p : ι → S → Prop)

/-- **The exact check of one Houdini candidate.** Let `S` be a type of stores, `I` an entry
predicate and `G` a loop guard on `S`, `T s t` the relation of a normally completed body step, and
`p i : S → Prop` the interpretation of candidate name `i`. For an active set `A` of candidate
names, candidate `i` is kept when
$$(\forall s,\ I(s) \Rightarrow p_i(s)) \land
  (\forall s\, t,\ (\forall j \in A,\ p_j(s)) \land G(s) \land T(s, t) \Rightarrow p_i(t)).$$
The source store of the preservation check satisfies every active candidate.

Source: C. Flanagan, R. Joshi and K. R. M. Leino, *Annotation Inference for Modular Checkers*,
Information Processing Letters (2001), §§1–2. -/
def Keep (A : Finset ι) (i : ι) : Prop :=
  (∀ s, I s → p i s) ∧ ∀ s t, (∀ j ∈ A, p j s) → G s → T s t → p i t

open Classical in
/-- **One round of Houdini candidate elimination.** For an active set `A` of candidate names, the
round returns $K(A) = \{i \in A \mid \operatorname{keep}(A, i)\}$, where `Keep I G T p A i` is the
exact initiation and preservation check of candidate `i` against the whole active set `A`. All
candidates of a round are checked against the same `A`. A predicate on arbitrary stores need not
be decidable, so this operator is noncomputable; running it needs a checker that decides `Keep`.

Source: C. Flanagan and K. R. M. Leino, *Houdini, an Annotation Assistant for ESC/Java*, FME 2001,
§2. -/
noncomputable def exactFilter (A : Finset ι) : Finset ι :=
  A.filter (Keep I G T p A)

/-- **The active candidates after `n` Houdini rounds.** For a finite type `ι` of candidate names,
`active I G T p n` is $A_n$, where $A_0$ is the set of all candidates and
$A_{n+1} = K(A_n)$ for the round `exactFilter I G T p`. -/
noncomputable def active [Fintype ι] (n : ℕ) : Finset ι :=
  (exactFilter I G T p)^[n] Finset.univ

variable {I G T p}

theorem mem_exactFilter {A : Finset ι} {i : ι} :
    i ∈ exactFilter I G T p A ↔ i ∈ A ∧ Keep I G T p A i := by
  simp only [exactFilter, Finset.mem_filter]

/-- **A Houdini round only removes candidates.** For every active set $A$,
$K(A) \subseteq A$. -/
theorem exactFilter_subset (A : Finset ι) : exactFilter I G T p A ⊆ A :=
  fun _ hi => (mem_exactFilter.1 hi).1

/-- **A Houdini round is monotone.** If $A \subseteq B$ then $K(A) \subseteq K(B)$: the initiation
check of a candidate does not depend on the active set, and a store satisfying every candidate of
$B$ satisfies every candidate of $A$, so each preservation check under $B$ was already made under
$A$. -/
theorem exactFilter_mono : Monotone (exactFilter I G T p) := by
  intro A B hAB i hi
  rw [mem_exactFilter] at hi ⊢
  obtain ⟨hiA, hinit, hpres⟩ := hi
  exact ⟨hAB hiA, hinit, fun s t hB hG hT => hpres s t (fun j hj => hB j (hAB hj)) hG hT⟩

/-- **The sets fixed by a Houdini round are those with inductive conjunctions.** For a set $B$ of
candidate names, $K(B) = B$ exactly when the conjunction $J_B(s) \iff \forall i \in B,\ p_i(s)$
holds at every entry store and is preserved by every guarded body step:
$$(\forall s,\ I(s) \Rightarrow J_B(s)) \land
  (\forall s\, t,\ J_B(s) \land G(s) \land T(s, t) \Rightarrow J_B(t)).$$
This includes $B = \varnothing$, whose conjunction is true. -/
theorem exactFilter_eq_self_iff {B : Finset ι} :
    exactFilter I G T p B = B ↔
      (∀ s, I s → ∀ i ∈ B, p i s) ∧
        ∀ s t, (∀ i ∈ B, p i s) → G s → T s t → ∀ i ∈ B, p i t := by
  constructor
  · intro h
    have hkeep : ∀ i ∈ B, Keep I G T p B i := fun i hi =>
      (mem_exactFilter.1 (by rwa [h])).2
    exact ⟨fun s hs i hi => (hkeep i hi).1 s hs,
      fun s t hB hG hT i hi => (hkeep i hi).2 s t hB hG hT⟩
  · rintro ⟨hinit, hpres⟩
    refine Finset.Subset.antisymm (exactFilter_subset B) fun i hi => ?_
    rw [mem_exactFilter]
    exact ⟨hi, fun s hs => hinit s hs i hi, fun s t hB hG hT => hpres s t hB hG hT i hi⟩

variable [Fintype ι]

theorem active_zero : active I G T p 0 = Finset.univ := rfl

theorem active_succ (n : ℕ) :
    active I G T p (n + 1) = exactFilter I G T p (active I G T p n) :=
  Function.iterate_succ_apply' _ _ _

/-- **Houdini's active sets decrease.** $A_{n+1} \subseteq A_n$ for every $n$. -/
theorem active_succ_subset (n : ℕ) : active I G T p (n + 1) ⊆ active I G T p n := by
  rw [active_succ]
  exact exactFilter_subset _

/-- The active set after `|ι|` rounds is the finite greatest fixed point of the round. -/
theorem active_card_eq_gfpFin :
    active I G T p (Fintype.card ι) = Finset.gfpFin (exactFilter I G T p) := rfl

/-- **The active set after `|ι|` rounds is fixed.** -/
theorem exactFilter_active_card :
    exactFilter I G T p (active I G T p (Fintype.card ι)) = active I G T p (Fintype.card ι) :=
  Finset.gfpFin_fixed exactFilter_mono

/-- **Every fixed set lies in the active set after `|ι|` rounds.** -/
theorem subset_active_card_of_exactFilter_eq {B : Finset ι} (hB : exactFilter I G T p B = B) :
    B ⊆ active I G T p (Fintype.card ι) :=
  Finset.le_gfpFin exactFilter_mono fun _ hi => by rwa [hB]

/-- A set contained in its own round lies in every active set. -/
theorem subset_active_of_subset_exactFilter {B : Finset ι} (hB : B ⊆ exactFilter I G T p B)
    (n : ℕ) : B ⊆ active I G T p n := by
  induction n with
  | zero => exact Finset.subset_univ B
  | succ n ih =>
      rw [active_succ]
      exact hB.trans (exactFilter_mono ih)

/-- **Any active set fixed by a round is the active set after `|ι|` rounds.** -/
theorem active_eq_active_card_of_exactFilter_eq {n : ℕ}
    (hn : exactFilter I G T p (active I G T p n) = active I G T p n) :
    active I G T p n = active I G T p (Fintype.card ι) :=
  Finset.Subset.antisymm (subset_active_card_of_exactFilter_eq hn)
    (subset_active_of_subset_exactFilter (fun _ hi => by rwa [exactFilter_active_card]) n)

variable (I G T p) in
/-- **Houdini returns the greatest inductive subset of its candidates.** Let `ι` be the finite
type of candidate names $C$, let $K$ be the exact round `exactFilter I G T p`, and let
$A_0 = C$, $A_{n+1} = K(A_n)$. Then $A_* = A_{|C|}$ satisfies
$$A_* \subseteq C,\qquad K(A_*) = A_*,\qquad
  \forall B \subseteq C,\ K(B) = B \Rightarrow B \subseteq A_*.$$
By `exactFilter_eq_self_iff` the fixed sets are exactly those whose conjunctions are inductive,
so $A_*$ is the greatest such set under inclusion, and its conjunction entails that of every other
one.

The round is contracting and monotone (`exactFilter_subset`, `exactFilter_mono`), so iteration
from the whole candidate set reaches a fixed point within $|C|$ rounds (`Finset.gfpFin_fixed`)
that contains every post-fixed point (`Finset.le_gfpFin`).

Source: C. Flanagan, R. Joshi and K. R. M. Leino, *Annotation Inference for Modular Checkers*,
Information Processing Letters (2001), §§1–2, (AA0)–(AA2). -/
theorem greatest_subset :
    active I G T p (Fintype.card ι) ⊆ Finset.univ ∧
      exactFilter I G T p (active I G T p (Fintype.card ι)) = active I G T p (Fintype.card ι) ∧
      ∀ B : Finset ι, exactFilter I G T p B = B → B ⊆ active I G T p (Fintype.card ι) :=
  ⟨Finset.subset_univ _, exactFilter_active_card,
    fun _ hB => subset_active_card_of_exactFilter_eq hB⟩

/-- **Houdini stops at its first unchanged round with the greatest inductive subset.** If $n$ is
the first index with $A_{n+1} = A_n$, then $n \le |C|$, the returned set $A_n$ is
$A_* = A_{|C|}$, and every later active set equals $A_n$.

Source: C. Flanagan and K. R. M. Leino, *Houdini, an Annotation Assistant for ESC/Java*, FME 2001,
§2. -/
theorem first_eq_le_card {n : ℕ} (hn : active I G T p (n + 1) = active I G T p n)
    (hfirst : ∀ m < n, active I G T p (m + 1) ≠ active I G T p m) :
    n ≤ Fintype.card ι ∧ active I G T p n = active I G T p (Fintype.card ι) ∧
      ∀ k, n ≤ k → active I G T p k = active I G T p n := by
  have hfix : exactFilter I G T p (active I G T p n) = active I G T p n := by
    rw [← active_succ]
    exact hn
  refine ⟨?_, active_eq_active_card_of_exactFilter_eq hfix, ?_⟩
  · rcases Nat.lt_or_ge (Fintype.card ι) n with h | h
    · refine absurd ?_ (hfirst _ h)
      rw [active_succ]
      exact exactFilter_active_card
    · exact h
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold active
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact Function.iterate_fixed hfix j

end Cslib.StaticAnalysis.Houdini
