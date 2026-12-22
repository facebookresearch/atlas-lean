/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.ManyToMany
import Mathlib.Tactic

/-!
# A core matching need not be individually rational

Example 2.1 of Echenique and Oviedo: a market with three workers and three firms whose core
matching `μ̂`, which matches every agent with two agents of the other side, is not individually
rational, while the matching `μ` of each worker with one firm is setwise stable and pairwise stable
but not a core matching, all the agents blocking it with `μ̂`.

## Main results

* `core_not_individuallyRational`: in every market whose agents rank the sets of partners as in
  the example, `μ̂` is a core matching that is not individually rational, and `μ` is setwise and
  pairwise stable but not a core matching.

## Implementation notes

The workers and the firms are `Fin 3`, the worker `wᵢ` and the firm `fᵢ` being `i - 1`. With these
indices, worker `i` and firm `i` rank the same sets (`ranking i`): `{i + 2}`, `{i + 1, i + 2}`,
`{i, i + 2}`, `{i}` and `{i + 1}`, with the indices taken mod `3`. The theorem holds for every
market with these rankings above `∅` and every other set below it (`RanksAboveEmpty`), whatever
the order of the sets below `∅`. `coreMatching` is `μ̂`, matching each agent `i` with the agents
`i + 1` and `i + 2` of the other side, and `diagonalMatching` is `μ`.

The proofs compare sets by their positions in the rankings, which decide every comparison and
choice that the arguments need. The core argument is the example's: in a block of `μ̂` every
member keeps its best partner `i + 2`, so the coalition is closed under `i ↦ i + 2` and holds every
agent, and a member better off drops a partner who still holds it. In a setwise block of `μ` every
member takes its best set `{i + 2}`, a new partner, which takes its own best set, without the
member.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read),
  Example 2.1 and Section 4.1.
-/

@[expose] public section

set_option autoImplicit false

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.ManyToManyMatching.CoreCounterexample

open MathlibExt.GameTheory.ManyToManyMatching

/-! ### The market and the two matchings -/

-- The ranking, from best to worst, of worker `i` and of firm `i`, for `i : Fin 3`: the sets
-- `{i + 2}`, `{i + 1, i + 2}`, `{i, i + 2}`, `{i}` and `{i + 1}` of partners.
@[nolint docBlame]
def ranking (i : Fin 3) : List (Finset (Fin 3)) :=
  [{i + 2}, {i + 1, i + 2}, {i, i + 2}, {i}, {i + 1}]

-- A preference ranks the sets of `L` from best to worst, all above `∅`, and every other set
-- below `∅`.
@[nolint docBlame]
def RanksAboveEmpty {α : Type*} (P : StrictTotalOrder (Finset α)) (L : List (Finset α)) : Prop :=
  (L ++ [∅]).Pairwise P.lt ∧ ∀ T, T ∉ L → T ≠ ∅ → P.lt ∅ T

-- The matching of each worker `i` with the two firms other than `i`.
@[nolint docBlame]
def coreMatching : Matching (Fin 3) (Fin 3) where
  firms w := {w + 1, w + 2}
  workers f := {f + 1, f + 2}
  mem_firms_iff := by decide

-- The matching of each worker `i` with the firm `i`.
@[nolint docBlame]
def diagonalMatching : Matching (Fin 3) (Fin 3) where
  firms w := {w}
  workers f := {f}
  mem_firms_iff := by decide

/-! ### Comparing sets by their position in a ranking -/

-- The position of a set in the ranking `L` followed by `∅`, and `L.length + 1` for the other
-- sets.
private def rank (L : List (Finset (Fin 3))) (X : Finset (Fin 3)) : ℕ :=
  if X ∈ L ++ [∅] then (L ++ [∅]).idxOf X else L.length + 1

-- A set of smaller position is preferred.
private theorem lt_of_rank_lt {P : StrictTotalOrder (Finset (Fin 3))} {L : List (Finset (Fin 3))}
    (h : RanksAboveEmpty P L) {X Y : Finset (Fin 3)} (hXY : rank L X < rank L Y) : P.lt X Y := by
  unfold rank at hXY
  by_cases hX : X ∈ L ++ [∅]
  · by_cases hY : Y ∈ L ++ [∅]
    · simp only [hX, hY, ↓reduceIte] at hXY
      have hlen : (L ++ [∅]).idxOf Y < (L ++ [∅]).length := List.idxOf_lt_length_iff.mpr hY
      have := List.pairwise_iff_getElem.mp h.1 _ _ (hXY.trans hlen) hlen hXY
      simpa only [List.getElem_idxOf] using this
    · have hYL : Y ∉ L := fun hm => hY (List.mem_append_left _ hm)
      have hY0 : Y ≠ ∅ := fun he => hY (by simp [he])
      have h0Y := h.2 Y hYL hY0
      rcases List.mem_append.mp hX with hXL | hX0
      · exact P.trans ((List.pairwise_append.mp h.1).2.2 X hXL ∅ (by simp)) h0Y
      · rw [List.mem_singleton.mp hX0]
        exact h0Y
  · simp only [hX, ↓reduceIte] at hXY
    split_ifs at hXY with hY
    · have := List.idxOf_lt_length_iff.mpr hY
      simp only [List.length_append, List.length_singleton] at this
      omega
    · omega

-- A preferred set has no larger position.
private theorem rank_le_of_lt {P : StrictTotalOrder (Finset (Fin 3))} {L : List (Finset (Fin 3))}
    (h : RanksAboveEmpty P L) {X Y : Finset (Fin 3)} (hlt : P.lt X Y) : rank L X ≤ rank L Y := by
  by_contra hc
  exact P.irrefl _ (P.trans hlt (lt_of_rank_lt h (not_le.mp hc)))

-- The choice from `S` is the subset of `S` of least position.
private theorem choice_eq_of_rank {P : StrictTotalOrder (Finset (Fin 3))}
    {L : List (Finset (Fin 3))} (h : RanksAboveEmpty P L) {S C : Finset (Fin 3)} (hC : C ⊆ S)
    (hmin : ∀ T ⊆ S, T ≠ C → rank L C < rank L T) : choice P S = C :=
  choice_eq_of_forall_lt P hC fun T hT hne => lt_of_rank_lt h (hmin T hT hne)

/-! ### Facts about the rankings, checked by computation -/

-- The best set `{i + 2}` comes before every other set.
private theorem rank_top_lt : ∀ i : Fin 3, ∀ T : Finset (Fin 3), T ≠ {i + 2} →
    rank (ranking i) {i + 2} < rank (ranking i) T := by
  decide

-- The sets no worse than `{i + 1, i + 2}` contain `i + 2`.
private theorem mem_of_rank_le_second : ∀ i : Fin 3, ∀ X : Finset (Fin 3),
    rank (ranking i) X ≤ rank (ranking i) {i + 1, i + 2} → i + 2 ∈ X := by
  decide

-- The only set better than `{i + 1, i + 2}` is `{i + 2}`.
private theorem eq_of_rank_le_second : ∀ i : Fin 3, ∀ X : Finset (Fin 3),
    rank (ranking i) X ≤ rank (ranking i) {i + 1, i + 2} → X ≠ {i + 1, i + 2} → X = {i + 2} := by
  decide

-- The sets better than `{i}` are `{i + 2}` and sets strictly containing it.
private theorem of_rank_le_diagonal : ∀ i : Fin 3, ∀ X : Finset (Fin 3),
    rank (ranking i) X ≤ rank (ranking i) {i} → X ≠ {i} →
      X = {i + 2} ∨ ({i + 2} ⊆ X ∧ X ≠ {i + 2}) := by
  decide

-- `{i}` comes before its subsets other than itself.
private theorem rank_diagonal_lt : ∀ i : Fin 3, ∀ T : Finset (Fin 3), T ⊆ {i} → T ≠ {i} →
    rank (ranking i) {i} < rank (ranking i) T := by
  decide

-- `{i}` comes before the subsets of `{i + 1, i}` other than itself.
private theorem rank_diagonal_lt_of_subset : ∀ i : Fin 3, ∀ T : Finset (Fin 3),
    T ⊆ insert (i + 1) {i} → T ≠ {i} → rank (ranking i) {i} < rank (ranking i) T := by
  decide

-- `{i + 1, i + 2}` comes before `{i}`.
private theorem rank_second_lt_diagonal : ∀ i : Fin 3,
    rank (ranking i) {i + 1, i + 2} < rank (ranking i) {i} := by
  decide

private theorem add_two_add_two : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide

private theorem add_one_add_two : ∀ x : Fin 3, x + 1 + 2 = x := by decide

private theorem add_two_add_one : ∀ x : Fin 3, x + 2 + 1 = x := by decide

private theorem add_one_ne_add_two : ∀ x : Fin 3, x + 1 ≠ x + 2 := by decide

private theorem add_two_ne : ∀ x : Fin 3, x + 2 ≠ x := by decide

private theorem add_one_ne : ∀ x : Fin 3, x + 1 ≠ x := by decide

private theorem eq_add_one_or_eq_add_two : ∀ x y : Fin 3, x ≠ y → x = y + 1 ∨ x = y + 2 := by
  decide

private theorem eq_or_eq_add_one_or_eq_add_two :
    ∀ x y : Fin 3, y = x ∨ y = x + 1 ∨ y = x + 1 + 1 := by
  decide

/-! ### The core matching -/

section

variable {m : Market (Fin 3) (Fin 3)} (hW : ∀ w, RanksAboveEmpty (m.prefW w) (ranking w))
  (hF : ∀ f, RanksAboveEmpty (m.prefF f) (ranking f))
include hW hF

-- The matching of each agent with the two agents of the other index has no block.
private theorem isCore_coreMatching : coreMatching.IsCore m := by
  rintro W' F' μ' ⟨hne, hWm, hFm, hstrict⟩
  -- every member's set of partners in the block contains its best partner `a + 2`
  have topW : ∀ w ∈ W', w + 2 ∈ μ'.firms w := fun w hw => by
    rcases (hWm w hw).2 with heq | hlt
    · rw [heq]
      simp [coreMatching]
    · exact mem_of_rank_le_second w _ (rank_le_of_lt (hW w) hlt)
  have topF : ∀ f ∈ F', f + 2 ∈ μ'.workers f := fun f hf => by
    rcases (hFm f hf).2 with heq | hlt
    · rw [heq]
      simp [coreMatching]
    · exact mem_of_rank_le_second f _ (rank_le_of_lt (hF f) hlt)
  -- so the coalition is closed under `a ↦ a + 2`, and holds every agent
  have WW : ∀ w ∈ W', w + 1 ∈ W' := fun w hw => by
    have := (hFm _ ((hWm w hw).1 (topW w hw))).1 (topF _ ((hWm w hw).1 (topW w hw)))
    rwa [add_two_add_two] at this
  obtain ⟨w₀, hw₀⟩ : W'.Nonempty := by
    rcases hne with h | ⟨f, hf⟩
    · exact h
    · exact ⟨f + 2, (hFm f hf).1 (topF f hf)⟩
  have allW : ∀ w, w ∈ W' := fun w => by
    rcases eq_or_eq_add_one_or_eq_add_two w₀ w with rfl | rfl | rfl
    · exact hw₀
    · exact WW _ hw₀
    · exact WW _ (WW _ hw₀)
  have allF : ∀ f, f ∈ F' := fun f => by
    have := (hWm _ (allW (f + 1))).1 (topW _ (allW (f + 1)))
    rwa [add_one_add_two] at this
  -- a member better off keeps only its best partner, and its other partner still holds it
  rcases hstrict with ⟨w, hw, hlt⟩ | ⟨f, hf, hlt⟩
  · have hX : μ'.firms w = {w + 2} := eq_of_rank_le_second w _ (rank_le_of_lt (hW w) hlt)
      fun h => (m.prefW w).irrefl _ (h ▸ hlt)
    have h1 := topF (w + 1) (allF _)
    rw [add_one_add_two] at h1
    have h2 := (μ'.mem_firms_iff w (w + 1)).mpr h1
    rw [hX, mem_singleton] at h2
    exact add_one_ne_add_two w h2
  · have hX : μ'.workers f = {f + 2} := eq_of_rank_le_second f _ (rank_le_of_lt (hF f) hlt)
      fun h => (m.prefF f).irrefl _ (h ▸ hlt)
    have h1 := topW (f + 1) (allW _)
    rw [add_one_add_two] at h1
    have h2 := (μ'.mem_firms_iff (f + 1) f).mp h1
    rw [hX, mem_singleton] at h2
    exact add_one_ne_add_two f h2

omit hW in
-- Firm `0` chooses `{2}` from its partners `{1, 2}`.
private theorem choice_coreMatching_workers_zero :
    choice (m.prefF 0) (coreMatching.workers 0) = {2} :=
  choice_eq_of_rank (hF 0) (by decide) (by decide)

omit hW in
-- The matching of each agent with the two agents of the other index is not individually
-- rational.
private theorem not_isIndividuallyRational_coreMatching :
    ¬ coreMatching.IsIndividuallyRational m := fun h => by
  have := (h.2 0).symm.trans (choice_coreMatching_workers_zero hF)
  exact absurd this (by decide)

/-! ### The diagonal matching -/

-- Every agent keeps its one partner.
private theorem isIndividuallyRational_diagonalMatching :
    diagonalMatching.IsIndividuallyRational m :=
  ⟨fun w => choice_eq_of_rank (hW w) subset_rfl (rank_diagonal_lt w),
    fun f => choice_eq_of_rank (hF f) subset_rfl (rank_diagonal_lt f)⟩

-- The diagonal matching has no setwise block.
private theorem isSetwiseStable_diagonalMatching : diagonalMatching.IsSetwiseStable m := by
  refine ⟨isIndividuallyRational_diagonalMatching hW hF, ?_⟩
  rintro W' F' μ' ⟨hne, hWm, hFm⟩
  -- a member's set of partners in the block is its best set
  have topW : ∀ w ∈ W', μ'.firms w = {w + 2} := fun w hw => by
    obtain ⟨-, hlt, hch⟩ := hWm w hw
    rcases of_rank_le_diagonal w _ (rank_le_of_lt (hW w) hlt)
        (fun h => (m.prefW w).irrefl _ (h ▸ hlt)) with h | ⟨hsub, hne'⟩
    · exact h
    · exact absurd ((choice_eq_of_rank (hW w) hsub fun T _ hT => rank_top_lt w T hT).symm.trans
        hch).symm hne'
  have topF : ∀ f ∈ F', μ'.workers f = {f + 2} := fun f hf => by
    obtain ⟨-, hlt, hch⟩ := hFm f hf
    rcases of_rank_le_diagonal f _ (rank_le_of_lt (hF f) hlt)
        (fun h => (m.prefF f).irrefl _ (h ▸ hlt)) with h | ⟨hsub, hne'⟩
    · exact h
    · exact absurd ((choice_eq_of_rank (hF f) hsub fun T _ hT => rank_top_lt f T hT).symm.trans
        hch).symm hne'
  -- a member's best partner is a new partner, so a member, whose best set leaves it out
  rcases hne with ⟨w, hw⟩ | ⟨f, hf⟩
  · have hf : w + 2 ∈ F' := (hWm w hw).1 (by
      rw [topW w hw]
      simp [diagonalMatching, add_two_ne w])
    have h1 : w ∈ μ'.workers (w + 2) := (μ'.mem_firms_iff w (w + 2)).mp (by simp [topW w hw])
    rw [topF _ hf, mem_singleton, add_two_add_two] at h1
    exact add_one_ne w h1.symm
  · have hw : f + 2 ∈ W' := (hFm f hf).1 (by
      rw [topF f hf]
      simp [diagonalMatching, add_two_ne f])
    have h1 : f ∈ μ'.firms (f + 2) := (μ'.mem_firms_iff (f + 2) f).mpr (by simp [topF f hf])
    rw [topW _ hw, mem_singleton, add_two_add_two] at h1
    exact add_one_ne f h1.symm

-- The diagonal matching has no pairwise block.
private theorem isPairwiseStable_diagonalMatching : diagonalMatching.IsPairwiseStable m := by
  refine ⟨isIndividuallyRational_diagonalMatching hW hF, fun w f ⟨hwf, hch1, hch2⟩ => ?_⟩
  have hne : w ≠ f := by simpa [diagonalMatching] using hwf
  rcases eq_add_one_or_eq_add_two w f hne with h | h
  · -- firm `f` keeps only `f` when offered `f + 1`
    have : choice (m.prefF f) (insert w (diagonalMatching.workers f)) = {f} := by
      rw [h]
      exact choice_eq_of_rank (hF f) (by simp [diagonalMatching])
        (rank_diagonal_lt_of_subset f)
    rw [this, mem_singleton] at hch1
    exact hne hch1
  · -- worker `w` keeps only `w` when offered `w + 1`
    have hf : f = w + 1 := by
      rw [h, add_two_add_one]
    have : choice (m.prefW w) (insert f (diagonalMatching.firms w)) = {w} := by
      rw [hf]
      exact choice_eq_of_rank (hW w) (by simp [diagonalMatching])
        (rank_diagonal_lt_of_subset w)
    rw [this, mem_singleton] at hch2
    exact hne hch2.symm

omit hF in
-- Every worker prefers its partners at the core matching to those at the diagonal one.
private theorem lt_firms : ∀ w, (m.prefW w).lt (coreMatching.firms w) (diagonalMatching.firms w) :=
  fun w => lt_of_rank_lt (hW w) (rank_second_lt_diagonal w)

omit hW in
-- Every firm prefers its partners at the core matching to those at the diagonal one.
private theorem lt_workers :
    ∀ f, (m.prefF f).lt (coreMatching.workers f) (diagonalMatching.workers f) :=
  fun f => lt_of_rank_lt (hF f) (rank_second_lt_diagonal f)

-- All the agents and the core matching block the diagonal matching.
private theorem isBlock_diagonalMatching :
    diagonalMatching.IsBlock m univ univ coreMatching :=
  ⟨Or.inl univ_nonempty, fun w _ => ⟨subset_univ _, Or.inr (lt_firms hW w)⟩,
    fun f _ => ⟨subset_univ _, Or.inr (lt_workers hF f)⟩,
    Or.inl ⟨0, mem_univ _, lt_firms hW 0⟩⟩

end

/-- **A core matching need not be individually rational.** Consider the many-to-many matching
market with workers $W = \{w_1, w_2, w_3\}$ and firms $F = \{f_1, f_2, f_3\}$ in which every
agent $a$ has a strict preference $P(a)$ over the sets of agents of the other side, where
$A \mathrel{P(a)} B$ says that $a$ prefers $A$ to $B$, ranks the following sets from best to
worst, and finds every other set worse than $\emptyset$:

| agent | ranking |
|---|---|
| $w_1$ | $\{f_3\}, \{f_2, f_3\}, \{f_1, f_3\}, \{f_1\}, \{f_2\}$ |
| $w_2$ | $\{f_1\}, \{f_1, f_3\}, \{f_1, f_2\}, \{f_2\}, \{f_3\}$ |
| $w_3$ | $\{f_2\}, \{f_1, f_2\}, \{f_2, f_3\}, \{f_3\}, \{f_1\}$ |
| $f_1$ | $\{w_3\}, \{w_2, w_3\}, \{w_1, w_3\}, \{w_1\}, \{w_2\}$ |
| $f_2$ | $\{w_1\}, \{w_1, w_3\}, \{w_1, w_2\}, \{w_2\}, \{w_3\}$ |
| $f_3$ | $\{w_2\}, \{w_1, w_2\}, \{w_2, w_3\}, \{w_3\}, \{w_1\}$ |

Let $\hat\mu$ be the matching of $w_1$ with $\{f_2, f_3\}$, $w_2$ with $\{f_1, f_3\}$ and $w_3$
with $\{f_1, f_2\}$, and $\mu$ the matching of $w_i$ with $f_i$ for $i = 1, 2, 3$. Write
$\mathrm{Ch}(S, P(a))$ for the most preferred subset of a set $S$ of partners of $a$, and
$\langle W', F', \mu' \rangle$ for a block of a matching: a set $W'$ of workers, a set $F'$ of
firms and a matching $\mu'$ under which every agent of $W' \cup F'$ has its partners in
$W' \cup F'$ and weakly prefers them to its partners at the matching, some agent strictly. Then:

1. $\hat\mu$ is a core matching, it is not individually rational, and
   $\mathrm{Ch}(\hat\mu(f_1), P(f_1)) = \{w_3\}$: $f_1$ would drop $w_2$;
2. $\mu$ is setwise stable and pairwise stable, it is not a core matching, and
   $\langle W, F, \hat\mu \rangle$ is a block of $\mu$ in which every agent $a$ is strictly better
   off, $\hat\mu(a) \mathrel{P(a)} \mu(a)$.

Source: derived here, for Example 2.1 (pp. 237–238) and its discussion in Section 4.1 (p. 242) of
F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical
Economics 1 (2006), 233–273 (the published version, open access, the version read), which are
stated there for this market, with every set that a ranking leaves out below $\emptyset$: the core
matching $\hat\mu$ and the firing of $w_2$ by $f_1$ in Example 2.1, and in Section 4.1 the setwise
stability of $\mu$, which the source does not check in detail, and the block
$\langle W, F, \hat\mu \rangle$ of $\mu$; the pairwise stability of $\mu$ is proved here
directly. -/
theorem core_not_individuallyRational (m : Market (Fin 3) (Fin 3))
    (hW : ∀ w, RanksAboveEmpty (m.prefW w) (ranking w))
    (hF : ∀ f, RanksAboveEmpty (m.prefF f) (ranking f)) :
    (coreMatching.IsCore m ∧ ¬ coreMatching.IsIndividuallyRational m ∧
        choice (m.prefF 0) (coreMatching.workers 0) = {2}) ∧
      diagonalMatching.IsSetwiseStable m ∧ diagonalMatching.IsPairwiseStable m ∧
        ¬ diagonalMatching.IsCore m ∧ diagonalMatching.IsBlock m univ univ coreMatching ∧
        (∀ w, (m.prefW w).lt (coreMatching.firms w) (diagonalMatching.firms w)) ∧
        ∀ f, (m.prefF f).lt (coreMatching.workers f) (diagonalMatching.workers f) :=
  ⟨⟨isCore_coreMatching hW hF, not_isIndividuallyRational_coreMatching hF,
      choice_coreMatching_workers_zero hF⟩,
    isSetwiseStable_diagonalMatching hW hF, isPairwiseStable_diagonalMatching hW hF,
    fun h => h univ univ coreMatching (isBlock_diagonalMatching hW hF),
    isBlock_diagonalMatching hW hF, lt_firms hW, lt_workers hF⟩

end MathlibExt.GameTheory.ManyToManyMatching.CoreCounterexample
