/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

import Mathlib.Data.Finset.Basic

/-!
# A finite conflict-free nibble round

An activated label is accepted only if it overlaps no other activation and belongs to no
conflict fully covered by old selections and current activations. Only accepted labels can
remove neighbours. Dummy deletions act on residual availability, not on selection.
-/

@[expose] public section

namespace FourFiveColouring

namespace FiniteNibble

open Finset

/-- **Conflict-free selections.** For a family $\mathcal C$ of forbidden sets, a selection $M$ is
free of conflicts when no $S\in\mathcal C$ satisfies $S\subseteq M$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def Free {E : Type*} (C : Finset (Finset E)) (M : Finset E) : Prop := ∀ S ∈ C, ¬ S ⊆ M

/-- **Matching of labelled supports.** A finite set $M$ of labels is a matching if $s(e)\cap
s(f)=\varnothing$ for every two distinct $e,f\in M$, where $s$ assigns a finite support to each
label.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def Matching {E V : Type*} (s : E → Finset V) (M : Finset E) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (s e) (s f)

/-- **Eligibility relative to a matching.** Every label $e$ of the available family lies outside
the selection $M$, its support misses every support in $M$, and no forbidden set $S$ containing
$e$ satisfies $S\setminus\{e\}\subseteq M$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def Eligible {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) : Prop := ∀ e ∈ H, e ∉ M ∧ (∀ f ∈ M, Disjoint (s e) (s f)) ∧
      ∀ T ∈ C, e ∈ T → ¬ T.erase e ⊆ M

/-- **Accepted activations.** Among the activated labels $A$, retain $e$ precisely if its support
misses that of every other activation and no conflict containing $e$ is contained in $M\cup A$,
where $M$ is the old selection.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def accepted {E V : Type*} [DecidableEq E] (s : E → Finset V)
    (C : Finset (Finset E)) (M A : Finset E) : Finset E := by
  classical
  exact A.filter fun e => (∀ f ∈ A, e ≠ f → Disjoint (s e) (s f)) ∧
    ∀ T ∈ C, e ∈ T → ¬ T ⊆ M ∪ A

/-- **Labels available after a round.** From the old available set $H$ discard the dummy set $Z$
and the new selection $N$. Keep a remaining label $e$ if its support misses all supports in $N$
and no conflict through $e$ has all its other labels in $M\cup N$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def live {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H N Z : Finset E) : Finset E := by
  classical
  exact (H \ Z).filter fun e => e ∉ N ∧ (∀ f ∈ N, Disjoint (s e) (s f)) ∧
    ∀ T ∈ C, e ∈ T → ¬ T.erase e ⊆ M ∪ N

/-- **Acceptance requires activation.** For any supports, conflict family, old selection and
activation set $A$, the new selection is a subset of $A$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem accepted_subset {E V : Type*} [DecidableEq E] (s : E → Finset V)
    (C : Finset (Finset E)) (M A : Finset E) : accepted s C M A ⊆ A := by
  classical
  exact filter_subset ..

/-- **Preservation of conflict avoidance.** If $M$ contains no forbidden set, then neither does
$M\cup N$, where $N$ is the set of accepted members of an arbitrary activation set $A$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem free_step {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M A : Finset E) (hM : Free C M) : Free C (M ∪ accepted s C M A) := by
  classical
  intro T hT hsub
  obtain ⟨e,he,hn⟩ := not_subset.mp (hM T hT)
  have heN : e ∈ accepted s C M A := (mem_union.mp (hsub he)).resolve_left hn
  exact (mem_filter.mp heN).2.2 T hT he (hsub.trans (union_subset_union_right (accepted_subset ..)))

/-- **Extending an eligible matching.** Suppose $M$ is a matching, $H$ is eligible relative to
$M$, and $A\subseteq H$. After accepting $N$ from $A$, the union $M\cup N$ is a matching and the
surviving labels are eligible relative to it, for any dummy deletions.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem matching_step {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H A Z : Finset E) (hM : Matching s M) (hH : Eligible s C M H) (hA : A ⊆ H) :
    let N := accepted s C M A
    Matching s (M ∪ N) ∧ Eligible s C (M ∪ N) (live s C M H N Z) := by
  classical
  let N := accepted s C M A
  have hNH : N ⊆ H := (accepted_subset s C M A).trans hA
  constructor
  · intro e he f hf hne
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact hM e he f hf hne
    · exact ((hH f (hNH hf)).2.1 e he).symm
    · exact (hH e (hNH he)).2.1 f hf
    · exact (mem_filter.mp he).2.1 f ((accepted_subset ..) hf) hne
  · intro e he
    obtain ⟨hHZ,hn,hd,hfree⟩ := mem_filter.mp he
    obtain ⟨hold,holdDis,_⟩ := hH e (mem_sdiff.mp hHZ).1
    exact ⟨fun h => (mem_union.mp h).elim hold hn, fun f hf =>
      (mem_union.mp hf).elim (holdDis f) (hd f), hfree⟩

/-- **Residual conflicts of specified size.** For an old selection $M$, available set $H$ and
integer $k\geq0$, take all distinct sets $S\setminus M$ with $S\in\mathcal C$, $S\setminus
M\subseteq H$ and $|S\setminus M|=k$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def residual {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (M H : Finset E) (k : ℕ) :=
  ((C.image (· \ M)).filter fun T => T ⊆ H ∧ T.card = k)

/-- **Single blockers of a label.** For a root $e$, take the available labels $f$ such that $f=e$,
their supports intersect, or $\{e,f\}$ is a residual conflict of size two.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def killers {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) (e : E) : Finset E := by
  classical
  exact H.filter fun f => f = e ∨ ¬ Disjoint (s e) (s f) ∨ {e,f} ∈ residual C M H 2

/-- **Higher-order activation hits.** These are the available labels $e$ lying in a residual
conflict $S$ of size $k+1$ with $S\setminus\{e\}\subseteq A$, where $A$ is the activation set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def extra {E : Type*} [DecidableEq E] (C : Finset (Finset E))
    (M H A : Finset E) (k : ℕ) : Finset E := by
  classical
  exact H.filter fun e => ∃ T ∈ residual C M H (k + 1), e ∈ T ∧ T.erase e ⊆ A

private theorem completed_of_residual {E : Type*} [DecidableEq E] {C : Finset (Finset E)}
    {M H N S : Finset E} {e : E} {k : ℕ} (hS : S ∈ residual C M H k) (he : e ∈ S)
    (hsub : S.erase e ⊆ N) : ∃ T ∈ C, e ∈ T ∧ T.erase e ⊆ M ∪ N := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp (mem_filter.mp hS).1
  refine ⟨T,hT,(mem_sdiff.mp he).1, ?_⟩
  intro f hf
  by_cases hm : f ∈ M
  · exact mem_union_left _ hm
  · exact mem_union_right _ (hsub (mem_erase.mpr ⟨(mem_erase.mp hf).1,
      mem_sdiff.mpr ⟨(mem_erase.mp hf).2,hm⟩⟩))

/-- **Survival excludes accepted single blockers.** If a root is live after adding $N$ and making
the specified dummy deletions, none of its single blockers before that step belongs to $N$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem live_no_hit {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H N Z : Finset E) {e : E} (he : e ∈ live s C M H N Z) : Disjoint (killers s C M H e) N := by
  classical
  obtain ⟨_,hne,hd,hfree⟩ := mem_filter.mp he
  rw [disjoint_left]
  intro f hf hN
  rcases (mem_filter.mp hf).2 with rfl | h | h
  · exact hne hN
  · exact h (hd f hN)
  · obtain ⟨T,hT,het,hsub⟩ := completed_of_residual (e := e) h (mem_insert_self ..) (N := N) (by
      intro t ht
      obtain ⟨ht',ht⟩ := mem_erase.mp ht
      rcases mem_insert.mp ht with rfl | ht
      · exact (ht' rfl).elim
      · exact (mem_singleton.mp ht).symm ▸ hN)
    exact hfree T hT het hsub

private theorem classify_completion {E V : Type*} [DecidableEq E] (s : E → Finset V)
    {C : Finset (Finset E)} (h₄ : ∀ S ∈ C, S.card = 4) {M H N : Finset E} (hN : N ⊆ H)
    {e : E} (he : e ∈ H) (hen : e ∉ M) {T : Finset E} (hT : T ∈ C) (het : e ∈ T)
    (hprev : ¬ T.erase e ⊆ M) (hnext : T.erase e ⊆ M ∪ N) :
    (∃ f ∈ killers s C M H e, f ∈ N) ∨ e ∈ extra C M H N 2 ∨ e ∈ extra C M H N 3 := by
  classical
  let S := T \ M
  have hes : e ∈ S := mem_sdiff.mpr ⟨het,hen⟩
  have hs : S.erase e ⊆ N := by
    intro f hf
    obtain ⟨hne,hs⟩ := mem_erase.mp hf
    exact (mem_union.mp (hnext (mem_erase.mpr ⟨hne,(mem_sdiff.mp hs).1⟩))).resolve_left
      (mem_sdiff.mp hs).2
  have hsh : S ⊆ H := by
    intro f hf
    by_cases h : f = e
    · exact h ▸ he
    · exact hN (hs (mem_erase.mpr ⟨h,hf⟩))
  have residual_of {k : ℕ} (h : S.card = k) : S ∈ residual C M H k := mem_filter.mpr
    ⟨mem_image.mpr ⟨T,hT,rfl⟩,hsh,h⟩
  obtain ⟨f,hf,hfm⟩ := not_subset.mp hprev
  have hfS : f ∈ S.erase e := mem_erase.mpr ⟨(mem_erase.mp hf).1,
    mem_sdiff.mpr ⟨(mem_erase.mp hf).2,hfm⟩⟩
  have hpos := card_pos.mpr (show (S.erase e).Nonempty from ⟨f,hfS⟩)
  have hsc := card_erase_of_mem hes
  have hmax : S.card ≤ 4 := (card_le_card (sdiff_subset (t := M))).trans_eq (h₄ T hT)
  rcases (show S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega) with h₂ | h₃ | h₄'
  · left
    obtain ⟨g,hg⟩ := card_eq_one.mp (show (S.erase e).card = 1 by omega)
    have hr : S = {e,g} := by rw [← hg,insert_erase hes]
    have hgN := hs (show g ∈ S.erase e from hg.symm ▸ mem_singleton_self g)
    exact ⟨g,mem_filter.mpr ⟨hN hgN,Or.inr (Or.inr (hr ▸ residual_of h₂))⟩,hgN⟩
  · right; left
    simp only [extra,mem_filter]
    exact ⟨he,S,residual_of h₃,hes,hs⟩
  · right; right
    simp only [extra,mem_filter]
    exact ⟨he,S,residual_of h₄',hes,hs⟩

/-- **Causes of disappearance in a four-uniform system.** Suppose every conflict has four labels,
$H$ is eligible relative to $M$, and $N\subseteq H$. If $e\in H$ does not survive, then it is a
dummy deletion, has a single blocker in $N$, or belongs to a residual conflict of size three or
four whose other members are all in $N$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem classify_loss {E V : Type*} [DecidableEq E] (s : E → Finset V) {C : Finset (Finset E)}
    (h₄ : ∀ S ∈ C, S.card = 4) {M H N Z : Finset E} (hH : Eligible s C M H) (hN : N ⊆ H)
    {e : E} (he : e ∈ H) (hl : e ∉ live s C M H N Z) : e ∈ Z ∨
      (∃ f ∈ killers s C M H e, f ∈ N) ∨ e ∈ extra C M H N 2 ∨ e ∈ extra C M H N 3 := by
  classical
  by_cases hz : e ∈ Z
  · exact Or.inl hz
  right
  by_cases hn : e ∈ N
  · exact Or.inl ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩,hn⟩
  by_cases hd : ∀ f ∈ N, Disjoint (s e) (s f)
  · have hbad : ¬ ∀ T ∈ C, e ∈ T → ¬ T.erase e ⊆ M ∪ N :=
      fun hfree => hl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hz⟩,hn,hd,hfree⟩)
    push Not at hbad
    obtain ⟨T,hT,het,hsub⟩ := hbad
    exact classify_completion s h₄ hN he (hH e he).1 hT het ((hH e he).2.2 T hT het) hsub
  · push Not at hd
    obtain ⟨f,hf,hdis⟩ := hd
    exact Or.inl ⟨f,mem_filter.mpr ⟨hN hf,Or.inr (Or.inl hdis)⟩,hf⟩

attribute [inherit_doc accepted] accepted.eq_1
attribute [inherit_doc live] live.eq_1
attribute [inherit_doc killers] killers.eq_1
attribute [inherit_doc extra] extra.eq_1

end FiniteNibble

end FourFiveColouring
