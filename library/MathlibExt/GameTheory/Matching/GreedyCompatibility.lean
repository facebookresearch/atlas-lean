/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Combinatorics.Matching.GaleShapley
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Greedy matchings for shared compatibility scores

**When incident scores are distinct, a highest-scoring available pair is forced in every stable
assignment.**
If the scores of alternative partners at each participant are distinct, greedily matching
one maximum-score pair and retiring its endpoints yields the unique stable assignment.
Scores of disjoint pairs may coincide. This applies to a complete bipartite board and to a
roommate pool with a shared score for each unordered pair, not independent directed scores.
Stability need not maximize total score.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.3.1 and Lemma 10.3.4, p. 184, give the bipartite
score convention and uniqueness. Exercises 10.5 and 10.8, p. 189, ask about greedy selection.
The general conflict-set induction, tie handling and unordered-pair formulation are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.GreedyCompatibility

open Finset

variable {E V : Type*} [DecidableEq E] [LinearOrder V]

/-- **Stability by endpoint conflicts.**
On a finite pool $S$ of acceptable pairs, let $T$ mean that two pairs share a participant,
including a pair with itself, and let $w$ be their shared score in a linear order. Pair
labels have decidable equality. A stable selection $M$ uses only available pairs, no two
different selected pairs conflict, and each available pair conflicts with a selected pair
of at least its score. Thus no unchosen pair strictly improves both endpoints, counting an
unmatched endpoint as preferring any acceptable partner. With ties this is weak stability.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.1, p. 180, and §10.3.1, p. 184, for blocking and
common scores. The conflict predicate and its weak-stability tie convention are defined here. -/
structure Stable (T : E → E → Prop) (w : E → V) (S M : Finset E) : Prop where
  sub : M ⊆ S
  compatible : ∀ e ∈ M, ∀ f ∈ M, T e f → e = f
  guarded : ∀ e ∈ S, ∃ f ∈ M, T e f ∧ w e ≤ w f

/-- **One run of greedy pair selection, allowing arbitrary maximum ties.**
For a finite pool of labels with decidable equality, decidable conflict $T$, and scores $w$
in a linear order, choose any maximum-score available label. Add it to the output and
recurse after removing all its conflicts. The empty pool returns the empty selection. For
endpoint conflicts the chosen pair itself is among the removed labels.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.5, p. 189, describes the maximum-pair removal
algorithm. The inductive relation covering every tie-breaking run is defined here. -/
inductive Run (T : E → E → Prop) [DecidableRel T] (w : E → V) : Finset E → Finset E → Prop
  | empty : Run T w ∅ ∅
  | take {S M : Finset E} (e : E) (mem : e ∈ S) (top : ∀ f ∈ S, w f ≤ w e)
      (rest : Run T w (S.filter fun f => ¬ T e f) M) : Run T w S (insert e M)

variable {T : E → E → Prop} [DecidableRel T] {w : E → V} {S M : Finset E}

/-- **Greedy stability, unique under strict incident scores.**
Let $T$ be a decidable symmetric conflict relation on labels with decidable
equality, $w$ a linearly ordered score, and $S$ a finite available pool. Every completed
greedy run is stable, even in the presence of ties. If different conflicting labels in $S$
have unequal scores, its output is the only stable selection in $S$; this permits ties
between labels without a conflict.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Lemma 10.3.4, p. 184, states uniqueness for the bipartite
model, and Exercise 10.5, p. 189, asks for greedy correctness. The forced-maximum proof and
its extension to symmetric conflicts and weak stability with ties are given here. -/
theorem greedy_correct (sym : ∀ {e f}, T e f → T f e) (run : Run T w S M) :
    Stable T w S M ∧ ((∀ e ∈ S, ∀ f ∈ S, T e f → w e = w f → e = f) →
      ∀ N, Stable T w S N → N = M) := by
  induction run with
  | empty => exact ⟨⟨by simp, by simp, by simp⟩, fun _ _ hn => subset_empty.mp hn.sub⟩
  | @take S M e mem top rest ih =>
    obtain ⟨hs, unique⟩ := ih
    have safe {f : E} (h : f ∈ M) := mem_filter.mp (hs.sub h)
    constructor
    · refine ⟨insert_subset mem (hs.sub.trans (filter_subset _ _)), ?_, ?_⟩
      · intro f hf g hg touch
        rcases mem_insert.mp hf with ef | hfo
        · subst f; rcases mem_insert.mp hg with eg | hgo
          · exact eg.symm
          · exact ((safe hgo).2 touch).elim
        · rcases mem_insert.mp hg with eg | hgo
          · subst g; exact ((safe hfo).2 (sym touch)).elim
          · exact hs.compatible _ hfo _ hgo touch
      · intro f hf; by_cases hit : T e f
        · exact ⟨e, mem_insert_self .., sym hit, top _ hf⟩
        · obtain ⟨g, hg, clash, le⟩ := hs.guarded _ (mem_filter.mpr ⟨hf, hit⟩)
          exact ⟨g, mem_insert_of_mem hg, clash, le⟩
    · intro strict N hn
      obtain ⟨f, hf, hit, le⟩ := hn.guarded e mem
      have he : e ∈ N := strict e mem f (hn.sub hf) hit (le_antisymm le (top _ (hn.sub hf))) ▸ hf
      have sub : N.erase e ⊆ S.filter fun g => ¬ T e g := fun g hg => by
        obtain ⟨ne, old⟩ := mem_erase.mp hg
        exact mem_filter.mpr ⟨hn.sub old, fun edge => ne (hn.compatible _ old _ he (sym edge))⟩
      have residual : Stable T w (S.filter fun g => ¬ T e g) (N.erase e) := by
        refine ⟨sub, fun a ha b hb => hn.compatible a (mem_of_mem_erase ha) b
          (mem_of_mem_erase hb), ?_⟩
        intro g hg; obtain ⟨old, away⟩ := mem_filter.mp hg
        obtain ⟨z, hz, edge, le⟩ := hn.guarded _ old
        exact ⟨z, mem_erase.mpr ⟨fun eq => away (eq ▸ sym edge), hz⟩, edge, le⟩
      have same := unique (fun a ha b hb => strict a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
        _ residual
      exact (insert_erase he).symm.trans (congrArg (insert e) same)

omit [DecidableEq E] in
private theorem shorter {T : E → E → Prop} [DecidableRel T] (refl : ∀ e, T e e)
    {e : E} {l : List E} (he : e ∈ l) : (l.filter fun f => decide (¬ T e f)).length < l.length := by
  by_contra! h
  have eq := List.filter_sublist.eq_of_length_le h
  have mem : e ∈ l.filter (fun f => decide (¬ T e f)) := eq.symm ▸ he
  simpa [refl] using (List.mem_filter.mp mem).2

/-- **Discard the pairs incident to a selected pair.**
Given a label $e$, a decidable conflict relation $T$ and a finite list of available labels,
retain, in their original order, only the entries $f$ for which $T(e,f)$ does not hold.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.5, p. 189, for deletion of a row and column.
Deletion by a general decidable conflict relation is defined here. -/
def dropConflicts (T : E → E → Prop) [DecidableRel T] (e : E) (l : List E) :=
  l.filter fun f => decide (¬ T e f)

/-- **Executable greedy trace on a list of scored pairs.**
Given decidable reflexive conflicts $T$ on labels with decidable equality, a linearly
ordered score $w$, and a finite input list, select the first maximum, delete all entries
conflicting with it, and repeat. The output is the set of accepted entries. Input order
only decides ties, and repeated copies of a label are removed together.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.5, p. 189, describes the greedy rule. The
list implementation and its agreement with the tie-permitting run relation are supplied here. -/
def greedy (T : E → E → Prop) [DecidableRel T] (refl : ∀ e, T e e) (w : E → V) :
    (l : List E) → Finset E
  | l => match _h : l.argmax w with
    | none => ∅
    | some e => insert e (greedy T refl w (dropConflicts T e l))
termination_by l => l.length
decreasing_by exact shorter refl (List.argmax_mem _h)

/-- **Every input order realizes a valid greedy run.**
For decidable reflexive conflicts on labels with decidable equality, scores in a linear
order and any finite list of available labels, the computed selection is a run on exactly
the set of listed labels. No ordering of the scores or distinctness of the list is assumed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.5, p. 189, for the greedy rule; this finite
list certificate is proved here. -/
theorem greedy_run (refl : ∀ e, T e e) (l : List E) : Run T w l.toFinset (greedy T refl w l) := by
  induction l using (measure (fun l : List E => l.length)).wf.induction with
  | h l ih =>
    rw [greedy]
    dsimp only
    split <;> rename_i h
    · obtain rfl := List.argmax_eq_none.mp h; exact .empty
    · rename_i e
      have mem := List.argmax_mem h
      apply Run.take e (List.mem_toFinset.mpr mem)
        (fun f hf => List.le_of_mem_argmax (List.mem_toFinset.mp hf) h)
      simpa only [dropConflicts, List.toFinset_filter, decide_eq_true_eq] using
        ih _ (shorter refl mem)

variable {L R X : Type*} [DecidableEq L] [DecidableEq R] [DecidableEq X]

/-- **Endpoint conflict on a bipartite board.**
For a pair consisting of a side-A label and a side-B label, another pair conflicts with it
exactly when the two A labels coincide or the two B labels coincide. The sides are distinct
even if their label types coincide. Each label type has decidable equality.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.5, p. 189, removes a chosen row and column;
this pair predicate encodes that removal. -/
abbrev shareEnd (e f : L × R) := e.1 = f.1 ∨ e.2 = f.2

private theorem full_bipartite {A : Finset L} {B : Finset R} {M : Finset (L × R)}
    {score : L × R → V} (s : Stable shareEnd score (A ×ˢ B) M) (bal : A.card = B.card) :
    M.image Prod.fst = A ∧ M.image Prod.snd = B := by
  have left : M.image Prod.fst ⊆ A := by
    intro x hx; obtain ⟨e, he, rfl⟩ := mem_image.mp hx; exact (mem_product.mp (s.sub he)).1
  have right : M.image Prod.snd ⊆ B := by
    intro y hy; obtain ⟨e, he, rfl⟩ := mem_image.mp hy; exact (mem_product.mp (s.sub he)).2
  have cl : (M.image Prod.fst).card = M.card := card_image_of_injOn
    (fun _ he _ hf eq => s.compatible _ he _ hf (.inl eq))
  have cr : (M.image Prod.snd).card = M.card := card_image_of_injOn
    (fun _ he _ hf eq => s.compatible _ he _ hf (.inr eq))
  by_cases lc : A ⊆ M.image Prod.fst
  · have eq := Subset.antisymm left lc
    exact ⟨eq, eq_of_subset_of_card_le right (by rw [← bal, ← eq, cl, cr])⟩
  · obtain ⟨x, hx, miss⟩ := Finset.not_subset.mp lc
    have rc : B ⊆ M.image Prod.snd := by
      intro y hy
      obtain ⟨e, he, hit, _⟩ := s.guarded (x, y) (mem_product.mpr ⟨hx, hy⟩)
      rcases hit with xx | yy
      · exact (miss (mem_image.mpr ⟨e, he, xx.symm⟩)).elim
      · exact mem_image.mpr ⟨e, he, yy.symm⟩
    have eq := Subset.antisymm right rc
    exact ⟨eq_of_subset_of_card_le left (by rw [bal, ← eq, cr, cl]), eq⟩

/-- **The greedy compatibility matching on a complete bipartite board.**
Let two finite sides with decidable equality have equal size, possibly zero. A linearly
ordered matrix entry is the shared score of its row and column participant; larger is
preferred by both, and any partner is acceptable. Each row and each column separately has
no repeated score. Enumerate all pairs in any order. Greedy selection covers both sides,
is stable, and agrees with every stable selection, even if distinct disjoint pairs tie.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.3.1 and Lemma 10.3.4, p. 184, for the row and
column hypotheses and uniqueness. Exercise 10.5, p. 189, asks for the greedy conclusion;
the list algorithm, coverage and its correctness for any input ordering are proved here. -/
theorem bipartite_greedy (A : Finset L) (B : Finset R) (bal : A.card = B.card)
    (w : L → R → V) (rows : ∀ a ∈ A, Set.InjOn (w a) ↑B)
    (cols : ∀ b ∈ B, Set.InjOn (fun a => w a b) ↑A) (l : List (L × R))
    (listed : l.toFinset = A ×ˢ B) :
    let F := fun e : L × R => w e.1 e.2
    let M := greedy shareEnd (fun _ => Or.inl rfl) F l
    M.image Prod.fst = A ∧ M.image Prod.snd = B ∧ Stable shareEnd F (A ×ˢ B) M ∧
      ∀ N, Stable shareEnd F (A ×ˢ B) N → N = M := by
  let F := fun e : L × R => w e.1 e.2
  have run := greedy_run (w := F) (T := shareEnd) (fun _ => Or.inl rfl) l
  rw [listed] at run
  obtain ⟨stable, unique⟩ := greedy_correct (T := shareEnd)
    (fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)) run
  have strict : ∀ e ∈ A ×ˢ B, ∀ f ∈ A ×ˢ B, shareEnd e f → F e = F f → e = f := by
    rintro ⟨a, b⟩ he ⟨c, d⟩ hf hit eq
    obtain ⟨ha, hb⟩ := mem_product.mp he; obtain ⟨hc, hd⟩ := mem_product.mp hf
    rcases hit with rfl | rfl
    · exact Prod.ext rfl (rows a ha hb hd eq)
    · exact Prod.ext (cols b hb ha hc eq) rfl
  obtain ⟨left, right⟩ := full_bipartite stable bal
  exact ⟨left, right, stable, unique strict⟩

/-- **Conflict of unordered roommate pairs.**
For finite sets of participant labels with decidable equality, two candidate pairs conflict
if they are equal or overlap in a participant. On the board only two-element sets occur;
there the equality clause is redundant. No diagonal or second orientation is a candidate.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercises 10.7–10.8, p. 189, specify the roommate
setting and ask for the greedy solution with matrix preferences. Unordered edges and their
conflicts are encoded here. -/
abbrev overlap (e f : Finset X) := e = f ∨ ∃ x ∈ e, x ∈ f

private theorem covers_even {U : Finset X} {M : Finset (Finset X)} {w : Finset X → V} {n : ℕ}
    (even : U.card = 2 * n) (s : Stable overlap w (U.powersetCard 2) M) : M.biUnion id = U := by
  let C := M.biUnion id
  have sub : C ⊆ U := by
    intro x hx; obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (s.sub he)).1 hx
  have disj : (M : Set (Finset X)).PairwiseDisjoint id := by
    intro a ha b hb ne; exact disjoint_left.mpr fun x hx hy =>
      ne (s.compatible a ha b hb (Or.inr ⟨x, hx, hy⟩))
  have card : C.card = 2 * M.card := by
    rw [show C = M.biUnion id from rfl, card_biUnion disj]
    calc _ = ∑ _e ∈ M, 2 := sum_congr rfl (fun e he => (mem_powersetCard.mp (s.sub he)).2)
         _ = _ := by simp [Nat.mul_comm]
  have small : (U \ C).card ≤ 1 := by
    apply card_le_one.mpr; intro a ha b hb; by_contra ne
    obtain ⟨au, an⟩ := mem_sdiff.mp ha; obtain ⟨bu, bn⟩ := mem_sdiff.mp hb
    have pair : ({a, b} : Finset X) ∈ U.powersetCard 2 := mem_powersetCard.mpr
      ⟨insert_subset au (singleton_subset_iff.mpr bu), by simp [ne]⟩
    obtain ⟨f, hf, hit, _⟩ := s.guarded _ pair
    rcases hit with rfl | ⟨x, hx, xf⟩
    · exact an (mem_biUnion.mpr ⟨_, hf, by simp⟩)
    · rcases mem_insert.mp hx with rfl | h
      · exact an (mem_biUnion.mpr ⟨_, hf, xf⟩)
      · exact bn (mem_biUnion.mpr ⟨_, hf, mem_singleton.mp h ▸ xf⟩)
  have diff := card_sdiff_add_card_eq_card sub
  change C = U
  apply eq_of_subset_of_card_le sub
  omega

/-- **Stable roommates with shared unordered-pair scores.**
Take a finite pool of $2n$ people with decidable equality, where $n$ is any natural number.
Each two-person set has a linearly ordered score used by both of its members, larger being
preferred. Scores of distinct options for any one person differ. From any list of all
unordered pairs, greedily choosing a maximum yields a disjoint pairing covering everyone,
with no blocking pair. It is unique among stable selections. Equal scores on disjoint
pairs cause no problem; no claim is made for independent directed preferences.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercises 10.7–10.8, p. 189, give the even roommate pool
and ask whether greedy works with matrix preferences. The shared unordered-score assumptions,
coverage by parity and uniqueness proof in this model are made explicit here. -/
theorem roommates_greedy (U : Finset X) (n : ℕ) (even : U.card = 2 * n) (w : Finset X → V)
    (strict : ∀ e ∈ U.powersetCard 2, ∀ f ∈ U.powersetCard 2, ∀ x ∈ e, x ∈ f → w e = w f → e = f)
    (l : List (Finset X)) (listed : l.toFinset = U.powersetCard 2) :
    let M := greedy overlap (fun _ => Or.inl rfl) w l
    M.biUnion id = U ∧ Stable overlap w (U.powersetCard 2) M ∧
      ∀ N, Stable overlap w (U.powersetCard 2) N → N = M := by
  have run := greedy_run (w := w) (T := overlap) (fun _ => Or.inl rfl) l
  rw [listed] at run
  obtain ⟨stable, unique⟩ := greedy_correct (T := overlap)
    (fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨x, hx, hy⟩ => Or.inr ⟨x, hy, hx⟩)) run
  refine ⟨covers_even even stable, stable, unique ?_⟩
  intro e he f hf hit eq
  exact hit.elim id (fun ⟨x, hx, hy⟩ => strict e he f hf x hx hy eq)

open MathlibExt.Combinatorics.Matching.GaleShapley in
/-- **The score-based certificate agrees with stability of a partner bijection.**
Suppose two finite sides have decidable label equality, and their strict preference lists
rank a partner higher exactly when that pair has a larger shared score in a linear order.
For any partner bijection, its graph on the complete board is a stable selection in the
conflict formulation exactly when no two participants would both prefer to pair together
rather than keep their assigned partners.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.1, p. 180, and §10.3.1, p. 184, for the blocking-pair
and compatibility conventions. Their equivalence in these two encodings is proved here. -/
theorem stable_graph_iff [Fintype L] [Fintype R] (w : L → R → V) (μ : L ≃ R)
    (p : MPrefs L R) (q : WPrefs L R)
    (row : ∀ i j k, (p i).lt j k ↔ w i k < w i j)
    (col : ∀ j i k, (q j).lt i k ↔ w k j < w i j) :
    Stable shareEnd (fun e : L × R => w e.1 e.2) univ (univ.image (fun i => (i, μ i))) ↔
      IsStable p q μ := by
  constructor
  · intro stable i j block
    obtain ⟨f, mem, hit, le⟩ := stable.guarded (i, j) (mem_univ _)
    obtain ⟨k, _, rfl⟩ := mem_image.mp mem
    change i = k ∨ j = μ k at hit
    change w i j ≤ w k (μ k) at le
    rcases hit with rfl | rfl
    · exact ((row _ _ _).mp block.1).not_ge le
    · exact ((col _ _ _).mp block.2).not_ge (by simpa only [μ.symm_apply_apply] using le)
  · intro h
    refine ⟨subset_univ _, ?_, ?_⟩
    · intro e he f hf hit
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      obtain ⟨k, _, rfl⟩ := mem_image.mp hf
      change i = k ∨ μ i = μ k at hit
      have eq : i = k := hit.elim id (fun h => μ.injective h)
      rw [eq]
    · rintro ⟨i, j⟩ _
      by_cases le : w i j ≤ w i (μ i)
      · exact ⟨_, mem_image_of_mem _ (mem_univ i), Or.inl rfl, le⟩
      · have other : w i j ≤ w (μ.symm j) j := le_of_not_gt fun lt =>
          h i j ⟨(row _ _ _).mpr (lt_of_not_ge le), (col _ _ _).mpr lt⟩
        exact ⟨_, mem_image_of_mem _ (mem_univ (μ.symm j)), Or.inr (μ.apply_symm_apply j).symm,
          by simpa only [μ.apply_symm_apply] using other⟩

/-- **A unique stable matching can have smaller total weight.**
On a two-by-two board with distinct weights $10,9$ in the first row and $8,1$ in the second,
the greedy diagonal is uniquely stable and totals $11$. The opposite diagonal is a feasible
perfect matching with total $17$. Higher scores are better for both sides; both assignments
pair each participant exactly once.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.5, p. 189, asks if the greedy outcome must
maximize weight. The two assignments and numerical counterexample are verified here. -/
theorem weight_counterexample : let w (e : Bool × Bool) : ℕ :=
      if e.1 then (if e.2 then 1 else 8) else (if e.2 then 9 else 10)
    let D : Finset (Bool × Bool) := {(false, false), (true, true)}
    let N : Finset (Bool × Bool) := {(false, true), (true, false)}
    (greedy shareEnd (fun _ => Or.inl rfl) w
      [(true, true), (false, true), (true, false), (false, false)] = D) ∧
    (∀ M, Stable shareEnd w univ M ↔ M = D) ∧
    N.image Prod.fst = univ ∧ N.image Prod.snd = univ ∧ N.card = 2 ∧
    (∑ e ∈ D, w e) = 11 ∧ (∑ e ∈ N, w e) = 17 := by
  intro w D N
  let l : List (Bool × Bool) := [(true, true), (false, true), (true, false), (false, false)]
  have result : greedy shareEnd (fun _ => Or.inl rfl) w l = D := by decide +kernel
  have cert := greedy_run (T := shareEnd) (w := w) (fun _ => Or.inl rfl) l
  rw [result, show l.toFinset = univ by decide] at cert
  have H := greedy_correct (T := shareEnd)
    (fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)) cert
  refine ⟨result, fun M => ⟨H.2 (by decide) M, fun eq => eq ▸ H.1⟩, ?_⟩
  decide +kernel

end MathlibExt.GameTheory.Matching.GreedyCompatibility
