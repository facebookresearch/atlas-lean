/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.RootSlide
import MathlibExt.Combinatorics.UniversalCycles.PathRuns

/-!
# Exact path partitions retaining a condition on the full words
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Path partition with an admissibility condition on the words.** Simple words with $q$ forward
windows of width $r$ partition the given edge family by those windows. Each entire
word satisfies the specified predicate. This retains constraints which cannot in general
be recovered from individual forward faces.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: path decompositions;
word-level constraints)][glockJoosKuhnOsthus2020]. -/
@[expose] public def AdmissiblePaths {V : Type*} [DecidableEq V] (r q : ℕ)
    (H : Finset (Finset V)) (ok : (Fin (r + q - 1) ↪ V) → Prop) : Prop :=
  ∃ C : Finset (Fin (r + q - 1) ↪ V),
    (↑C : Set (Fin (r + q - 1) ↪ V)).PairwiseDisjoint (pathCopy r q) ∧
    C.biUnion (pathCopy r q) = H ∧ ∀ w ∈ C, ok w

/-- **Disjoint union of word-constrained partitions.** Word partitions on pairwise
disjoint families $H_i$ give a partition of their union using only their selected words. In
particular a common word predicate survives the operation.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: union of packings; word-level version)][glockKuhnLoOsthus2023]. -/
public theorem admissible_paths_union {V I : Type*} [DecidableEq V] {r q : ℕ}
    (S : Finset I) (H : I → Finset (Finset V)) (ok : (Fin (r + q - 1) ↪ V) → Prop)
    (sep : (↑S : Set I).PairwiseDisjoint H) (each : ∀ i ∈ S, AdmissiblePaths r q (H i) ok) :
    AdmissiblePaths r q (S.biUnion H) ok := by
  classical
  simp only [AdmissiblePaths] at each
  have select (i : ↥S) := each i i.property
  choose C dis eq valid using select
  have sub (i : ↥S) (w) (hw : w ∈ C i) : pathCopy r q w ⊆ H i := fun e he ↦
    eq i ▸ Finset.mem_biUnion.mpr ⟨w,hw,he⟩
  refine ⟨Finset.univ.biUnion C, ?_, ?_, fun w hw ↦ ?_⟩
  · intro p hp b hb ne; obtain ⟨i,_,ip⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,_,jb⟩ := Finset.mem_biUnion.mp hb
    by_cases same : i = j
    · subst j; exact dis i ip jb ne
    · exact (sep i.property j.property (fun eq ↦ same (Subtype.ext eq))).mono
        (sub i p ip) (sub j b jb)
  · ext e; constructor
    · intro he; obtain ⟨w,hw,ew⟩ := Finset.mem_biUnion.mp he
      obtain ⟨i,_,wi⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_biUnion.mpr ⟨i,i.property,sub i w wi ew⟩
    · intro he; obtain ⟨i,hi,ei⟩ := Finset.mem_biUnion.mp he
      let j : ↥S := ⟨i,hi⟩
      obtain ⟨w,hw,ew⟩ := Finset.mem_biUnion.mp ((eq j).symm ▸ ei)
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hw⟩, ew⟩
  · obtain ⟨i,_,wi⟩ := Finset.mem_biUnion.mp hw; exact valid i w wi

/-- **Joining two disjoint word-constrained partitions.** For disjoint edge families
$A,B$, partitions satisfying the same word condition give such a partition on $A\cup B$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link partitions;
constrained joining)][glockJoosKuhnOsthus2020]. -/
public theorem admissible_paths_pair {V : Type*} [DecidableEq V] {r q : ℕ} {A B : Finset (Finset V)}
    {ok : (Fin (r + q - 1) ↪ V) → Prop} (a : AdmissiblePaths r q A ok)
    (b : AdmissiblePaths r q B ok)
    (sep : Disjoint A B) : AdmissiblePaths r q (A ∪ B) ok := by
  let H (z : Bool) := if z then B else A
  have union := admissible_paths_union (Finset.univ : Finset Bool) H ok (by
    intro i _ j _ ne; cases i <;> cases j <;> first
      | exact (ne rfl).elim | exact sep | exact sep.symm)
    (fun i _ ↦ by cases i <;> assumption)
  have all : (Finset.univ : Finset Bool) = {false, true} := by decide
  simpa [H, all, Finset.union_comm] using union

/-- **Support and rank of a path window.** Every window of a simple rank-$r$ path is an
$r$-set of letters of that word.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; window support
and size)][glockJoosKuhnOsthus2020]. -/
public theorem path_window_support {V : Type*} [DecidableEq V] {r q : ℕ} (w : Fin (r + q - 1) ↪ V)
    {e : Finset V} (he : e ∈ pathCopy r q w) : e ⊆ Finset.univ.image w ∧ e.card = r := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  constructor
  · intro x hx; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rw [Finset.card_image_of_injective _ (fun j l eq ↦ Fin.ext (by
      have h := congrArg Fin.val (w.injective eq); dsimp at h; omega))]; simp

end MathlibExt.Combinatorics.UniversalCycles
