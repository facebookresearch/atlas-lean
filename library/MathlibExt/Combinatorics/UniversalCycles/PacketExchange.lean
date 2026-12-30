/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.WordPartition

/-!
# Joining the two sides of a collection of path slides
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Partition by a single admissible word.** If $w$ satisfies the admissibility
condition and its forward windows form $H$, the singleton word family partitions $H$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; singleton
partition)][glockJoosKuhnOsthus2020]. -/
public theorem admissible_paths_single {V : Type*} [DecidableEq V] {r q : ℕ} {H : Finset (Finset V)}
    {ok : (Fin (r + q - 1) ↪ V) → Prop} (w : Fin (r + q - 1) ↪ V) (eq : pathCopy r q w = H)
    (valid : ok w) : AdmissiblePaths r q H ok := by
  classical
  exact ⟨{w}, by simp, by simpa using eq, fun u hu ↦ (Finset.mem_singleton.mp hu).symm ▸ valid⟩

/-- **Packet exchange from admissible partitions.** Let the roots $e_i$ and payments $f_i$ be
distinct within and across both lists. They lie outside $A$ and every middle family $M_j$; the
middle families are pairwise disjoint and disjoint from $A$. Suppose each of $M_i\cup\{e_i\}$ and
$M_i\cup\{f_i\}$ has a partition into admissible paths of $q$ windows of rank $r$. These
partitions need not consist of single words. For each side $z$, assume $A$ together with its
payments has such a partition. Then all middle families, all payments, $A$, and precisely the
additional roots on side $z$ together have such a partition, using the same admissibility
predicate.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; slide and payment accounting)][glockKuhnLoOsthus2023]. -/
public theorem slide_packet_exchange {V I : Type*} [DecidableEq V] [Fintype I] {r q : ℕ}
    (e f : I → Finset V) (side : I → Bool) (M : I → Finset (Finset V)) (A : Finset (Finset V))
    (ok : (Fin (r + q - 1) ↪ V) → Prop) (ei : Function.Injective e) (fi : Function.Injective f)
    (apart : ∀ i j, e i ≠ f j) (em : ∀ i j, e i ∉ M j) (fm : ∀ i j, f i ∉ M j)
    (ea : ∀ i, e i ∉ A) (fa : ∀ i, f i ∉ A) (ma : ∀ i, Disjoint (M i) A)
    (mm : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (paths : ∀ i, AdmissiblePaths r q (insert (e i) (M i)) ok ∧
      AdmissiblePaths r q (insert (f i) (M i)) ok)
    (pay : ∀ z, AdmissiblePaths r q (A ∪ (Finset.univ.filter (side · = z)).image f) ok) :
    let B := (Finset.univ.biUnion M ∪ Finset.univ.image f) ∪ A
    ∀ z, AdmissiblePaths r q (B ∪ (Finset.univ.filter (side · = z)).image e) ok := by
  classical
  intro B z
  let atSide := Finset.univ.filter (side · = z)
  let pick (i : I) := if side i = z then e i else f i
  let H (i : I) := insert (pick i) (M i)
  have pi : Function.Injective pick := by
    intro i j eq; dsimp only [pick] at eq
    split_ifs at eq <;> first | exact ei eq | exact fi eq | exact (apart _ _ eq).elim
                               | exact (apart _ _ eq.symm).elim
  have fresh (i j) : pick i ∉ M j := by dsimp only [pick]; split_ifs <;> first | apply em | apply fm
  have disj : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint H := by
    intro i _ j _ ne; apply Finset.disjoint_left.mpr; intro b hi hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (Finset.mem_insert.mp hj).elim (fun eq ↦ ne (pi eq)) (fresh i j)
    · exact (Finset.mem_insert.mp hj).elim (fun eq ↦ fresh j i (eq ▸ hi))
        (Finset.disjoint_left.mp (mm _ _ ne) hi)
  have cover := admissible_paths_union Finset.univ H ok disj (fun i _ ↦ by
    dsimp only [H, pick]; split_ifs <;> first | exact (paths i).1 | exact (paths i).2)
  have finalSep : Disjoint (Finset.univ.biUnion H) (A ∪ atSide.image f) := by
    apply Finset.disjoint_left.mpr; intro b hb hd
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
    rcases Finset.mem_union.mp hd with ha | ht
    · rcases Finset.mem_insert.mp hi with rfl | hm
      · dsimp only [pick] at ha; split_ifs at ha <;> first | exact ea _ ha | exact fa _ ha
      · exact Finset.disjoint_left.mp (ma i) hm ha
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
      rcases Finset.mem_insert.mp hi with eq | hm
      · dsimp only [pick] at eq
        split_ifs at eq with cond
        · exact apart _ _ eq.symm
        · exact cond (fi eq ▸ (Finset.mem_filter.mp hj).2)
      · exact fm j i hm
  have joined := admissible_paths_pair cover (pay z) finalSep
  have eq : (Finset.univ.biUnion H ∪ (A ∪ atSide.image f)) = B ∪ atSide.image e := by
    ext b
    simp only [H, B, atSide, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_image, Finset.mem_insert, Finset.mem_univ, true_and]
    dsimp only [pick]; grind
  exact eq ▸ joined

end MathlibExt.Combinatorics.UniversalCycles
