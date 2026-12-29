/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.BicliqueCoverLoads
public import CSLibExt.Algorithms.Lean.Greedy.HuffmanPrefixFree

/-!
# Huffman-optimal weighted biclique partitions of complete graphs

Use the path length objective, not encoded bit count: a singleton has zero graph load.
The input is an arbitrary repetition-free listing of the finite vertex type.
-/

namespace SimpleGraph.BicliqueLoads

open Finset Cslib.Algorithms.Lean MathlibExt.InformationTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma paths_prefix (T : HuffmanTree V) (all : ∀ v, v ∈ T.symbols) :
    IsPrefixFree (fun v => (T.pathCode? v).getD []) := by
  cases T with
  | leaf u w =>
    intro a b ne; have eq (i : V) : i = u := by
      simpa [HuffmanTree.symbols, HuffmanTree.weightedLeaves] using all i
    exact (ne ((eq a).trans (eq b).symm)).elim
  | fork l r =>
    let T := HuffmanTree.fork l r
    intro a b ne; exact T.prefixFree (a₁ := ⟨a, all a⟩) (a₂ := ⟨b, all b⟩)
      (fun eq => ne (congrArg Subtype.val eq))

/-- **Huffman's weighted path length is the exact minimum complete-graph biclique load.**
Give each vertex a nonnegative integer weight and run the binary Huffman algorithm on a
list containing each vertex exactly once. If the run returns $T$, its weighted path length
is the cost of a biclique partition and is a lower bound on the cost of every biclique
cover, including covers with repeated edges. For a singleton the path has length zero,
not the one bit used by the encoder's separate output convention.

Source: D. A. Huffman, *A Method for the Construction of Minimum-Redundancy Codes* (1952),
for optimal binary coding, as stated in [E. Modiano, MIT 16.36, Lecture 5, slide 10](https://ocw.mit.edu/courses/16-36-communication-systems-engineering-spring-2009/8d1958c0df197247e643e51d3eb5092e_MIT16_36s09_lec05.pdf#page=11).
The graph optimization is deduced here; the objective is weighted path length even when a
weight is zero. -/
public theorem huffman_optimal_biclique_partition (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (w : V → ℕ) (T : HuffmanTree V)
    (run : huffman (xs.map fun v => (v, w v)) = some T) :
    (∃ (m : ℕ) (P Q : Fin m → Finset V),
      (∀ i, (P i).Nonempty ∧ (Q i).Nonempty ∧ (⊤ : SimpleGraph V).IsCompleteBetween (P i) (Q i)) ∧
      (∀ u v : V, u ≠ v → ∃! i, Across P Q i u v) ∧
      (∑ v, w v * load P Q v) = T.weightedPathLength) ∧
    ∀ (m : ℕ) (L R : Fin m → Finset V), (∀ i, Disjoint (L i) (R i)) →
      (∀ u v : V, u ≠ v → ∃ i, Across L R i u v) →
      T.weightedPathLength ≤ ∑ v, w v * load L R v := by
  classical
  let input := xs.map (fun v => (v, w v))
  have fst : input.map Prod.fst = xs := by simp [input, List.map_map, Function.comp_def]
  have leaves := huffman_weightedLeaves_perm run
  have perms : T.symbols.Perm xs := fst ▸ leaves.map Prod.fst
  have listSum (f : V → ℕ) : (xs.map f).sum = ∑ v, f v := by
    have eq : xs.toFinset = univ := by ext i; simp [all i]
    rw [← List.sum_toFinset f nd, eq]
  have lower (m : ℕ) (L R : Fin m → Finset V) (d : ∀ i, Disjoint (L i) (R i))
      (hit : ∀ u v : V, u ≠ v → ∃ i, Across L R i u v) :
      T.weightedPathLength ≤ ∑ v, w v * load L R v := by
    obtain ⟨c, pf, le⟩ :=
      (weighted_cover_iff_code w (∑ v, w v * load L R v)).mp ⟨m, L, R, d, hit, le_rfl⟩
    have onInput : IsPrefixFree (fun s : {a // a ∈ input.map Prod.fst} => c s.val) :=
      fun _ _ ne => pf (fun eq => ne (Subtype.ext eq))
    have h := huffman_optimal_prefixFree (input := input) run onInput
    simpa only [input, List.map_map, Function.comp_def, listSum] using h.trans (by
      simpa only [input, List.map_map, Function.comp_def, listSum] using le)
  let c (v : V) := (T.pathCode? v).getD []
  have pf : IsPrefixFree c := paths_prefix T (fun i => perms.mem_iff.mpr (all i))
  have len : (∑ v, w v * (c v).length) = T.weightedPathLength := by
    let f (p : V × ℕ) := p.2 * ((T.pathCode? p.1).map List.length).getD 0
    have he (v : V) : f (v, w v) = w v * (c v).length := by
      cases h : T.pathCode? v <;> simp [f, c, h]
    have h := HuffmanTree.weightedPathLength_eq_sum_pathLengths (perms.nodup_iff.mpr nd)
    change (T.weightedLeaves.map f).sum = _ at h
    rw [(leaves.map f).sum_eq, List.map_map, Function.comp_def] at h
    simpa only [he, listSum] using h
  obtain ⟨m, P, Q, side, part, le⟩ := partition_of_prefix_code c pf
  refine ⟨⟨m, P, Q, side, part, le_antisymm ?_ (lower _ _ _
    (fun i => Finset.disjoint_coe.mp (side i).2.2.disjoint)
    (fun u v ne => (part u v ne).exists))⟩, lower⟩
  exact len ▸ sum_le_sum (s := (univ : Finset V)) (fun v _ => Nat.mul_le_mul_left _ (le v))

end SimpleGraph.BicliqueLoads
