/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Leaf elimination on every subset of a finite forest

A finite graph is acyclic precisely when every nonempty vertex subset has a vertex with
at most one neighbor in that subset. This formulation includes isolated vertices and
does not require choosing a root or one component in advance.
-/

public section
namespace SimpleGraph
open Finset
variable {V : Type*} (G : SimpleGraph V)

/-- **Every nonempty subset has a vertex with at most one neighbor in the subset.**
This hereditary form of the leaf property applies also to disconnected graphs.

Source: elementary characterization proved here using the degree sum and the exclusion of cycle
graphs; used for the forest problem in J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong
Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015), [§1, p.
1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
@[expose] def LeafSubsets (S : Finset V) := ∀ A ⊆ S, A.Nonempty → ∃ x ∈ A,
  ∀ u ∈ A, ∀ v ∈ A, G.Adj x u → G.Adj x v → u = v

private theorem exists_small {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (ac : H.IsAcyclic) : ∃ x, H.degree x ≤ 1 := by
  classical
  by_contra! high
  have low : 2 * Fintype.card W ≤ ∑ x : W, H.degree x := calc
    _ = ∑ _ : W, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum (fun x _ => high x)
  have upper := ac.ncard_edgeSet_add_one_le_card
  have size : H.edgeSet.ncard = H.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [size,Nat.card_eq_fintype_card] at upper
  have count := H.sum_degrees_eq_twice_card_edges
  have bound := low.trans_eq count
  omega

/-- **Acyclicity supplies leaf pivots after any vertex deletions.** The degree sum in
an induced nonempty forest is strictly less than twice its order. Hence not every
remaining vertex can have two remaining neighbors.

Source: elementary leaf argument proved here for the forest setting of J. D. Alvarado, S. Dantas
and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015), [§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem IsAcyclic.leafSubsets {G : SimpleGraph V} (h : G.IsAcyclic) (S : Finset V) :
    G.LeafSubsets S := by
  classical
  intro A _ ne; let H := G.induce (A : Set V); let : Nonempty A := ne.to_subtype
  have ac : H.IsAcyclic := h.induce _
  obtain ⟨x,hx⟩ := exists_small H ac
  refine ⟨x,x.property,?_⟩; intro u hu v hv xu xv
  have tiny : (H.neighborFinset x).card ≤ 1 := hx
  have eq : (⟨u,hu⟩ : A) = ⟨v,hv⟩ := card_le_one.mp tiny
    _ ((H.mem_neighborFinset x ⟨u,hu⟩).mpr xu) _ ((H.mem_neighborFinset x ⟨v,hv⟩).mpr xv)
  exact congrArg Subtype.val eq

/-- **The hereditary leaf property characterizes finite forests.** Conversely, a cycle
copy has two distinct neighbors of each vertex even inside its own image; it therefore
cannot survive this test. The null graph satisfies the property vacuously.

Source: graph characterization proved here for the forest setting of J. D. Alvarado, S. Dantas
and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015), [§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem isAcyclic_iff_leafSubsets [Fintype V] : G.IsAcyclic ↔ G.LeafSubsets univ := by
  classical
  refine ⟨fun ac => ac.leafSubsets _,?_⟩; intro thin
  apply isAcyclic_iff_free_cycleGraph.mpr; intro n hn ⟨f⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  let A := univ.image (fun i : Fin (m+3) => f i)
  have inside (i : Fin (m+3)) : f i ∈ A := mem_image_of_mem _ (mem_univ _)
  obtain ⟨x,mx,one⟩ := thin A (subset_univ _) ⟨_,inside 0⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp mx
  let H := cycleGraph (m+3); have tiny : (H.neighborFinset i).card ≤ 1 := by
    apply card_le_one.mpr; intro j mj k mk; apply f.injective
    exact one _ (inside j) _ (inside k) (f.toHom.map_rel ((H.mem_neighborFinset _ _).mp mj))
      (f.toHom.map_rel ((H.mem_neighborFinset _ _).mp mk))
  change (cycleGraph (m+3)).degree i ≤ 1 at tiny; rw [cycleGraph_degree_three_le] at tiny; omega


/-- **The finite-active-set leaf test is the existing one-degeneracy predicate.** The
leaf formulation also works on a finite active set inside an infinite ambient graph.
When that ambient type is finite, it gives exactly degeneracy at most one there.

Source: elementary translation using `IsDegenerateOn` for the forest setting of J. D. Alvarado,
S. Dantas and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015), [§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem leafSubsets_iff_isDegenerateOn [Finite V] (S : Finset V) :
    G.LeafSubsets S ↔ G.IsDegenerateOn (S : Set V) 1 := by
  classical
  constructor
  · intro thin W nonempty sub; let A := W.toFinite.toFinset
    have mem (v : V) : v ∈ A ↔ v ∈ W := Set.Finite.mem_toFinset _
    obtain ⟨w,hw⟩ := nonempty
    obtain ⟨x,mx,one⟩ := thin A (fun i hi => sub ((mem i).mp hi)) ⟨w,(mem w).mpr hw⟩
    refine ⟨x,(mem x).mp mx,Set.ncard_le_one_iff_subsingleton.mpr ?_⟩
    intro i mi j mj; exact one i ((mem i).mpr mi.2) j ((mem j).mpr mj.2) mi.1 mj.1
  · intro deg A sub nonempty
    obtain ⟨x,mx,small⟩ := deg (A : Set V) nonempty sub
    refine ⟨x,mx,?_⟩; intro u hu v hv xu xv
    exact Set.ncard_le_one_iff_subsingleton.mp small ⟨xu,hu⟩ ⟨xv,hv⟩

/-- **Finite simple forests are exactly the one-degenerate graphs.** This uses the
library's unrestricted degeneracy predicate; connectivity or a chosen root is not needed.

Source: degree-sum and cycle proof here for the forest setting in J. D. Alvarado, S. Dantas and
D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem isAcyclic_iff_isDegenerate_one [Finite V] : G.IsAcyclic ↔ G.IsDegenerate 1 := by
  let := Fintype.ofFinite V
  simpa [IsDegenerate] using
    G.isAcyclic_iff_leafSubsets.trans (G.leafSubsets_iff_isDegenerateOn univ)

end SimpleGraph
