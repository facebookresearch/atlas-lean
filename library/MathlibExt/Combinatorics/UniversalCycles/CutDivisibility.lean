/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CutHandoff
public import MathlibExt.Combinatorics.UniversalCycles.LinkGridRule
import MathlibExt.Combinatorics.UniversalCycles.LinkCapacity
import MathlibExt.Combinatorics.UniversalCycles.PathRuns
import MathlibExt.Combinatorics.UniversalCycles.WordPartition
import MathlibExt.Combinatorics.UniversalCycles.BlockPacking

/-!
# Reading each sheet after a complete physical cut
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem base_eq {V : Type*} [DecidableEq V] {I : Type*} (U : Finset V) (x : I ↪ V)
    (out : ∀ i, x i ∉ U) {i j : I} {e f : Finset V} (eu : e ⊆ U) (away : x j ∉ f)
    (h : insert (x i) e = insert (x j) f) : i = j ∧ e = f := by
  have me := (Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_self (x j) f)).resolve_right
    (fun inE ↦ out j (eu inE))
  have ij := x.injective me; subst j
  have eq := congrArg (fun s : Finset V ↦ s.erase (x i)) h
  rw [Finset.erase_insert (fun h ↦ out i (eu h)),Finset.erase_insert away] at eq
  exact ⟨rfl,eq⟩

/-- **Reading a cut's precise link partition.** For a valid cut pass at rank $r$,
the spent link at each exterior tag is the disjoint union of the mapped paired bulk
and the forward windows of the retained
rows owned by that tag. The forward windows at that owner are pairwise disjoint. This
identity on actual faces preserves the original row data for its later physical lift.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; reading the
physical expenditure)][glockJoosKuhnOsthus2020]. -/
public theorem cut_spent_link {V W I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq W] [DecidableEq I] {r D : ℕ} (g : V ↪ W) (x : I ↪ W) (S : Finset V)
    (Y : Finset W) (G : Finset (Finset W)) (B : I → Finset (Finset V)) (R : Finset (CutRow r I W))
    (out : ∀ i, x i ∉ Finset.univ.image g) (K : Finset (Finset W)) :
    TaggedCutPass r D g x S Y G K B R → ∀ i,
      let P := (B i).image (Finset.image g)
      let rows := R.filter fun z ↦ z.1 = i
      let path := fun z : CutRow r I W ↦ pathCopy r (r+1) z.2.1
      vertexLink (cutUsed r g x B R) (x i) = P ∪ rows.biUnion path ∧
        Disjoint P (rows.biUnion path) ∧ (↑rows : Set (CutRow r I W)).PairwiseDisjoint path := by
  classical
  intro pass i P rows path
  let U := Finset.univ.image g
  let Q := rows.biUnion path
  let used := vertexLink (cutUsed r g x B R) (x i)
  have inner {z : CutRow r I W} (hz : z ∈ R) {e : Finset W} (he : e ∈ path z) : e ⊆ U :=
    (path_window_support _ he).1.trans
      (Finset.image_subset_iff.mpr fun j _ ↦ (pass.2.1.1 z hz).1 j)
  have bulk {f : Finset W} (hf : f ∈ P) : insert (x i) f ∈ sheetCones g x B := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hf; exact mem_sheetCones.mpr ⟨i,v,hv,rfl⟩
  have fan {e : Finset W} (he : e ∈ Q) : insert (x i) e ∈ R.biUnion (cutFan r x) := by
    obtain ⟨z,hz,here⟩ := Finset.mem_biUnion.mp he
    obtain ⟨inR,eq⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨z,inR,eq ▸ Finset.mem_image_of_mem (insert (x z.1)) here⟩
  have eq : used = P ∪ Q := by
    ext e; constructor
    · intro he; rcases Finset.mem_union.mp (mem_vertexLink.mp he).2 with h | h
      · obtain ⟨l,f,hf,eq⟩ := mem_sheetCones.mp h
        obtain ⟨li,img⟩ := base_eq U x out (Finset.image_mono g (Finset.subset_univ f))
          (mem_vertexLink.mp he).1 eq
        subst l; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f,hf,img⟩)
      · obtain ⟨z,hz,cf⟩ := Finset.mem_biUnion.mp h; obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp cf
        obtain ⟨owner,fe⟩ := base_eq U x out (inner hz hf) (mem_vertexLink.mp he).1 eq
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z,Finset.mem_filter.mpr ⟨hz,owner⟩,fe ▸ hf⟩)
    · intro he; rcases Finset.mem_union.mp he with h | h
      · refine mem_vertexLink.mpr ⟨?_,Finset.mem_union_left _ (bulk h)⟩
        obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h; exact fun hit ↦ out i
          (Finset.image_mono g (Finset.subset_univ f) hit)
      · refine mem_vertexLink.mpr ⟨?_,Finset.mem_union_right _ (fan h)⟩
        obtain ⟨z,hz,hit⟩ := Finset.mem_biUnion.mp h
        exact fun present ↦ out i (inner (Finset.mem_filter.mp hz).1 hit present)
  refine ⟨eq,Finset.disjoint_left.mpr (fun e he h ↦
    Finset.disjoint_left.mp pass.2.2.1 (bulk he) (fan h)),?_⟩
  intro z hz w hw ne; apply Finset.disjoint_left.mpr; intro e ez ew
  obtain ⟨zr,zi⟩ := Finset.mem_filter.mp hz; obtain ⟨wr,wi⟩ := Finset.mem_filter.mp hw
  exact Finset.disjoint_left.mp (pass.2.1.2.1 zr wr ne)
    (Finset.mem_image_of_mem (insert (x z.1)) ez)
    ((zi.trans wi.symm).symm ▸ Finset.mem_image_of_mem (insert (x w.1)) ew)

/-- **Divisible residual on each prescribed child.** Suppose $r>0$, the tags are distinct and
outside the entire chart image, and a completed pass on $G$ has residual constraint equal to the
cones over the charted child's $r$-sets. At each tag the spent link partitions into paths of
$r+1$ windows. The link of the actual remaining host lies on the charted child, and its
cardinality is divisible by $r+1$ if the original link cardinality was.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; per-owner
divisibility after a physical pass)][glockJoosKuhnOsthus2020]. -/
public theorem cut_residual_divisibility {V W I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq W] {r D : ℕ} (hr : 0 < r) (g : V ↪ W) (x : I ↪ W) (S : Finset V)
    (Y : Finset W) (G : Finset (Finset W)) (B : I → Finset (Finset V)) (R : Finset (CutRow r I W))
    (out : ∀ i, x i ∉ Finset.univ.image g) : let child := sheetCones g x (fun _ ↦ S.powersetCard r)
    TaggedCutPass r D g x S Y G child B R → let spent := cutUsed r g x B R
      ∀ i, HasPathPartition r (r+1) (vertexLink spent (x i)) ∧
        vertexLink (G \ spent) (x i) ⊆ (S.image g).powersetCard r ∧
        (r+1 ∣ (vertexLink G (x i)).card → r+1 ∣ (vertexLink (G \ spent) (x i)).card) := by
  classical
  intro child pass spent i
  let used := vertexLink spent (x i)
  obtain ⟨eq,dis,apart⟩ := cut_spent_link g x S Y G B R out child pass i
  have parts : HasPathPartition r (r+1) used := by
    change HasPathPartition r (r+1) (vertexLink (cutUsed r g x B R) (x i))
    rw [eq]; apply path_partition_pair
      (paired_to_path_partition (paired_partition_image (pass.1 i).1 g)) _ dis
    apply path_partition_union _ _ apart; intro z _
    exact ⟨{z.2.1},by simp,Finset.singleton_biUnion ..⟩
  have rem : vertexLink (G \ spent) (x i) = vertexLink G (x i) \ used := by
    ext e; simp only [used,mem_vertexLink, Finset.mem_sdiff]; tauto
  refine ⟨parts,?_,fun div ↦ ?_⟩
  · intro e he; obtain ⟨away,hit⟩ := mem_vertexLink.mp he
    obtain ⟨l,f,hf,eq⟩ := mem_sheetCones.mp (pass.2.2.2.2 hit)
    have lower := (Finset.mem_insert.mp (eq.symm ▸ Finset.mem_insert_self (x i) e)).resolve_right
      (fun h ↦ out i (Finset.image_mono g (Finset.subset_univ f) h))
    rw [← lower] at eq
    have trim := congrArg (fun z : Finset W ↦ z.erase (x i)) eq
    rw [Finset.erase_insert (fun h ↦ out i (Finset.image_mono g (Finset.subset_univ f) h)),
      Finset.erase_insert away] at trim
    exact trim ▸ Finset.mem_powersetCard.mpr
      ⟨Finset.image_mono g (Finset.mem_powersetCard.mp hf).1,
      (Finset.card_image_of_injective _ g.injective).trans (Finset.mem_powersetCard.mp hf).2⟩
  · rw [rem,Finset.card_sdiff_of_subset (show used ⊆ vertexLink G (x i) from fun e he ↦
      mem_vertexLink.mpr ⟨(mem_vertexLink.mp he).1,pass.2.2.2.1 (mem_vertexLink.mp he).2⟩)]
    exact Nat.dvd_sub div (path_partition_dvd hr parts)

end MathlibExt.Combinatorics.UniversalCycles
