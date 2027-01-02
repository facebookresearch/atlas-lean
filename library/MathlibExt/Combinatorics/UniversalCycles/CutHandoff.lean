/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FixedCutPass
import MathlibExt.Combinatorics.UniversalCycles.LayerIteration

/-!
# The actual child and grandchild after a complete joint cut pass
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Zero layer with exterior tags.** Suppose every tag $x_i$ lies outside the image of the
injective chart $g$. With parent $g(V)$ and child $g(S)$, the zero layer consists exactly of
$\{x_i\}\cup g(f)$ for tags $i$ and $r$-subsets $f$ of $S$. Distinctness of the tags is not
needed.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cut profiles)][glockKuhnLoOsthus2023]. -/
public theorem tagged_zero_layer {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]
    [DecidableEq W] (g : V ↪ W) (x : I → W) (S : Finset V) (r : ℕ)
    (out : ∀ i, x i ∉ Finset.univ.image g) :
    taggedCutLayers (Finset.univ.image g) (S.image g) x r 0 =
      sheetCones g x (fun _ ↦ S.powersetCard r) := by
  classical
  rw [tagged_layers_coordinates g x S r 0 out]; apply congrArg (sheetCones g x); funext i
  ext f; simp only [lowerLayers,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,
    true_and,Nat.le_zero,Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]; tauto

/-- **Child exclusion of a completed cut's paired bulk.** At distinct exterior tags
every bulk face falls outside the child $S$, so the tagged bulk is disjoint from the
entire eligible child, even on sheets that originally had holes.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cut expenditure; exclusion of bulk from the child)][glockKuhnLoOsthus2023]. -/
public theorem cut_bulk_avoids_child {V W I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    [DecidableEq W] {r D : ℕ} (g : V ↪ W) (x : I ↪ W) (S : Finset V)
    (out : ∀ i, x i ∉ Finset.univ.image g) {Y : Finset W} {G K : Finset (Finset W)}
    {B : I → Finset (Finset V)} {R : Finset (CutRow r I W)}
    (pass : TaggedCutPass r D g x S Y G K B R) :
    Disjoint (sheetCones g x B) (sheetCones g x (fun _ ↦ S.powersetCard r)) := by
  classical
  apply Finset.disjoint_left.mpr; intro e bulk eh
  obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp bulk
  obtain ⟨l,u,hu,eq⟩ := mem_sheetCones.mp eh
  have same := (equal_cone_coordinates g x out eq).2
  exact ((pass.1 i).2 f hf).2 (same ▸ (Finset.mem_powersetCard.mp hu).1)

/-- **Exact one-generation handoff after all positive slices.** Suppose a completed
cut pass leaves only tagged faces of the child $S$, and its filling pool $Y$ is inside
the inner alphabet. The tagged child gains at most $D$ new missing edges through any
$r$-set, and the tagged grandchild $Q\subseteq S$ gains none if its image avoids $Y$.
These conclusions concern removal of the whole physical expenditure, not just some
independently chosen ordinary partition of the same roots.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex accounting; exact cut handoff)][glockKuhnLoOsthus2023]. -/
public theorem complete_cut_handoff {V W I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    [DecidableEq W] {r D : ℕ} (g : V ↪ W) (x : I ↪ W) (S Q : Finset V) (qs : Q ⊆ S)
    (Y : Finset W) (out : ∀ i, x i ∉ Finset.univ.image g) (yu : Y ⊆ Finset.univ.image g)
    (guard : Disjoint (Q.image g) Y) (G : Finset (Finset W)) (B : I → Finset (Finset V))
    (R : Finset (CutRow r I W)) : let child := sheetCones g x (fun _ ↦ S.powersetCard r)
    let deep := sheetCones g x (fun _ ↦ Q.powersetCard r)
    TaggedCutPass r D g x S Y G child B R → let used := cutUsed r g x B R
      (G \ used ⊆ child) ∧ (deep \ (G \ used) = deep \ G) ∧ Disjoint deep used ∧
      ∀ s : Finset W, s.card = r → ((child \ (G \ used)).filter (s ⊆ ·)).card ≤
        ((child \ G).filter (s ⊆ ·)).card + D := by
  classical
  intro child deep pass used
  have lower : Disjoint (sheetCones g x B) child := cut_bulk_avoids_child g x S out pass
  have dc : deep ⊆ child := by
    intro e he; obtain ⟨i,f,hf,eq⟩ := mem_sheetCones.mp he
    exact mem_sheetCones.mpr ⟨i,f,Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hf).1.trans qs,(Finset.mem_powersetCard.mp hf).2⟩,eq⟩
  have protect : Disjoint deep used := by
    apply Finset.disjoint_left.mpr; intro e he spent
    have ordinary := (Finset.mem_union.mp spent).resolve_left (fun h ↦ Finset.disjoint_left.mp
      lower h (dc he))
    obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp he
    obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp hf
    have level := cone_cut_size g S f (x i) (out i)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (sub.trans qs),Finset.card_empty] at level
    obtain ⟨y,hit⟩ := ((pass.2.1.2.2.1 _ ordinary).resolve_left (by omega))
    obtain ⟨ey,yy⟩ := Finset.mem_inter.mp hit
    have ins := (Finset.mem_insert.mp ey).resolve_left (fun eq ↦ out i (eq ▸ yu yy))
    exact Finset.disjoint_left.mp guard (Finset.image_mono g sub ins) yy
  refine ⟨pass.2.2.2.2,?_,protect,fun s hs ↦ ?_⟩
  · ext e; simp only [Finset.mem_sdiff]
    have h : e ∈ deep → e ∉ used := fun he ↦ Finset.disjoint_left.mp protect he
    tauto
  · have inc : child \ (G \ used) ⊆ (child \ G) ∪ R.biUnion (cutFan r x) := by
      intro e he; obtain ⟨eh,absent⟩ := Finset.mem_sdiff.mp he
      by_cases live : e ∈ G
      · have h : e ∈ used := by by_contra no; exact absent (Finset.mem_sdiff.mpr ⟨live,no⟩)
        exact Finset.mem_union_right _ ((Finset.mem_union.mp h).resolve_left
          (fun bulk ↦ Finset.disjoint_left.mp lower bulk eh))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨eh,live⟩)
    have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) inc)
    rw [Finset.filter_union] at le; exact (le.trans (Finset.card_union_le ..)).trans
      (Nat.add_le_add_left (pass.2.1.2.2.2 s hs).1 _)

end MathlibExt.Combinatorics.UniversalCycles
