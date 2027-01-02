/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CutDivisibility

/-!
# Transporting a completed cut out of its compact alphabet
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Transport of a row without changing its owner.** Embed both $2r$-letter words
of a recorded row under the same injection, retaining their owner and their order.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; transport of
the two words)][glockJoosKuhnOsthus2020]. -/
@[expose] public def embedCutRow {V W I : Type*} {r : ℕ} (h : V ↪ W) (z : CutRow r I V) :
    CutRow r I W := (z.1,z.2.1.trans h,z.2.2.trans h)

private theorem fan {I A V : Type*} [DecidableEq A] [DecidableEq V] (r : ℕ) (h : A ↪ V)
    (x : I → A) (z : CutRow r I A) : cutFan r (fun i ↦ h (x i)) (embedCutRow h z) =
    (cutFan r x z).image (Finset.image h) := by
  simp only [cutFan,embedCutRow,path_copy_image,Finset.image_image,Function.comp_def,
    Finset.image_insert]

private theorem fans {I A V : Type*} [DecidableEq A] [DecidableEq V] [DecidableEq I] (r : ℕ)
    (h : A ↪ V) (x : I → A) (R : Finset (CutRow r I A)) :
    (R.image (embedCutRow h)).biUnion (cutFan r (fun i ↦ h (x i))) =
      (R.biUnion (cutFan r x)).image (Finset.image h) := by
  rw [Finset.image_biUnion,Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun z _ ↦ fan r h x z

/-- **Degree of a mapped edge family at a mapped root.** For an injective alphabet
map $h$, the containing-edge count at $h(s)$ is exactly its count at $s$ before mapping.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: rooted edge
incidence)][glockJoosKuhnOsthus2020]. -/
public theorem mapped_star_card {A V : Type*} [DecidableEq A] [DecidableEq V] (h : A ↪ V)
    (G : Finset (Finset A)) (s : Finset A) :
    ((G.image (Finset.image h)).filter (s.image h ⊆ ·)).card = (G.filter (s ⊆ ·)).card := by
  rw [Finset.filter_image,Finset.card_image_of_injective _ (Finset.image_injective h.injective)]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦
    Finset.image_subset_image_iff h.injective)

/-- **Compatibility of cone unions with an embedding of the physical alphabet.**
Map every letter, including the tags, by one injection $h$. The resulting cone union is
exactly the edgewise image of the former one, for arbitrary per-sheet face sets.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; physical
cone transport)][glockJoosKuhnOsthus2020]. -/
public theorem map_sheet_cones {A V W I : Type*} [Fintype I] [DecidableEq V] [DecidableEq W]
    (g : A ↪ V) (x : I ↪ V) (h : V ↪ W) (B : I → Finset (Finset A)) :
    sheetCones (g.trans h) (x.trans h) B = (sheetCones g x B).image (Finset.image h) := by
  ext e; constructor
  · intro he; obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp he
    exact Finset.mem_image.mpr ⟨_,mem_sheetCones.mpr ⟨i,f,hf,rfl⟩,by
      rw [Finset.image_insert,Finset.image_image]; rfl⟩
  · intro he; obtain ⟨e,hit,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp hit
    exact mem_sheetCones.mpr ⟨i,f,hf,by rw [Finset.image_insert,Finset.image_image]; rfl⟩

private theorem map_rows {I A V : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq V]
    {r D : ℕ} (h : A ↪ V) {U S Y : Finset A} {x : I ↪ A} {R : Finset (CutRow r I A)}
    (rows : ControlledCutRows r D U S Y x R) : ControlledCutRows r D (U.image h) (S.image h)
      (Y.image h) (x.trans h) (R.image (embedCutRow h)) := by
  classical
  have all : (R.image (embedCutRow h)).biUnion (cutFan r (x.trans h)) =
      (R.biUnion (cutFan r x)).image (Finset.image h) := fans r h x R
  refine ⟨fun z hz ↦ ?_,?_,fun e he ↦ ?_,fun s hs ↦ ?_⟩
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨fun j ↦ Finset.mem_image_of_mem h ((rows.1 w hw).1 j),fun j ↦ congrArg h
      ((rows.1 w hw).2 j)⟩
  · intro z hz w hw ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
    change Disjoint (cutFan r (fun i ↦ h (x i)) _) (cutFan r (fun i ↦ h (x i)) _)
    rw [fan,fan]; exact (Finset.disjoint_image (Finset.image_injective h.injective)).mpr
      (rows.2.1 ha hb (fun eq ↦ ne (congrArg _ eq)))
  · rw [all] at he; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    rcases rows.2.2.1 f hf with top | meet
    · left; rw [← Finset.image_sdiff _ _ h.injective,Finset.card_image_of_injective _ h.injective]
      exact top
    · obtain ⟨v,hit⟩ := meet; obtain ⟨hv,vy⟩ := Finset.mem_inter.mp hit
      exact Or.inr ⟨h v,Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem h hv,Finset.mem_image_of_mem h vy⟩⟩
  · rw [all]; by_cases img : ∃ s₀ : Finset A, s₀.image h = s
    · obtain ⟨s₀,rfl⟩ := img
      rw [Finset.card_image_of_injective _ h.injective] at hs
      rw [mapped_star_card,Finset.filter_image]
      refine ⟨(rows.2.2.2 s₀ hs).1,Finset.card_image_le.trans ?_⟩
      apply le_trans _ (rows.2.2.2 s₀ hs).2
      apply Finset.card_le_card; intro w hw; obtain ⟨hit,used⟩ := Finset.mem_filter.mp hw
      change s₀.image h ∈ pathCopy r (r + 1) (w.2.2.trans h) at used; rw [path_copy_image] at used
      obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp used
      exact Finset.mem_filter.mpr ⟨hit,Finset.image_injective h.injective eq ▸ hf⟩
    · constructor
      · rw [Finset.filter_eq_empty_iff.mpr (fun e he sub ↦ ?_),Finset.card_empty]
        · exact Nat.zero_le _
        · obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
          obtain ⟨b,_,eq⟩ := Finset.subset_image_iff.mp sub; exact img ⟨b,eq⟩
      · rw [Finset.filter_eq_empty_iff.mpr (fun z hz use ↦ ?_),Finset.card_empty]
        · exact Nat.zero_le _
        · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
          change s ∈ pathCopy r (r + 1) (w.2.2.trans h) at use; rw [path_copy_image] at use
          obtain ⟨f,_,eq⟩ := Finset.mem_image.mp use; exact img ⟨f,eq⟩

/-- **A complete compact cut transports to an arbitrary ambient alphabet.** Under any
injection $h$ of the physical alphabet, retain exactly the same bulk and map the two
words of each ordinary row. This produces a completed cut on the mapped host with the
original caps, including at ambient faces outside the image. Its total expenditure is
exactly the image of the previous one, not just a family of the same cardinality.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; chart transport of controlled cut schedules)][glockKuhnLoOsthus2023]. -/
public theorem embed_cut_pass {A V W I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    [DecidableEq I] [DecidableEq V] [DecidableEq W] {r D : ℕ} (g : A ↪ V) (x : I ↪ V)
    (h : V ↪ W) (S : Finset A) (Y : Finset V) (G K : Finset (Finset V))
    (B : I → Finset (Finset A)) (R : Finset (CutRow r I V))
    (pass : TaggedCutPass r D g x S Y G K B R) :
    let R' := R.image (embedCutRow h)
    TaggedCutPass r D (g.trans h) (x.trans h) S (Y.image h) (G.image (Finset.image h))
      (K.image (Finset.image h)) B R' ∧ cutUsed r (g.trans h) (x.trans h) B R' =
        (cutUsed r g x B R).image (Finset.image h) := by
  classical
  intro R'
  have rs := map_rows h (x := x) pass.2.1
  have univEq (T : Finset A) : (T.image g).image h = T.image (g.trans h) := by
    rw [Finset.image_image]; rfl
  rw [univEq,univEq] at rs
  have fanEq : R'.biUnion (cutFan r (x.trans h)) =
      (R.biUnion (cutFan r x)).image (Finset.image h) := fans r h x R
  have eq : cutUsed r (g.trans h) (x.trans h) B R' =
      (cutUsed r g x B R).image (Finset.image h) := by
    rw [cutUsed,cutUsed,map_sheet_cones,fanEq,Finset.image_union]
  refine ⟨⟨pass.1,rs,?_,eq ▸ Finset.image_mono _ pass.2.2.2.1,?_⟩,eq⟩
  · rw [map_sheet_cones,fanEq]
    exact (Finset.disjoint_image (Finset.image_injective h.injective)).mpr
      pass.2.2.1
  · rw [eq,← Finset.image_sdiff _ _ (Finset.image_injective h.injective)]
    exact Finset.image_mono _ pass.2.2.2.2

end MathlibExt.Combinatorics.UniversalCycles
