/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CutRows

/-!
# Extracting a top slice from the evolving physical host
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Exterior multiplicity of a tagged inner face.** With an exterior tag $x$, the
number of letters of its cone outside the charted child is one more than the number of
letters of the underlying face outside the child in inner coordinates.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cut profiles)][glockKuhnLoOsthus2023]. -/
public theorem cone_cut_size {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (g : V ↪ W) (S f : Finset V) (x : W) (out : x ∉ Finset.univ.image g) :
    (insert x (f.image g) \ S.image g).card = (f \ S).card + 1 := by
  have xs : x ∉ S.image g := fun h ↦ out (Finset.image_mono g (Finset.subset_univ S) h)
  have xf : x ∉ f.image g := fun h ↦ out (Finset.image_mono g (Finset.subset_univ f) h)
  have eq : insert x (f.image g) \ S.image g = insert x (f.image g \ S.image g) := by
    ext; simp only [Finset.mem_insert, Finset.mem_sdiff]; grind
  rw [eq,Finset.card_insert_of_notMem (fun h ↦ xf (Finset.mem_sdiff.mp h).1),
    ← Finset.image_sdiff _ _ g.injective, Finset.card_image_of_injective _ g.injective]

/-- **Taking unions before or after forming the cones.** Coning the sheetwise
unions $P_i\cup Q_i$ gives the union of the two tagged families.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: links; union
bookkeeping)][glockJoosKuhnOsthus2020]. -/
public theorem sheet_cones_union {V W I : Type*} [Fintype I] [DecidableEq W] [DecidableEq V]
    (g : V ↪ W) (x : I → W) (P Q : I → Finset (Finset V)) :
    sheetCones g x (fun i ↦ P i ∪ Q i) = sheetCones g x P ∪ sheetCones g x Q := by
  ext e; simp only [mem_sheetCones,Finset.mem_union]; grind

/-- **Reading the live top slice and its deficit.** Let $r>0$ and let the represented tags be
distinct and outside the inner chart image. Assume $G$ lies in the tagged layer numbered $j+1$,
with missing $r$-degree at most $D$ there. At each tag keep the inner $r$-sets with exactly $j+1$
letters outside the child whose actual cone lies in $G$. Their tagged union is exactly $G$ minus
layer $j$. In each such slice at most $D$ missing faces contain any fixed $(r-1)$-set.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; evolving top slice extraction)][glockKuhnLoOsthus2023]. -/
public theorem read_live_slice {m n r j D : ℕ} {I : Type*} [Fintype I] (hr : 0 < r)
    (g : Fin m ↪ Fin n) (x : I ↪ Fin n) (S₀ : Finset (Fin m)) (G : Finset (Finset (Fin n)))
    (out : ∀ i, x i ∉ Finset.univ.image g) :
    let layers := taggedCutLayers (Finset.univ.image g) (S₀.image g) x r
    let slice := sliceEdges (Finset.univ \ S₀) r (j+1)
    let H := fun i ↦ slice.filter fun f ↦ insert (x i) (f.image g) ∈ G
    G ⊆ layers (j+1) → (∀ s : Finset (Fin n), s.card = r →
      (((layers (j+1)) \ G).filter (s ⊆ ·)).card ≤ D) →
    sheetCones g x H = G \ layers j ∧ ∀ i (s : Finset (Fin m)), s.card = r-1 →
      ((slice \ H i).filter (s ⊆ ·)).card ≤ D := by
  classical
  intro layers slice H sub defect
  have level (f : Finset (Fin m)) : f ∩ (Finset.univ \ S₀) = f \ S₀ := by ext; simp
  have form (k) := tagged_layers_coordinates g x S₀ r k out
  have iff_at (k i f) : insert (x i) (f.image g) ∈ layers k ↔
      f ∈ lowerLayers Finset.univ S₀ r k := by
    change _ ∈ taggedCutLayers _ _ _ _ _ ↔ _; rw [form]
    constructor
    · intro hit; obtain ⟨z,e,h,eq⟩ := mem_sheetCones.mp hit
      obtain ⟨_,ef⟩ := equal_cone_coordinates g x out eq; exact ef ▸ h
    · intro h; exact mem_sheetCones.mpr ⟨i,f,h,rfl⟩
  constructor
  · ext e; constructor
    · intro h; obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp h
      obtain ⟨valid,used⟩ := Finset.mem_filter.mp hf
      have count := (Finset.mem_filter.mp valid).2; rw [level] at count
      exact Finset.mem_sdiff.mpr ⟨used,fun inc ↦ by
        have cap := (Finset.mem_filter.mp ((iff_at j i f).mp inc)).2; omega⟩
    · intro h; obtain ⟨live,high⟩ := Finset.mem_sdiff.mp h
      have asCone : e ∈ sheetCones g x (fun _ ↦ lowerLayers Finset.univ S₀ r (j+1)) := by
        rw [← form]; exact sub live
      obtain ⟨i,f,hf,eq⟩ := mem_sheetCones.mp asCone
      have no : f ∉ lowerLayers Finset.univ S₀ r j := fun below ↦
        high (eq ▸ (iff_at j i f).mpr below)
      obtain ⟨rank,cap⟩ := Finset.mem_filter.mp hf
      have more : j < (f \ S₀).card := lt_of_not_ge (fun le ↦ no (Finset.mem_filter.mpr ⟨rank,le⟩))
      exact mem_sheetCones.mpr ⟨i,f,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨rank,(level f) ▸ (by omega : (f \ S₀).card = j+1)⟩,eq.symm ▸ live⟩,eq⟩
  · intro i s hs
    have fresh (f : Finset (Fin m)) : x i ∉ f.image g := fun h ↦ out i
      (Finset.image_mono g (Finset.subset_univ f) h)
    apply le_trans _ (defect (insert (x i) (s.image g)) (by
      rw [Finset.card_insert_of_notMem (fresh _),Finset.card_image_of_injective _ g.injective,hs]
      omega))
    apply Finset.card_le_card_of_injOn (fun f : Finset (Fin m) ↦ insert (x i) (f.image g))
    · intro f hf; obtain ⟨gone,inc⟩ := Finset.mem_filter.mp hf
      obtain ⟨eligible,absent⟩ := Finset.mem_sdiff.mp gone
      obtain ⟨rank,count⟩ := Finset.mem_filter.mp eligible; rw [level] at count
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(iff_at _ i f).mpr (Finset.mem_filter.mpr
        ⟨rank,count.le⟩),fun h ↦ absent (Finset.mem_filter.mpr ⟨eligible,h⟩)⟩,
        Finset.insert_subset_insert _ (Finset.image_mono g inc)⟩
    · intro f _ h _ eq; exact (equal_cone_coordinates g x out eq).2

end MathlibExt.Combinatorics.UniversalCycles
