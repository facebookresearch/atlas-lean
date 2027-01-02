/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FixedSliceRows

/-!
# The changing tagged host at a fixed cut
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Tagged layers at a cut.** Keep the $(r+1)$-sets $e$ with $|e\setminus S|\le j+1$,
$|e\setminus U|=1$, and $x_i\in e$ for some tag $i$. The last two tests are separate: a tag in
$U$ need not be the unique letter outside $U$. If $S\subseteq U$ and all tags lie outside $U$,
the layer at $j=0$ consists of a tag together with $r$ letters of $S$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; tagged cut filtration)][glockKuhnLoOsthus2023]. -/
@[expose] public def taggedCutLayers {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (U S : Finset V) (x : I → V) (r j : ℕ) :=
  (lowerLayers Finset.univ S (r + 1) (j + 1)).filter fun e ↦ (e \ U).card = 1 ∧ ∃ i, x i ∈ e

private theorem outside_cone {V : Type*} [DecidableEq V] (e S : Finset V) (x : V) (xs : x ∉ S)
    (xe : x ∉ e) : (insert x e \ S).card = (e \ S).card + 1 := by
  have eq : insert x e \ S = insert x (e \ S) := by ext; simp [Finset.mem_sdiff]; grind
  rw [eq,Finset.card_insert_of_notMem (fun h ↦ xe (Finset.mem_sdiff.mp h).1)]

/-- **Reading an eligible cone in inner coordinates.** Inject the inner alphabet into
the ambient alphabet by $g$, and give each sheet an exterior tag. An eligible cone
in the layers through $j$ is exactly a tag added to an inner $r$-set with at most $j$
letters outside the child in inner coordinates. This describes both the top slice and
the immediately lower eligible reserve.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; coordinate form of the tagged layers)][glockKuhnLoOsthus2023]. -/
public theorem tagged_layers_coordinates {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]
    [DecidableEq V] [DecidableEq W] (g : V ↪ W) (x : I → W) (S : Finset V) (r j : ℕ)
    (outside : ∀ i, x i ∉ Finset.univ.image g) :
    taggedCutLayers (Finset.univ.image g) (S.image g) x r j =
      sheetCones g x (fun _ ↦ lowerLayers Finset.univ S r j) := by
  classical
  let U := Finset.univ.image g
  have su := Finset.image_mono g (Finset.subset_univ S)
  have outer (i) : x i ∉ S.image g := fun h ↦ outside i (su h)
  have proj (f : Finset V) : f.image g ⊆ U := Finset.image_mono g (Finset.subset_univ f)
  have count (i) (f : Finset V) : (insert (x i) (f.image g) \ S.image g).card =
      (f \ S).card + 1 := by
    rw [outside_cone _ _ _ (outer _) (fun h ↦ outside i (proj f h)),
      ← Finset.image_sdiff _ _ g.injective,Finset.card_image_of_injective _ g.injective]
  ext e; constructor
  · intro he; obtain ⟨low,one,⟨i,xi⟩⟩ := Finset.mem_filter.mp he
    obtain ⟨shape,level⟩ := Finset.mem_filter.mp low
    obtain ⟨y,ey⟩ := Finset.card_eq_one.mp one
    have eqx := Finset.mem_singleton.mp (ey ▸ Finset.mem_sdiff.mpr ⟨xi,outside i⟩)
    have inside : e.erase (x i) ⊆ U := by
      intro u hu; by_contra no
      have uy := Finset.mem_singleton.mp (ey ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hu).2,no⟩)
      exact (Finset.mem_erase.mp hu).1 (uy.trans eqx.symm)
    obtain ⟨f,_,img⟩ := Finset.subset_image_iff.mp inside
    have cone : insert (x i) (f.image g) = e := by rw [img,Finset.insert_erase xi]
    apply mem_sheetCones.mpr; refine ⟨i,f,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,?_⟩,?_⟩,cone⟩
    · rw [← Finset.card_image_of_injective f g.injective,img,Finset.card_erase_of_mem xi,
        (Finset.mem_powersetCard.mp shape).2]; omega
    · rw [← cone,count] at level; omega
  · intro he; obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp he
    obtain ⟨shape,level⟩ := Finset.mem_filter.mp hf
    have fresh : x i ∉ f.image g := fun h ↦ outside i (proj f h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,?_⟩,?_⟩,?_,⟨i,Finset.mem_insert_self ..⟩⟩
    · rw [Finset.card_insert_of_notMem fresh,Finset.card_image_of_injective _ g.injective,
        (Finset.mem_powersetCard.mp shape).2]
    · rw [count]; omega
    · change (insert (x i) (f.image g) \ U).card = 1
      rw [outside_cone _ _ _ (outside _) fresh,Finset.sdiff_eq_empty_iff_subset.mpr (proj f)]; rfl

/-- **Unique label and base face of a physical cone.** If tags are distinct and exterior
to the image of the inner embedding $g$, then $\{x_i\}\cup g(f)=\{x_j\}\cup g(h)$
forces $i=j$ and $f=h$, including when either face is empty.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: links; unique physical
cone coordinates)][glockJoosKuhnOsthus2020]. -/
public theorem equal_cone_coordinates {V W I : Type*} [Fintype V] [DecidableEq W]
    (g : V ↪ W) (x : I ↪ W) (outside : ∀ i, x i ∉ Finset.univ.image g)
    {i j : I} {f h : Finset V} (eq : insert (x i) (f.image g) = insert (x j) (h.image g)) :
    i = j ∧ f = h := by
  have fresh (a) (b : Finset V) : x a ∉ b.image g := fun hit ↦ outside a
    (Finset.image_mono g (Finset.subset_univ b) hit)
  have same := (Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self (x i) (f.image g))).resolve_right
    (fresh i h)
  have ij := x.injective same; subst j
  have trim := congrArg (fun z : Finset W ↦ z.erase (x i)) eq
  rw [Finset.erase_insert (fresh i f),Finset.erase_insert (fresh i h)] at trim
  exact ⟨rfl,Finset.image_injective g.injective trim⟩

end MathlibExt.Combinatorics.UniversalCycles
