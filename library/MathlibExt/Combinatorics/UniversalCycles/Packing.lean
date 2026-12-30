/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DoubleCycle
public import MathlibExt.Combinatorics.UniversalCycles.Grid

/-!
# Combining exact partitions of transversal grids
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Edge set of an embedded tight double cycle.** For an injection $f$ from $2k$ cyclically
ordered positions into a vertex set, take the images of all length-$k$ cyclic windows.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight
cycles)][glockJoosKuhnOsthus2020]. -/
@[expose] public def cycleCopy {V : Type*} [DecidableEq V] {k : ℕ} (f : Fin (2 * k) ↪ V) :=
  (tightDoubleCycle k).image (Finset.image f)

/-- **Partition into tight double cycles.** A finite edge family $H$ has such a partition
if a finite collection of injective cycles of length $2k$ has pairwise disjoint edge sets
with union $H$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight-cycle
decompositions)][glockJoosKuhnOsthus2020]. -/
@[expose] public def HasCyclePartition {V : Type*} [DecidableEq V] (k : ℕ)
    (H : Finset (Finset V)) : Prop :=
  ∃ C : Finset (Fin (2 * k) ↪ V), (↑C : Set (Fin (2 * k) ↪ V)).PairwiseDisjoint cycleCopy ∧
    C.biUnion cycleCopy = H

private theorem in_copy {V : Type*} [DecidableEq V] {k : ℕ} {f : Fin (2 * k) ↪ V} {s : Finset V} :
    s ∈ cycleCopy f ↔ ∃ i : Fin (2 * k), (Finset.univ.image fun j : Fin k ↦ f
      ⟨(i.val + j.val) % (2 * k), Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) = s := by
  simp [cycleCopy, tightDoubleCycle, Finset.image_image, Function.comp_def]

/-- **Combining disjoint cycle partitions.** A finite union of pairwise disjoint edge
families, each partitionable into tight cycles of length $2k$, is partitionable into such
cycles.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: cycle
decompositions)][glockJoosKuhnOsthus2020]. -/
public theorem cycle_partition_union {V I : Type*} [DecidableEq V] {k : ℕ}
    (A : Finset I) (H : I → Finset (Finset V)) (hd : (↑A : Set _).PairwiseDisjoint H)
    (h : ∀ i ∈ A, HasCyclePartition k (H i)) : HasCyclePartition k (A.biUnion H) := by
  classical
  have choosePart (i : ↥A) : ∃ C : Finset (Fin (2 * k) ↪ V),
      (↑C : Set (Fin (2 * k) ↪ V)).PairwiseDisjoint cycleCopy ∧ C.biUnion cycleCopy = H i :=
    h i i.property
  choose C hC hH using choosePart
  let F := Finset.univ.biUnion C
  have subset (i : ↥A) (f : Fin (2 * k) ↪ V) (hf : f ∈ C i) : cycleCopy f ⊆ H i :=
    fun s hs ↦ hH i ▸ Finset.mem_biUnion.mpr ⟨f, hf, hs⟩
  refine ⟨F, ?_, ?_⟩
  · intro f hf g hg hfg
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hg
    by_cases he : i = j
    · subst j
      exact hC i hi hj hfg
    · exact (hd i.property j.property (fun h ↦ he (Subtype.ext h))).mono
        (subset i f hi) (subset j g hj)
  · ext s
    constructor
    · rintro hs
      obtain ⟨f, hf, hsf⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_biUnion.mpr ⟨i.val, i.property, subset i f hi hsf⟩
    · rintro hs
      obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
      let j : ↥A := ⟨i, hi⟩
      obtain ⟨f, hf, hsf⟩ := Finset.mem_biUnion.mp ((hH j).symm ▸ hsi)
      exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hf⟩, hsf⟩

/-- **Joining two disjoint cycle partitions.** If disjoint edge families $A,B$ each
partition into tight cycles of length $2k$, then so does $A\cup B$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: cycle
decompositions)][glockJoosKuhnOsthus2020]. -/
public theorem cycle_partition_pair {V : Type*} [DecidableEq V] {k : ℕ} {A B : Finset (Finset V)}
    (ha : HasCyclePartition k A) (hb : HasCyclePartition k B) (hd : Disjoint A B) :
    HasCyclePartition k (A ∪ B) := by
  let F (i : Bool) := if i then B else A
  have h := cycle_partition_union (k := k) (Finset.univ : Finset Bool) F (by
    intro i _ j _ hne
    change Disjoint (F i) (F j)
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hne rfl).elim) (fun i _ ↦ by cases i <;> assumption)
  have hu : Finset.univ.biUnion F = A ∪ B := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ by cases i <;> first | exact Or.inl hi | exact Or.inr hi,
      fun h ↦ h.elim (fun ha ↦ ⟨false, ha⟩) (fun hb ↦ ⟨true, hb⟩)⟩
  exact hu ▸ h

/-- **Coordinate chart for a transversal grid.** Choose $k$ colors of a finite vertex
coloring. If their fibers all have the cardinality of a finite label set $L$, the pairs
of a position and a label embed into the vertex set, and the label functions enumerate
the transversal edges bijectively. No sizes are required of unselected colors.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: decompositions;
multipartite coordinate chart)][glockJoosKuhnOsthus2020]. -/
public theorem color_grid_chart {V J L : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]
    [Fintype L] {k : ℕ} (c : V → J) (A : Finset J) (hA : A.card = k)
    (hcard : ∀ j ∈ A, (Finset.univ.filter (c · = j)).card = Fintype.card L) :
    ∃ e : (Fin k × L) ↪ V, let row := fun x : Fin k → L ↦ Finset.univ.image fun j ↦ e (j, x j)
    Function.Injective row ∧ Finset.univ.image row =
      (Finset.univ.powersetCard k).filter fun s ↦ s.image c = A := by
  classical
  let idx : Fin k ≃ ↥A := Fintype.equivOfCardEq (by simpa using hA.symm)
  let fib (j : Fin k) := Finset.univ.filter fun v ↦ c v = (idx j).val
  let label (j : Fin k) : L ≃ ↥(fib j) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, show (fib j).card  = Fintype.card L from hcard _ (idx j).property])
  let lift (z : Fin k × L) : V := (label z.1 z.2).val
  have col (z : Fin k × L) : c (lift z) = (idx z.1).val :=
    (Finset.mem_filter.mp (label z.1 z.2).property).2
  have linj : Function.Injective lift := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hij : i = j := idx.injective (Subtype.ext
      ((col (i,x)).symm.trans ((congrArg c he).trans (col (j,y)))))
    subst j
    exact Prod.ext rfl ((label i).injective (Subtype.ext he))
  let row (x : Fin k → L) := Finset.univ.image fun j ↦ lift (j, x j)
  have row_inj : Function.Injective row := by
    intro x y h
    funext j
    have hx : lift (j, x j) ∈ row x := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hy : lift (j, x j) ∈ row y := h ▸ hx
    obtain ⟨l, _, he⟩ := Finset.mem_image.mp hy
    have eq := linj he
    have hj : l = j := congrArg Prod.fst eq
    subst l
    exact (congrArg Prod.snd eq).symm
  refine ⟨⟨lift, linj⟩, row_inj, ?_⟩
  change Finset.univ.image row = _
  ext s
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      dsimp only [row]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst (linj h))]
      simp
    · ext y
      simp only [row, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
        Function.comp_apply, col]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (idx j).property, fun hy ↦
        ⟨idx.symm ⟨y, hy⟩, congrArg Subtype.val (idx.apply_symm_apply _)⟩⟩
  · intro hs
    obtain ⟨_, hcolors⟩ := Finset.mem_filter.mp hs
    have pick (j : Fin k) : ∃ v ∈ s, c v = (idx j).val :=
      Finset.mem_image.mp (hcolors.symm ▸ (idx j).property)
    choose v hv hc using pick
    let x (j : Fin k) := (label j).symm ⟨v j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc j⟩⟩
    have rep (j : Fin k) : lift (j, x j) = v j :=
      congrArg Subtype.val ((label j).apply_symm_apply _)
    have sub : row x ⊆ s := by
      intro t ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact (rep j).symm ▸ hv j
    have heq : row x = s := Finset.eq_of_subset_of_card_le sub (by
      dsimp only [row]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst (linj h)),
        Finset.card_univ, Fintype.card_fin,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2])
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, heq⟩

/-- **Partition of one transversal grid.** Suppose $A$ consists of $k>0$ colors in a finite
vertex coloring. Each color in $A$ has exactly $2k$ vertices. The $k$-sets whose color set
is $A$ have an exact partition into tight cycles of length $2k$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; transversal
tile)][glockJoosKuhnOsthus2020]. -/
public theorem partition_color_grid {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]
    {k : ℕ} [NeZero k] (c : V → J) (A : Finset J) (hA : A.card = k)
    (hcard : ∀ j ∈ A, (Finset.univ.filter fun v ↦ c v = j).card = 2 * k) :
    HasCyclePartition k ((Finset.univ.powersetCard k).filter fun s ↦ s.image c = A) := by
  classical
  let L := Fin 2 × Fin k
  obtain ⟨lift, inj, chart⟩ := color_grid_chart (L := L) c A hA
    (fun j hj ↦ by simpa [L] using hcard j hj)
  let row (u : Fin k → L) := Finset.univ.image fun j ↦ lift (j, u j)
  have row_inj : Function.Injective row := inj
  obtain ⟨B, w, E, hwin⟩ := transversal_grid_decomposition k
  let w' (b : ↥B) := (w b).trans lift
  have win (b : ↥B) (i : Fin (2 * k)) : (Finset.univ.image fun j : Fin k ↦ w' b
      ⟨(i.val + j.val) % (2 * k), Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) =
      row (E (b, i)) := by
    change (Finset.univ.image fun j : Fin k ↦ lift (w b ⟨(i.val + j.val) % (2 * k), _⟩)) = _
    simpa only [Finset.image_image, Function.comp_def, row] using
      congrArg (Finset.image lift) (hwin b i)
  let F := Finset.univ.image w'
  refine ⟨F, ?_, ?_⟩
  · intro f hf g hg hfg
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨i, hi⟩ := in_copy.mp hs
    obtain ⟨j, hj⟩ := in_copy.mp ht
    have e := E.injective (row_inj ((win b i).symm.trans (hi.trans (hj.symm.trans (win a j)))))
    exact hfg (congrArg w' (congrArg Prod.fst e))
  · rw [← chart]
    change F.biUnion cycleCopy = Finset.univ.image row
    ext s
    constructor
    · intro hs
      obtain ⟨f, hf, hsf⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨i, hi⟩ := in_copy.mp hsf
      exact Finset.mem_image.mpr ⟨E (b, i), Finset.mem_univ _, (win b i).symm.trans hi⟩
    · intro hs
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨⟨b, i⟩, hu⟩ := E.surjective u
      exact Finset.mem_biUnion.mpr ⟨w' b, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        in_copy.mpr ⟨i, (win b i).trans (congrArg row hu)⟩⟩

/-- **Relabeling a cycle partition.** Under an injective relabeling of the vertices, the
image of an edge family partitionable into tight cycles of length $2k$ is again partitionable
into such cycles.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight-cycle
decompositions)][glockJoosKuhnOsthus2020]. -/
public theorem cycle_partition_image {V W : Type*} [DecidableEq V] [DecidableEq W] {k : ℕ}
    {H : Finset (Finset V)} (h : HasCyclePartition k H) (e : V ↪ W) :
    HasCyclePartition k (H.image (Finset.image e)) := by
  classical
  obtain ⟨C, dj, cov⟩ := h
  let push (f : Fin (2 * k) ↪ V) := f.trans e
  have eq (f : Fin (2 * k) ↪ V) : cycleCopy (push f) = (cycleCopy f).image (Finset.image e) := by
    dsimp only [cycleCopy]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _
    change a.image (f.trans e) = (a.image f).image e
    rw [Finset.image_image]
    rfl
  refine ⟨C.image push, ?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
    change Disjoint (cycleCopy (push f)) (cycleCopy (push g))
    rw [eq, eq]
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hb
    have hts := Finset.image_injective e.injective he
    exact Finset.disjoint_left.mp (dj hf hg (fun h ↦ hne (congrArg push h))) hs (hts ▸ ht)
  · rw [Finset.image_biUnion, ← cov, Finset.biUnion_image]
    exact Finset.biUnion_congr rfl (fun f _ ↦ eq f)

end MathlibExt.Combinatorics.UniversalCycles
