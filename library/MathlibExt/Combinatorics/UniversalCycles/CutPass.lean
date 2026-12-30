/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LiveTopSlice

/-!
# A composable exact pass at a fixed cut
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Recorded expenditure of a cut pass.** At link rank $r$, take the union of the tagged paired
bulks and all recorded forward fans. Opposite fans are not added separately. This definition
alone does not make an opposite fan disjoint from that union or guarantee its future
availability.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; recording the
forward expenditure)][glockJoosKuhnOsthus2020]. -/
@[expose] public def cutUsed {V W I : Type*} [Fintype I] [DecidableEq W] (r : ℕ) (g : V ↪ W)
    (x : I → W) (B : I → Finset (Finset V)) (R : Finset (CutRow r I W)) :=
  sheetCones g x B ∪ R.biUnion (cutFan r x)

/-- **A protected pass with retained words.** Given a physical host $G$ and allowed
residual region $K$, all paired bulk faces use a letter outside the child; all ordinary
rows satisfy the forward and opposite bounds $D$ and the pool protection invariant.
The two expenditures are disjoint and live in $G$, and only edges in $K$ may remain.
The alphabet of the inner block is allowed to differ from that of the physical tags.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: layer descent; word-retaining pass invariant)][glockKuhnLoOsthus2023]. -/
@[expose] public def TaggedCutPass {V W I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    [DecidableEq W] (r D : ℕ) (g : V ↪ W) (x : I → W) (S : Finset V) (Y : Finset W)
    (G K : Finset (Finset W)) (B : I → Finset (Finset V)) (R : Finset (CutRow r I W)) : Prop :=
  (∀ i, HasPairedPathPartition r (B i) ∧ ∀ f ∈ B i, f.card = r ∧ ¬f ⊆ S) ∧
    ControlledCutRows r D (Finset.univ.image g) (S.image g) Y x R ∧
    Disjoint (sheetCones g x B) (R.biUnion (cutFan r x)) ∧ cutUsed r g x B R ⊆ G ∧
    G \ cutUsed r g x B R ⊆ K

/-- **Joining passes on the actual residual.** At rank $r>0$, run a pass with cap $d$ on $G$ and
one with cap $t$ on exactly $G$ minus the first expenditure. Both use the same chart, tag map,
child and vertex pool $Y$. For any $D\ge d+t$ the sheetwise unions of their bulks and the union
of their rows form a pass on $G$ with cap $D$ and the second residual constraint. The two
expenditures are disjoint because the second uses the residual host.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: layer descent; composition of protected passes)][glockKuhnLoOsthus2023]. -/
public theorem join_cut_passes {V W I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    [DecidableEq W] [DecidableEq I] {r d t D : ℕ} (hr : 0 < r) (total : d + t ≤ D)
    {g : V ↪ W} {x : I → W} {S : Finset V} {Y : Finset W} {G K L : Finset (Finset W)}
    {A B : I → Finset (Finset V)} {R T : Finset (CutRow r I W)}
    (one : TaggedCutPass r d g x S Y G K A R)
    (two : TaggedCutPass r t g x S Y (G \ cutUsed r g x A R) L B T) :
    TaggedCutPass r D g x S Y G L (fun i ↦ A i ∪ B i) (R ∪ T) := by
  classical
  let U := cutUsed r g x A R; let V' := cutUsed r g x B T
  have fresh : Disjoint U V' := Finset.disjoint_left.mpr fun _ he hh ↦
    (Finset.mem_sdiff.mp (two.2.2.2.1 hh)).2 he
  have leftA : sheetCones g x A ⊆ U := Finset.subset_union_left
  have leftB : sheetCones g x B ⊆ V' := Finset.subset_union_left
  have rightA : R.biUnion (cutFan r x) ⊆ U := Finset.subset_union_right
  have rightB : T.biUnion (cutFan r x) ⊆ V' := Finset.subset_union_right
  have sep (i) : Disjoint (A i) (B i) := Finset.disjoint_left.mpr fun f ha hb ↦
    Finset.disjoint_left.mp (fresh.mono leftA leftB) (mem_sheetCones.mpr ⟨i,f,ha,rfl⟩)
      (mem_sheetCones.mpr ⟨i,f,hb,rfl⟩)
  have eq : cutUsed r g x (fun i ↦ A i ∪ B i) (R ∪ T) = U ∪ V' := by
    rw [cutUsed,sheet_cones_union,Finset.union_biUnion]; ext
    simp only [U,V',cutUsed,Finset.mem_union]; tauto
  let nz : NeZero r := ⟨hr.ne'⟩
  refine ⟨fun i ↦ ⟨(paired_path_grid_rule Unit r).2.1 _ _ (sep i) (one.1 i).1 (two.1 i).1,
    fun f hf ↦ (Finset.mem_union.mp hf).elim ((one.1 i).2 f) ((two.1 i).2 f)⟩,
    join_controlled_rows one.2.1 two.2.1 (fresh.mono rightA rightB) total,?_,?_,?_⟩
  · rw [sheet_cones_union,Finset.union_biUnion]; exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨one.2.2.1,fresh.mono leftA rightB⟩,
        Finset.disjoint_union_right.mpr ⟨(fresh.mono rightA leftB).symm,two.2.2.1⟩⟩
  · rw [eq]; exact Finset.union_subset one.2.2.2.1 (two.2.2.2.1.trans Finset.sdiff_subset)
  · rw [eq]; intro e he; obtain ⟨eg,no⟩ := Finset.mem_sdiff.mp he
    exact two.2.2.2.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨eg,fun hit ↦ no
      (Finset.mem_union_left _ hit)⟩,fun hit ↦ no (Finset.mem_union_right _ hit)⟩)

end MathlibExt.Combinatorics.UniversalCycles
