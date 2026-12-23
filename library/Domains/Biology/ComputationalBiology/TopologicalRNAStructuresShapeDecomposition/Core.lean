/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Pruning
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Contraction
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Algebra
public import Mathlib.Data.Fintype.Card

/-!
# RNA shape decomposition: core

Number the retained positions in order, recover every block width, and renumber the secondary
intervals. Pruning and contraction preserve the genus.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

/-! ### The canonical projection from a partial chord diagram to a shape -/

open MetaMathlibExt Finset
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition
noncomputable section
variable {n : ℕ}

/-- Restrict the pairing to the invariant set of retained vertices. -/
def keptMate (s : PartialChordDiagram n) : Equiv.Perm ↥(Pruning.coreSet s) :=
  s.1.subtypePerm fun i => by simp [Pruning.keep_partner]

/-- Delete the secondary intervals, in the original linear order. -/
def pruned (s : PartialChordDiagram n) : PartialChordDiagram (Pruning.coreSet s).card :=
  let e := (Pruning.coreSet s).orderIsoOfFin rfl
  ⟨e.symm.toEquiv.permCongr (keptMate s), by
    ext1 j
    apply e.injective
    apply Subtype.ext
    change ((e (e.symm ((keptMate s) (e (e.symm ((keptMate s) (e j)))))))).val = _
    simp only [OrderIso.apply_symm_apply]
    exact DFunLike.congr_fun s.2 (e j).val⟩

/-- Each chord still has a vertex in its interior after secondary intervals are deleted. -/
lemma pruned_no_leaf (s : PartialChordDiagram n) : Runs.NoLeaf (pruned s) := by
  let e := (Pruning.coreSet s).orderIsoOfFin rfl
  intro i
  obtain ⟨j, hj, hk⟩ := Pruning.interior_of_keep (Pruning.mem_core.mp (e i).property)
  let b : ↥(Pruning.coreSet s) := ⟨j, Pruning.mem_core.mpr hk⟩
  refine ⟨e.symm b, ?_⟩
  change i < e.symm b ∧ e.symm b < e.symm (keptMate s (e i)) ∨
    e.symm (keptMate s (e i)) < e.symm b ∧ e.symm b < i
  simp only [OrderIso.lt_symm_apply, OrderIso.symm_apply_lt, OrderIso.apply_symm_apply]
  change Pruning.btw (e i).val (s.1 (e i).val) j
  exact hj

/-- The quotient diagram prior to reindexing by twice its number of arcs. -/
def projected (s : PartialChordDiagram n) := Runs.collapse (pruned s)

private lemma shape_of_properties {k m : ℕ} (s : PartialChordDiagram k) (hn : k = 2 * m)
    (h₁ : ∀ i, s.1 i ≠ i) (h₂ : HasMinArcLength 2 s)
    (h₃ : ∀ i, i < s.1 i → ¬ IsArcAt s (i + 1) (s.1 i - 1)) : IsShape (hn ▸ s) := by
  subst k
  exact ⟨fun i => ⟨h₁ i, DFunLike.congr_fun s.2 i⟩, h₂, h₃⟩

/-- After reindexing by the number of arcs the quotient meets all three shape conditions. -/
lemma projected_shape {s : PartialChordDiagram n} {m : ℕ}
    (hn : (Runs.reps (pruned s)).card = 2 * m) :
    IsShape (hn ▸ projected s : PartialChordDiagram (2 * m)) :=
  shape_of_properties _ hn (Runs.collapse_no_fixed (pruned_no_leaf s))
    (Runs.collapse_no_short (pruned_no_leaf s)) (Runs.collapse_no_stack (pruned s))

/-- Every vertex of the quotient is paired, hence its size is twice its arc count. -/
lemma projected_size (s : PartialChordDiagram n) : (Runs.reps (pruned s)).card = 2 * (projected
    s).arcCount := by
  have h := GenusZero.two_mul_arcCount (projected s)
  simpa [projected, Runs.collapse_no_fixed (pruned_no_leaf s)] using h.symm

/-- The actual shape produced by pruning secondary intervals and collapsing the remaining runs. -/
def shapeProjection (s : PartialChordDiagram n) :
    Σ m, {σ : PartialChordDiagram (2 * m) // IsShape σ} :=
  ⟨(projected s).arcCount, (projected_size s) ▸ projected s, projected_shape (projected_size s)⟩

/-- Deleting the secondary intervals preserves the genus. -/
lemma pruned_genus (s : PartialChordDiagram n) : (pruned s).genus = s.genus := by
  let C := Pruning.coreSet s
  let e := C.orderIsoOfFin rfl
  let f := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ C))
  rw [Erasing.genus_mask_core s]
  symm
  apply GenusZero.genus_eq_of_orderEmbedding f
  · intro i
    change (if (e i).val ∈ C then s.val (e i).val else (e i).val) = (e (e.symm ((keptMate s) (e
      i)))).val
    rw [ite_eq_left (e i).property, OrderIso.apply_symm_apply]
    rfl
  · intro j hj
    have hn : j ∉ C := fun h => hj ⟨e.symm ⟨j, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨j, h⟩)⟩
    exact ite_eq_right hn

/-- Collapsing all parallel runs of a pruned diagram preserves the genus. -/
lemma collapse_genus (s : PartialChordDiagram n) (hd : Runs.NoLeaf s) : (Runs.collapse s).genus =
    s.genus := by
  classical
  let e := Runs.anchorEmb s
  let K := univ.image e
  have hmem (j : Fin n) : j ∈ K ↔ j ∈ Set.range e := by simp [K, Set.mem_range]
  have hs : ∀ j, j ∈ K ↔ s.val j ∈ K := by
    intro j
    rw [hmem, hmem]
    have hmap : ∀ x ∈ Set.range e, s.val x ∈ Set.range e := by
      rintro _ ⟨i, rfl⟩
      exact ⟨(Runs.collapse s).val i, (Runs.anchor_partner hd i).symm⟩
    refine ⟨hmap j, fun h => ?_⟩
    have hh := hmap (s.val j) h
    rwa [show s.val (s.val j) = j from DFunLike.congr_fun s.2 j] at hh
  have hpar : Erasing.ParallelExtras s K := fun a ha => Runs.next_parallel hd a (mt (hmem a).mpr ha)
  rw [Erasing.genus_mask_parallel s K hs hpar]
  symm
  apply GenusZero.genus_eq_of_orderEmbedding e
  · intro i
    change (if e i ∈ K then s.val (e i) else e i) = _
    rw [ite_eq_left ((hmem _).mpr ⟨_, rfl⟩)]
    exact Runs.anchor_partner hd i
  · intro j hj
    exact ite_eq_right (mt (hmem j).mp hj)

/-- Pruning and stack contraction preserve genus, including on an empty backbone. -/
theorem projected_genus (s : PartialChordDiagram n) : (projected s).genus = s.genus :=
  (collapse_genus _ (pruned_no_leaf s)).trans (pruned_genus s)

private theorem genus_cast {k m : ℕ} (d : PartialChordDiagram k) (h : k = m) :
    ((h ▸ d : PartialChordDiagram m)).genus = d.genus := by subst m; rfl

/-- The shape itself, not just the reindexed intermediate diagram, has the input genus. -/
theorem shapeProjection_genus (s : PartialChordDiagram n) : (shapeProjection s).2.val.genus =
    s.genus :=
  (genus_cast (projected s) (projected_size s)).trans (projected_genus s)

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition

/-! ### Secondary diagrams extracted from the gaps of a pruned backbone -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Gaps
open MetaMathlibExt Pruning Finset
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
variable {n m : ℕ}

/-- The vertices of one secondary interval in their physical positions. -/
noncomputable def positions (s : PartialChordDiagram n) (p : ℕ) := univ.filter (fun i =>
    tag (coreSet s) i = some p)

private lemma mem_pos {s : PartialChordDiagram n} {p : ℕ} {i : Fin n} :
    i ∈ positions s p ↔ tag (coreSet s) i = some p := by simp [positions]

/-- The increasing inclusion of the locally numbered interval vertices in the whole backbone. -/
noncomputable def emb (s : PartialChordDiagram n) (p : ℕ) := (positions s p).orderEmbOfFin rfl

private lemma emb_tag (s : PartialChordDiagram n) (p : ℕ) (i : Fin (positions s p).card) :
    tag (coreSet s) (emb s p i) = some p := mem_pos.mp (((positions s p).orderIsoOfFin rfl
      i).property)

private lemma in_image {s : PartialChordDiagram n} {p : ℕ} {i : Fin n} (h : tag (coreSet s) i =
    some p) :
    ∃ j, emb s p j = i := by
  let u := (positions s p).orderIsoOfFin rfl
  exact ⟨u.symm ⟨i, mem_pos.mpr h⟩, congrArg Subtype.val (u.apply_symm_apply ⟨i, mem_pos.mpr h⟩)⟩

/-- Restrict the original pairing to the vertices of one gap. -/
def restricted (s : PartialChordDiagram n) (p : ℕ) : Equiv.Perm ↥(positions s p) :=
  s.val.subtypePerm (fun i => by simp only [mem_pos, tag_partner])

/-- Restrict the physical involution and renumber the gap in increasing order starting at zero. -/
noncomputable def diagram (s : PartialChordDiagram n) (p : ℕ) : PartialChordDiagram (positions s
    p).card :=
  let e := (positions s p).orderIsoOfFin rfl
  ⟨e.symm.toEquiv.permCongr (restricted s p), by
    ext1 i
    apply e.injective
    apply Subtype.ext
    change (e (e.symm ((restricted s p) (e (e.symm ((restricted s p) (e i))))))).val = _
    simp only [OrderIso.apply_symm_apply]
    exact DFunLike.congr_fun s.2 (e i).val⟩

private lemma mate_emb (s : PartialChordDiagram n) (p : ℕ) (i : Fin (positions s p).card) :
    s.val (emb s p i) = emb s p ((diagram s p).val i) := by
  let e := (positions s p).orderIsoOfFin rfl
  change s.val (e i).val = (e (e.symm ((restricted s p) (e i)))).val
  rw [OrderIso.apply_symm_apply]
  rfl

private lemma map_btw (e : Fin m ↪o Fin n) {a b t : Fin m} : btw (e a) (e b) (e t) ↔ btw a b t := by
  simp only [btw, e.lt_iff_lt]

/-- Every extracted interval has genus zero. -/
theorem genus_gap (s : PartialChordDiagram n) (p : ℕ) : (diagram s p).genus = 0 := by
  apply Erasing.genus_zero_of_noncrossing
  intro i hi
  have hnot : ¬ keep s (emb s p i) := by
    intro h
    have hm := emb_tag s p i
    simp [tag, h] at hm
  apply hnot
  apply Or.inl
  obtain ⟨j, hj, hm⟩ := hi
  use emb s p j
  rw [mate_emb, mate_emb, map_btw, map_btw]
  exact ⟨hj, hm⟩

private lemma emb_step (s : PartialChordDiagram n) (p : ℕ) {i j : Fin (positions s p).card}
    (h : (i : ℕ) + 1 = j) : (emb s p i : ℕ) + 1 = emb s p j := by
  let e := emb s p
  have hlt := e.strictMono (by omega : i < j)
  change (e i : ℕ) + 1 = e j
  by_contra he
  let v : Fin n := ⟨e i + 1, by have h₁ := (e j).isLt; omega⟩
  have hv : (v : ℕ) = e i + 1 := rfl
  have hv₁ : e i < v := by omega
  have hv₂ : v < e j := by omega
  obtain ⟨k, hk⟩ := in_image (tag_between (emb_tag s p i) (emb_tag s p j) (Or.inl ⟨hv₁, hv₂⟩))
  change e k = v at hk
  rw [← hk] at hv₁ hv₂
  have h₁ := e.lt_iff_lt.mp hv₁
  have h₂ := e.lt_iff_lt.mp hv₂
  omega

/-- Numbering a secondary interval differs from the global numbering by a translation. -/
theorem affine (s : PartialChordDiagram n) (p : ℕ) :
    ∃ o : ℕ, ∀ i : Fin (positions s p).card, (emb s p i : ℕ) = o + i := by
  by_cases hp : (positions s p).card = 0
  · exact ⟨0, fun i => by have h := i.isLt; omega⟩
  let z : Fin (positions s p).card := ⟨0, by omega⟩
  use emb s p z
  intro i
  induction h : i.val generalizing i with
  | zero => rw [show i = z from Fin.ext h]; simp [z]
  | succ k ih =>
    let j : Fin (positions s p).card := ⟨k, by have hh := i.isLt; omega⟩
    have hj : (j : ℕ) = k := rfl
    have hstep := emb_step s p (by omega : (j : ℕ) + 1 = i)
    have hprev := ih j hj
    omega

private lemma arc_fin {s : PartialChordDiagram n} {a b : Fin n} :
    IsArcAt s a b ↔ a < b ∧ s.1 a = b := by
  constructor
  · rintro ⟨_, _, h, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨a.isLt, b.isLt, h, h'⟩

private lemma no_outer (s : PartialChordDiagram n) (p : ℕ) (i : Fin (positions s p).card)
    (hi : i < (diagram s p).1 i)
    (hn : ¬ (1 ≤ (i : ℕ) ∧ IsArcAt (diagram s p) (i - 1) ((diagram s p).1 i + 1))) :
    ¬ (1 ≤ (emb s p i : ℕ) ∧ IsArcAt s (emb s p i - 1) (s.1 (emb s p i) + 1)) := by
  let e := emb s p
  let d := diagram s p
  obtain ⟨o, ho⟩ := affine s p
  change ∀ x, (e x : ℕ) = o + x at ho
  change ¬ (_ ∧ IsArcAt s (e i - 1) (s.1 (e i) + 1))
  rw [mate_emb s p i]
  rintro ⟨h1, ha, hb, hab, hs⟩
  let a : Fin n := ⟨e i - 1, ha⟩
  let b : Fin n := ⟨e (d.1 i) + 1, hb⟩
  have hav : (a : ℕ) = (e i : ℕ) - 1 := rfl
  have hbv : (b : ℕ) = (e (d.1 i) : ℕ) + 1 := rfl
  have hs' : s.1 a = b := hs
  change 1 ≤ (e i : ℕ) at h1
  change i < d.1 i at hi
  have hedi : s.val (e i) = e (d.val i) := mate_emb s p i
  have hpred : (a : ℕ) + 1 = e i := by omega
  have ht := tag_parallel hs' hedi hpred hbv.symm (e.strictMono hi)
  obtain ⟨j, hj⟩ := in_image (ht.trans (emb_tag s p i))
  change e j = a at hj
  have hj' : e (d.1 j) = b := by rw [← mate_emb s p j, hj, hs']
  have hL := congrArg Fin.val hj
  have hR := congrArg Fin.val hj'
  rw [ho] at hL hR
  have hi' := ho i
  have hb' := ho (d.1 i)
  apply hn
  refine ⟨by omega, ?_⟩
  change IsArcAt d (i - 1) ((d.1 i : ℕ) + 1)
  rw [← show (j : ℕ) = i - 1 by omega, ← show (d.1 j : ℕ) = (d.1 i : ℕ) + 1 by omega, arc_fin]
  exact ⟨by omega, rfl⟩

/-- Pruning an admissible structure produces admissible secondary intervals with the same bounds
on arc and stack length, even when the interval begins or ends at a backbone boundary. -/
theorem structure_gap {s : PartialChordDiagram n} {lam r : ℕ} (hs : IsStructure lam r s) (p : ℕ) :
    IsStructure lam r (diagram s p) := by
  let e := emb s p
  let d := diagram s p
  obtain ⟨o, ho⟩ := affine s p
  change ∀ x, (e x : ℕ) = o + x at ho
  have he (i) : s.1 (e i) = e (d.1 i) := mate_emb s p i
  constructor
  · intro i hi
    have hm := hs.1 (e i) (by rw [he]; exact e.strictMono hi)
    rw [he, ho, ho] at hm
    exact (show lam ≤ (d.1 i : ℕ) - i by omega)
  · intro i hi hn t ht
    have hh := hs.2 (e i) (by rw [he]; exact e.strictMono hi) (no_outer s p i hi hn) t ht
    rw [he] at hh
    rcases hh with ⟨ha, hb, hab, hpair⟩
    have hvi := ho i
    have hvs := ho (d.1 i)
    have hlen := (d.1 i).isLt
    have hlt : (i : ℕ) + t < (d.1 i : ℕ) - t := by omega
    let a : Fin (positions s p).card := ⟨i + t, by omega⟩
    let b : Fin (positions s p).card := ⟨(d.1 i : ℕ) - t, by omega⟩
    have hav : (a : ℕ) = i + t := rfl
    have hbv : (b : ℕ) = (d.1 i : ℕ) - t := rfl
    have hea : e a = ⟨(e i : ℕ) + t, ha⟩ := Fin.ext (by
      change (e a : ℕ) = (e i : ℕ) + t
      rw [ho, ho]
      omega)
    have heb : e b = ⟨(e (d.1 i) : ℕ) - t, hb⟩ := Fin.ext (by
      change (e b : ℕ) = (e (d.1 i) : ℕ) - t
      rw [ho, ho]
      omega)
    change IsArcAt d a b
    apply arc_fin.mpr
    refine ⟨hlt, e.injective ?_⟩
    rwa [← he, hea, heb]

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Gaps

/-! ### Recovering an ordered composition from its block map -/

open Finset
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Layout
variable {n k : ℕ}

/-- The number of positions belonging to a prescribed block. -/
def mult (f : Fin n → Fin k) (i : Fin k) := (univ.filter fun x => f x = i).card

private lemma sum_mult (f : Fin n → Fin k) : ∑ i, mult f i = n := by
  simpa [mult] using (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ) (f := f)
    (by intro i _; exact mem_univ _)).symm

/-- The nonempty fibers of a surjective monotone map, in order. -/
def ofMap (f : Fin n → Fin k) (hs : Function.Surjective f) : Composition n where
  blocks := List.ofFn (mult f)
  blocks_pos := by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨x, hx⟩ := hs i
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  blocks_sum := by simpa [List.sum_ofFn] using sum_mult f

/-- There is one composition block for each label of the surjective map. -/
lemma length_ofMap (f : Fin n → Fin k) (hs : Function.Surjective f) : (ofMap f hs).length = k :=
  List.length_ofFn

/-- The block at a label has the cardinality of its fiber. -/
lemma blocksFun_ofMap (f : Fin n → Fin k) (hs : Function.Surjective f) (j : Fin (ofMap f
    hs).length) :
    (ofMap f hs).blocksFun j = mult f (Fin.cast (length_ofMap f hs) j) := by
  exact List.get_ofFn ..

/-- A composition's block sizes are the multiplicities of its index map. -/
lemma mult_index (c : Composition n) (i : Fin c.length) : mult c.index i = c.blocksFun i := by
  unfold mult
  rw [← card_fin (c.blocksFun i)]
  apply card_bij (fun (x : Fin n) hx => Fin.cast (congrArg c.blocksFun (mem_filter.mp hx).2)
    (c.invEmbedding x))
  · simp
  · intro a ha b hb he
    have hh := congrArg Fin.val he
    have h₁ := c.sizeUpTo_index_le a
    have h₂ := c.sizeUpTo_index_le b
    simp only [Fin.val_cast, Composition.coe_invEmbedding, (mem_filter.mp ha).2,
      (mem_filter.mp hb).2] at hh
    rw [(mem_filter.mp ha).2] at h₁
    rw [(mem_filter.mp hb).2] at h₂
    exact Fin.ext (by omega)
  · intro j _
    exact ⟨c.embedding i j, mem_filter.mpr ⟨mem_univ _, c.index_embedding ..⟩,
      Fin.ext (c.invEmbedding_comp i j)⟩

/-- If the fiber sizes of two monotone maps agree, the maps agree pointwise. -/
theorem eq_of_mult {f g : Fin n → Fin k} (hf : Monotone f) (hg : Monotone g)
    (he : ∀ i, mult f i = mult g i) : f = g := by
  have H (u : Fin n → Fin k) (i : Fin k) : #(univ.filter fun a => u a ≤ i) = ∑ j ∈ Iic i,
    mult u j := by
    rw [card_eq_sum_card_fiberwise (f := u) (t := Iic i)]
    · apply sum_congr rfl
      intro j hj
      unfold mult
      congr 1
      ext a; simp only [mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨h ▸ mem_Iic.mp hj, h⟩⟩
    · intro a ha; exact mem_Iic.mpr (mem_filter.mp ha).2
  have aux (u v : Fin n → Fin k) (hu : Monotone u) (hv : Monotone v) (he' : ∀ i, mult u i = mult v
    i)
      (x : Fin n) (hx : u x < v x) : False := by
    have hsub : (univ.filter fun y => v y ≤ u x) ⊆ univ.filter fun y => u y ≤ u x := by
      intro y hy
      have h₁ := (mem_filter.mp hy).2
      by_cases h : y ≤ x
      · exact mem_filter.mpr ⟨mem_univ _, hu h⟩
      · exact False.elim (hx.not_ge ((hv (le_of_not_ge h)).trans h₁))
    have hc : (univ.filter fun y => v y ≤ u x) = univ.filter fun y => u y ≤ u x := by
      apply eq_of_subset_of_card_le hsub
      rw [H, H]; simp only [he', le_refl]
    have hm : x ∈ univ.filter (fun y => u y ≤ u x) := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    rw [← hc] at hm
    exact hx.not_ge (mem_filter.mp hm).2
  funext x
  exact le_antisymm (le_of_not_gt (aux g f hg hf (fun i => (he i).symm) x)) (le_of_not_gt (aux f g
    hf hg he x))

private lemma mult_cast {j : ℕ} (h : k = j) (f : Fin n → Fin k) (i : Fin k) :
    mult (fun x => Fin.cast h (f x)) (Fin.cast h i) = mult f i := by subst j; rfl

/-- The recovered composition assigns every physical position its original block label. -/
lemma index_ofMap (f : Fin n → Fin k) (hm : Monotone f) (hs : Function.Surjective f) (x : Fin n) :
    Fin.cast (length_ofMap f hs) ((ofMap f hs).index x) = f x := by
  let c := ofMap f hs
  let H := length_ofMap f hs
  apply congrFun (f := fun t => Fin.cast H (c.index t)) (g := f) _ x
  refine eq_of_mult (f := fun t => Fin.cast H (c.index t)) (fun _ _ hh => Stretch.index_mono c hh)
    hm ?_
  intro i
  obtain ⟨j, rfl⟩ := (finCongr H).surjective i
  change mult _ (Fin.cast H j) = _
  rw [mult_cast H, mult_index]
  exact blocksFun_ofMap ..

/-- The multiplicities completely determine the composition. -/
lemma composition_ext {c d : Composition n} (h : c.length = d.length)
    (hw : ∀ j, c.blocksFun j = d.blocksFun (Fin.cast h j)) : c = d := by
  ext1
  rw [← c.ofFn_blocksFun, ← d.ofFn_blocksFun]
  apply List.ext_getElem (by simpa only [List.length_ofFn] using h)
  intro i hi hj
  simp only [List.getElem_ofFn]
  exact hw _

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Layout

/-! ### Recovering the full expansion data from a pairing -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Recovery
open MetaMathlibExt Finset Runs Stretch Layout
noncomputable section
variable {n k : ℕ}

/-- Relabel a partial diagram by an equivalence of its vertices. -/
def relabel (e : Fin n ≃ Fin k) (s : PartialChordDiagram n) : PartialChordDiagram k :=
  ⟨e.permCongr s.val, by ext1 x; simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Equiv.Perm.one_apply]; rw [show s.val (s.val (e.symm x)) = e.symm x
      from DFunLike.congr_fun s.2 _]; simp⟩

/-- Number the maximal contiguous level runs in backbone order. -/
def number (s : PartialChordDiagram n) (i : Fin n) := blockIndex s (blk s i)

/-- Every block number occurs on the original backbone. -/
lemma number_surj (s : PartialChordDiagram n) : Function.Surjective (number s) := by
  intro i
  obtain ⟨q, rfl⟩ := (blockIndex s).surjective i
  induction q using Quotient.inductionOn with | h x => exact ⟨x, rfl⟩

private lemma number_mono (s : PartialChordDiagram n) : Monotone (number s) := by
  intro i j hij
  by_contra! H
  have h := index_lt_iff.mp H
  have hi : first s (blk s i) ≤ i ∧ i ≤ last s (blk s i) := block_interval.mp rfl
  have hj : first s (blk s j) ≤ j ∧ j ≤ last s (blk s j) := block_interval.mp rfl
  have hfirst : blk s (first s (blk s i)) = blk s i := mem_vertices.mp (min'_mem ..)
  have hne : blk s i ≠ blk s j := fun he => H.ne (congrArg (blockIndex s) he).symm
  exact hne (hfirst.symm.trans (block_interval.mpr ⟨h.le, by omega⟩))

/-- Conjugating a vertex by its partner gives equally many vertices in opposite blocks. -/
private lemma equal_mult (s : PartialChordDiagram n) (i : Fin (reps s).card) :
    mult (number s) i = mult (number s) ((collapse s).1 i) := by
  have hmap (x) : number s (s.1 x) = (collapse s).1 (number s x) := by
    change blockIndex s (blockMate s (blk s x)) = blockIndex s (blockMate s ((blockIndex s).symm
      (blockIndex s (blk s x))))
    rw [Equiv.symm_apply_apply]
  unfold mult
  apply card_nbij' s.val s.val _ _ (fun x _ => DFunLike.congr_fun s.2 x) (fun x _ =>
    DFunLike.congr_fun s.2 x)
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
    rw [hmap, hx]
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
    rw [hmap, hx]
    exact DFunLike.congr_fun (collapse s).2 _

/-- The composition recording all multiplicities, including those on the right of each arc. -/
def runComposition (s : PartialChordDiagram n) := ofMap (number s) (number_surj s)

/-- Identify the recovered composition indices with the canonical run indices. -/
def numEquiv (s : PartialChordDiagram n) := finCongr (length_ofMap (number s) (number_surj s))

/-- The quotient pairing on the actual block indices of the recovered composition. -/
def baseDiagram (s : PartialChordDiagram n) : PartialChordDiagram (runComposition s).length :=
  relabel (numEquiv s).symm (collapse s)

private lemma num_width (s : PartialChordDiagram n) (i : Fin (runComposition s).length) :
    (runComposition s).blocksFun i = mult (number s) (numEquiv s i) :=
  blocksFun_ofMap (number s) (number_surj s) i

/-- Opposite blocks of the recovered composition have the same size. -/
lemma widths (s : PartialChordDiagram n) (i : Fin (runComposition s).length) :
    (runComposition s).blocksFun i = (runComposition s).blocksFun ((baseDiagram s).1 i) := by
  have he : numEquiv s ((baseDiagram s).1 i) = (collapse s).1 (numEquiv s i) :=
    (numEquiv s).apply_symm_apply _
  rw [num_width, num_width, he]
  exact equal_mult s _

private lemma number_partner (s : PartialChordDiagram n) (x : Fin n) :
    number s (s.val x) = (collapse s).val (number s x) := by
  change blockIndex s (blockMate s (blk s x)) = blockIndex s (blockMate s ((blockIndex s).symm
    (blockIndex s (blk s x))))
  rw [Equiv.symm_apply_apply]

private lemma base_partner (s : PartialChordDiagram n) (x : Fin n) :
    (runComposition s).index (s.1 x) = (baseDiagram s).1 ((runComposition s).index x) := by
  let E := numEquiv s
  apply E.injective
  have H (y) : E ((runComposition s).index y) = number s y := index_ofMap _ (number_mono _) _ _
  change _ = E (E.symm ((collapse s).1 (E ((runComposition s).index x))))
  rw [Equiv.apply_symm_apply, H, H, number_partner]

/-- Pairing identifies a block with the order dual of its partner block. -/
def reversingIso (f : Fin n → Fin k) (s : PartialChordDiagram n) (t : PartialChordDiagram k)
    (hp : ∀ x, f (s.val x) = t.val (f x)) (hr : ∀ x y, f x = f y → (s.val x ≤ s.val y ↔ y ≤ x))
    (i : Fin k) : {x // f x = i} ≃o {x // f x = t.val i}ᵒᵈ where
  toFun x := ⟨s.val x.val, (hp _).trans (congrArg t.val x.property)⟩
  invFun y := ⟨s.val y.val, by rw [hp, y.property]; exact DFunLike.congr_fun t.2 _⟩
  left_inv x := Subtype.ext (DFunLike.congr_fun s.2 x.val)
  right_inv y := Subtype.ext (DFunLike.congr_fun s.2 y.val)
  map_rel_iff' := fun {x y} => hr y.val x.val (y.property.trans x.property.symm)

private lemma unique_reversing (f : Fin n → Fin k) (s z : PartialChordDiagram n) (t
    : PartialChordDiagram k)
    (hs : ∀ x, f (s.val x) = t.val (f x)) (hz : ∀ x, f (z.val x) = t.val (f x))
    (hr : ∀ x y, f x = f y → (s.val x ≤ s.val y ↔ y ≤ x))
    (hr' : ∀ x y, f x = f y → (z.val x ≤ z.val y ↔ y ≤ x)) : z = s := by
  apply Subtype.ext
  ext1 x
  have h := Subsingleton.elim (reversingIso f z t hz hr' (f x)) (reversingIso f s t hs hr (f x))
  exact congrArg (fun a : {a // f a = t.val (f x)}ᵒᵈ => a.val) (DFunLike.congr_fun h ⟨x, rfl⟩)

/-- Re-expanding the extracted blocks recovers the original vertex pairing. -/
theorem inflate_recovered (s : PartialChordDiagram n) :
    inflate (runComposition s) (baseDiagram s) (widths s) = s := by
  let c := runComposition s
  let d := baseDiagram s
  let z := inflate c d (widths s)
  have hz (x) : c.index (z.val x) = d.val (c.index x) := c.index_embedding ..
  have hzr (x y) (hy : c.index x = c.index y) : z.val x ≤ z.val y ↔ y ≤ x :=
    reverse_on_run (run_of_same_index hy)
  have hsr (x y) (hy : c.index x = c.index y) : s.val x ≤ s.val y ↔ y ≤ x := by
    have hidx (i) : numEquiv s (c.index i) = number s i := index_ofMap _ (number_mono s) _ i
    have he := congrArg (numEquiv s) hy
    rw [hidx, hidx] at he
    exact reverse_on_run (Quotient.exact ((blockIndex s).injective he))
  exact unique_reversing c.index s z d (base_partner s) hz hsr hzr

private lemma ordVal {m j : ℕ} (e : Fin m ≃ Fin j) (h : StrictMono e) (x : Fin m) : (e x : ℕ) = x
    := by
  have hm : m = j := by simpa using Fintype.card_congr e
  subst j
  let u := h.orderIsoOfSurjective e e.surjective
  exact congrArg Fin.val (DFunLike.congr_fun (Subsingleton.elim u (OrderIso.refl _)) x)

private lemma number_inflate (c : Composition n) (t : PartialChordDiagram c.length) (hc) (ht
    : NoBackstep t)
    (x : Fin n) : (number (inflate c t hc) x : ℕ) = c.index x := by
  let e := (blockIndex (inflate c t hc)).symm.trans (originalLabels c t hc ht)
  have h := ordVal e (numbered_mono ..) (number (inflate c t hc) x)
  have he : e (number (inflate c t hc) x) = c.index x := by
    simp only [e, number, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  rwa [he, eq_comm] at h

/-- If paired blocks have equal widths and `t` satisfies `NoBackstep` (successive vertices cannot
have successive partners in reverse order), the run lengths of the expansion recover `c`. -/
theorem composition_inflate (c : Composition n) (t : PartialChordDiagram c.length) (hc) (ht
    : NoBackstep t) :
    runComposition (inflate c t hc) = c := by
  let z := inflate c t hc
  obtain ⟨hsize, _⟩ := collapse_inflate c t hc ht
  let h := (length_ofMap (number z) (number_surj z)).trans hsize
  apply composition_ext h
  intro j
  rw [← mult_index c, blocksFun_ofMap (number z) (number_surj z) j]
  unfold mult
  congr 1
  apply filter_congr
  intro x _
  have hn := number_inflate c t hc ht x
  simp only [Fin.ext_iff, Fin.val_cast]
  exact ⟨fun h => hn ▸ h, fun h => hn ▸ h⟩

/-- No reversed adjacency remains after collapsing all runs. -/
lemma collapse_reduced (s : PartialChordDiagram n) : NoBackstep (collapse s) := by
  intro i j hij hback
  let e := blockIndex s
  have h₁ : Adj s (e.symm i) (e.symm j) := idx_adj (by simpa [e] using hij)
  apply not_adj_mates h₁
  apply idx_adj
  exact hback

/-- Relabeling by a size equality leaves the pairing heterogeneously equal. -/
lemma relabel_cast_heq {m l : ℕ} (h : m = l) (t : PartialChordDiagram l) :
    HEq (relabel (finCongr h).symm t) t := by
  subst l
  suffices relabel (Equiv.refl (Fin m)) t = t from heq_of_eq this
  apply Subtype.ext; exact Equiv.ext (fun _ => rfl)

/-- The absence of reversed adjacency is invariant under size transport. -/
lemma transfer_reduced {m l : ℕ} {t : PartialChordDiagram m} {t' : PartialChordDiagram l}
    (hl : m = l) (h : HEq t t') (ht : NoBackstep t) : NoBackstep t' := by
  subst l; obtain rfl := eq_of_heq h; exact ht

/-- All data recoverable after contracting the runs of a pairing. -/
structure BlockData (n : ℕ) where
  /-- Sizes of the consecutive blocks. -/
  c : Composition n
  /-- Pairing of the blocks. -/
  base : PartialChordDiagram c.length
  /-- Paired blocks have equal sizes. -/
  compat : ∀ i, c.blocksFun i = c.blocksFun (base.1 i)
  /-- Two adjacent blocks cannot merge. -/
  reduced : NoBackstep base

/-- The composition and its involution determine a block description. -/
lemma data_ext {a b : BlockData n} (hc : a.c = b.c) (ht : HEq a.base b.base) : a = b := by
  cases a; cases b; cases hc; cases eq_of_heq ht; rfl

/-- Extracting the actual block lengths and pairing, and re-expanding them, are mutual inverses
for every partial chord diagram on the fixed backbone. -/
def blockEquiv (n : ℕ) : PartialChordDiagram n ≃ BlockData n where
  toFun s := ⟨runComposition s, baseDiagram s, widths s,
    transfer_reduced (length_ofMap (number s) (number_surj s)).symm
      (relabel_cast_heq _ _).symm (collapse_reduced s)⟩
  invFun x := inflate x.c x.base x.compat
  left_inv := inflate_recovered
  right_inv x := by
    have hC := composition_inflate x.c x.base x.compat x.reduced
    apply data_ext hC
    obtain ⟨hn, ht⟩ := collapse_inflate x.c x.base x.compat x.reduced
    have hh {j l : ℕ} {u : PartialChordDiagram j} {v : PartialChordDiagram l} (h : j = l)
        (h' : (h ▸ u : PartialChordDiagram l) = v) : HEq u v := by subst l; exact heq_of_eq h'
    exact (relabel_cast_heq _ _).trans (hh hn ht)

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Recovery

/-! ### Physical backbone layouts with an exterior interval at each end -/

open Finset MetaMathlibExt
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Frame
variable {n : ℕ}
noncomputable section

/-- Compositions of the backbone with one end marker correspond exactly to sets of core
positions. -/
def cuts (n : ℕ) : Composition (n + 1) ≃ Finset (Fin n) :=
  (compositionEquiv (n + 1)).trans (compositionAsSetEquiv (n + 1))

private lemma cut_mem {c : Composition (n + 1)} {x : Fin n} :
    x ∈ cuts n c ↔ (⟨x.val + 1, by omega⟩ : Fin (n + 1 + 1)) ∈ c.boundaries := by
  change x ∈ ({i : Fin n | (⟨1 + i.val, _⟩ : Fin (n + 1 + 1)) ∈ c.boundaries}.toFinset) ↔ _
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
  exact Iff.of_eq (congrArg (· ∈ c.boundaries) (Fin.ext (Nat.add_comm 1 x.val)))

private lemma positive (c : Composition (n + 1)) : 0 < c.length := c.length_pos_iff.mpr
    (Nat.zero_lt_succ _)

private lemma cut_before (c : Composition (n + 1)) {u v : ℕ} (huv : u < v) (hv : v ≤ c.length) :
    c.sizeUpTo u < c.sizeUpTo v := (c.sizeUpTo_strict_mono (i := u) (by omega)).trans_le
      (c.monotone_sizeUpTo (show u + 1 ≤ v by omega))

/-- The retained endpoint following each gap except the last. -/
def coreEmb (c : Composition (n + 1)) : Fin (c.length - 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => ⟨c.sizeUpTo (i + 1) - 1, by
    have hh := cut_before c (show (i : ℕ) + 1 < c.length by have hi := i.isLt; omega) le_rfl
    have hp := cut_before c (show 0 < (i : ℕ) + 1 by omega) (by have hi := i.isLt; omega)
    rw [c.sizeUpTo_zero] at hp
    rw [c.sizeUpTo_length] at hh; omega⟩) (by
      intro i j hij
      have h₁ := cut_before c (u := (i : ℕ) + 1) (v := j + 1) (by omega)
        (by have hj := j.isLt; omega)
      have h₂ := cut_before c (u := 0) (v := i + 1) (by omega) (by have hi := i.isLt; omega)
      rw [c.sizeUpTo_zero] at h₂
      change c.sizeUpTo (i + 1) - 1 < c.sizeUpTo (j + 1) - 1
      omega)

private lemma core_val (c : Composition (n + 1)) (i : Fin (c.length - 1)) :
    (coreEmb c i : ℕ) = c.sizeUpTo (i + 1) - 1 := rfl

/-- An affine order embedding for the vertices of the specified secondary interval. -/
def gapEmb (c : Composition (n + 1)) (j : Fin c.length) : Fin (c.blocksFun j - 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => ⟨c.sizeUpTo j + i, by
    have hi := i.isLt
    have hp := c.one_le_blocksFun j
    have hmax := c.sizeUpTo_le (j + 1)
    rw [c.sizeUpTo_succ'] at hmax; omega⟩) (fun i j h => Nat.add_lt_add_left h _)

private lemma gap_val (c : Composition (n + 1)) (j : Fin c.length) (i : Fin (c.blocksFun j - 1)) :
    (gapEmb c j i : ℕ) = c.sizeUpTo j + i := rfl

/-- The physical cuts are precisely the image of the retained endpoint embedding. -/
lemma mem_iff_core {c : Composition (n + 1)} {x : Fin n} :
    x ∈ cuts n c ↔ x ∈ Set.range (coreEmb c) := by
  rw [cut_mem, Composition.boundaries, mem_map]
  constructor
  · rintro ⟨j, _, hj⟩
    have he : c.sizeUpTo j = x.val + 1 := congrArg Fin.val hj
    have hzero : (j : ℕ) ≠ 0 := by intro h; rw [h, c.sizeUpTo_zero] at he; omega
    have hj' : (j : ℕ) ≠ c.length := by
      intro h
      rw [h, c.sizeUpTo_length] at he
      have hx := x.isLt
      omega
    let i : Fin (c.length - 1) := ⟨j - 1, by have h := j.isLt; omega⟩
    have hi : (i : ℕ) + 1 = j := by dsimp [i]; omega
    exact ⟨i, Fin.ext (by rw [core_val, hi, he]; omega)⟩
  · rintro ⟨i, rfl⟩
    let j : Fin (c.length + 1) := ⟨i + 1, by have h := i.isLt; omega⟩
    refine ⟨j, mem_univ _, Fin.ext ?_⟩
    change c.sizeUpTo (i + 1) = _
    have hh := cut_before c (u := 0) (v := i + 1) (by omega) (by have h := i.isLt; omega)
    rw [c.sizeUpTo_zero] at hh
    change c.sizeUpTo (i + 1) = (coreEmb c i : ℕ) + 1
    rw [core_val]
    omega

private lemma split_order (c : Composition (n + 1)) (u : Fin (c.length - 1)) (j : Fin c.length) (t
    : Fin (c.blocksFun j - 1)) :
    (if (u : ℕ) < j then coreEmb c u < gapEmb c j t else gapEmb c j t < coreEmb c u) := by
  have hu := u.isLt
  have ht : t.val < c.blocksFun j - 1 := t.isLt
  have hh := c.one_le_blocksFun j
  have hpos := cut_before c (show 0 < (u : ℕ) + 1 by omega) (by omega)
  rw [c.sizeUpTo_zero] at hpos
  split
  · rename_i h
    have h₁ := c.monotone_sizeUpTo (show (u : ℕ) + 1 ≤ j by omega)
    rw [Fin.lt_def, core_val, gap_val]; omega
  · rename_i h
    have h₁ := c.monotone_sizeUpTo (show (j : ℕ) + 1 ≤ u + 1 by omega)
    rw [c.sizeUpTo_succ'] at h₁
    rw [Fin.lt_def, core_val, gap_val]; omega

private lemma before_gap {c : Composition (n + 1)} {u : Fin (c.length - 1)} {j : Fin c.length} (t
    : Fin (c.blocksFun j - 1)) :
    coreEmb c u < gapEmb c j t ↔ (u : ℕ) < j := by
  have h := split_order c u j t
  split at h <;> omega

/-- A gap vertex is preceded by exactly its gap index in retained positions. -/
lemma gap_tag (c : Composition (n + 1)) (j : Fin c.length) (t : Fin (c.blocksFun j - 1)) :
    Pruning.tag (cuts n c) (gapEmb c j t) = some j.val := by
  have hn : gapEmb c j t ∉ cuts n c := by
    intro hm
    obtain ⟨u, hu⟩ := mem_iff_core.mp hm
    have h := split_order c u j t
    split at h <;> omega
  simp only [Pruning.tag, ite_eq_right hn, Option.some.injEq]
  unfold Pruning.rank
  rw [← card_fin j.val]
  symm
  apply card_bij (fun (a : Fin j.val) _ => coreEmb c ⟨a, by
    have h₁ := a.isLt
    have h₂ := j.isLt
    omega⟩)
  · intro i _
    exact mem_filter.mpr ⟨mem_iff_core.mpr ⟨_, rfl⟩, (before_gap _).mpr i.isLt⟩
  · intro a _ b _ hab
    have hh := congrArg (fun j : Fin (c.length - 1) => j.val) ((coreEmb c).injective hab)
    exact Fin.ext hh
  · intro x hx
    obtain ⟨hm, hlt⟩ := mem_filter.mp hx
    obtain ⟨u, rfl⟩ := mem_iff_core.mp hm
    exact ⟨⟨u, (before_gap _).mp hlt⟩, mem_univ _, rfl⟩

/-- Every retained endpoint has the core tag. -/
lemma core_tag (c : Composition (n + 1)) (i : Fin (c.length - 1)) :
    Pruning.tag (cuts n c) (coreEmb c i) = none := by simp [Pruning.tag, mem_iff_core.mpr ⟨_, rfl⟩]

/-- Every vertex is either a retained endpoint or belongs to one specified gap. -/
lemma split_positions (c : Composition (n + 1)) (x : Fin n) :
    x ∈ Set.range (coreEmb c) ∨ ∃ j, x ∈ Set.range (gapEmb c j) := by
  let i := c.index x.castSucc
  let t := c.invEmbedding x.castSucc
  have he : c.sizeUpTo i + t.val = x.val := congrArg Fin.val (c.embedding_comp_inv x.castSucc)
  have ht : t.val < c.blocksFun i := t.isLt
  by_cases h : t.val + 1 = c.blocksFun i
  · have hi : (i : ℕ) + 1 < c.length := by
      have hmax := i.isLt
      by_contra! hn
      have hl : (i : ℕ) + 1 = c.length := by omega
      have hx := c.sizeUpTo_succ' i
      rw [hl, c.sizeUpTo_length] at hx
      have hxn := x.isLt; omega
    let j : Fin (c.length - 1) := ⟨i, by omega⟩
    refine Or.inl ⟨j, Fin.ext ?_⟩
    rw [core_val]; change c.sizeUpTo ((i : ℕ) + 1) - 1 = x.val
    rw [c.sizeUpTo_succ']; omega
  · exact Or.inr ⟨i, ⟨⟨t, by omega⟩, Fin.ext he⟩⟩

/-- Turn an ordered enumeration of a piece into an order isomorphism onto that piece. -/
def pieceIso {m : ℕ} (e : Fin m ↪o Fin n) {K : Finset (Fin n)} {p : Option ℕ}
    (h : ∀ x, x ∈ Set.range e ↔ Pruning.tag K x = p) : Fin m ≃o Pruning.V K p :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono (fun i => (⟨e i, (h _).mp ⟨_,
    rfl⟩⟩ : Pruning.V K p))
    (fun _ _ hi => e.strictMono hi)) (fun x => by obtain ⟨i, hi⟩ := (h _).mpr x.property; exact ⟨i,
      Subtype.ext hi⟩)

/-- Renumber the retained endpoints in increasing order. -/
def coreIso (c : Composition (n + 1)) : Fin (c.length - 1) ≃o Pruning.V (cuts n c) none :=
  pieceIso (coreEmb c) (fun x => by simp [Pruning.tag, mem_iff_core])

/-- Renumber the vertices of one physical gap in increasing order. -/
def gapIso (c : Composition (n + 1)) (j : Fin c.length) :
    Fin (c.blocksFun j - 1) ≃o Pruning.V (cuts n c) (some j.val) :=
  pieceIso (gapEmb c j) (fun x => by
    refine ⟨fun ⟨i, hi⟩ => hi ▸ gap_tag c j i, fun hx => ?_⟩
    rcases split_positions c x with ⟨i, rfl⟩ | ⟨k, t, rfl⟩
    · rw [core_tag] at hx; contradiction
    · rw [gap_tag, Option.some.injEq] at hx
      obtain rfl : k = j := Fin.ext hx
      exact ⟨t, rfl⟩)

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Frame
