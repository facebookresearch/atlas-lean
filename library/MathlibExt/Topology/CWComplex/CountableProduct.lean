/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Data.Set.FiniteExhaustion

/-!
# Ordinary products of countable CW complexes

An increasing sequence of compact Hausdorff subspaces determining the topology can be used
to test the ordinary product topology, provided both factors have such sequences. Countably
many classical CW cells supply the required compact tests by taking finite unions of their
closures. This gives the product cell structure on the ordinary product, with the given
characteristic maps in disjoint coordinate blocks. No local compactness of either entire
complex is needed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  Theorem A.6, p. 524. Page numbers here are those of that edition.
-/

public section

open Set Topology Filter
open scoped Topology

namespace Topology.IsCoherentWith

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

-- The old compact set has an open neighbourhood whose trace on the next compact stage is
-- contained in the enlarged set. We do not require ambient local compactness.
private def Thickens (K A B : Set X) := A ⊆ B ∧ ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ U ∩ K ⊆ B

private theorem thicken {K A U : Set X} (hK : IsCompact K) (hA : IsCompact A) (hAK : A ⊆ K)
    (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ B : Set X, IsCompact B ∧ B ⊆ K ∧ B ⊆ U ∧ Thickens K A B := by
  have hc : IsCompact (K \ U) := hK.inter_right hU.isClosed_compl
  obtain ⟨P, Q, hP, hQ, hAP, hDQ, hd⟩ := SeparatedNhds.of_isCompact_isCompact hA hc
    (disjoint_left.mpr fun x hx h ↦ h.2 (hAU hx))
  refine ⟨K \ Q, hK.inter_right hQ.isClosed_compl, sdiff_subset, ?_, ?_⟩
  · rintro x ⟨hx, hq⟩; by_contra hu; exact hq (hDQ ⟨hx, hu⟩)
  · exact ⟨fun x hx ↦ ⟨hAK hx, hd.notMem_of_mem_left (hAP hx)⟩, P, hP, hAP,
      fun _ hx ↦ ⟨hx.2, hd.notMem_of_mem_left hx.1⟩⟩

private structure Box (K : Set X) (L : Set Y) (W : Set (X × Y)) where
  left : Set X
  right : Set Y
  compact_left : IsCompact left
  compact_right : IsCompact right
  sub_left : left ⊆ K
  sub_right : right ⊆ L
  rect : left ×ˢ right ⊆ W

private theorem nextBox {K K' : Set X} {L L' : Set Y} {W : Set (X × Y)}
    (B : Box K L W) (hKK : K ⊆ K') (hLL : L ⊆ L') (hK : IsCompact K') (hL : IsCompact L')
    (hW : IsOpen ((Subtype.val : (K' ×ˢ L') → X × Y) ⁻¹' W)) :
    ∃ B' : Box K' L' W, Thickens K' B.left B'.left ∧ Thickens L' B.right B'.right := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp hW
  have agree (z : X × Y) (hz : z ∈ K' ×ˢ L') : z ∈ O ↔ z ∈ W :=
    Set.ext_iff.mp he (⟨z, hz⟩ : K' ×ˢ L')
  have hl := B.sub_left.trans hKK
  have hr := B.sub_right.trans hLL
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := generalized_tube_lemma B.compact_left B.compact_right
    hO (fun z hz ↦ (agree z (prod_mono hl hr hz)).mpr (B.rect hz))
  obtain ⟨A', ha, haK, haU, hat⟩ := thicken hK B.compact_left hl hU hAU
  obtain ⟨B', hb, hbL, hbV, hbt⟩ := thicken hL B.compact_right hr hV hBV
  exact ⟨⟨A', B', ha, hb, haK, hbL, fun z hz ↦ (agree z (prod_mono haK hbL hz)).mp
    (hUV (prod_mono haU hbV hz))⟩, hat, hbt⟩

omit [T2Space X] in
private theorem open_union {K A : ℕ → Set X} (hc : IsCoherentWith (range K)) (hm : Monotone K)
    (q : ℕ) (step : ∀ n, Thickens (K (q + (n + 1))) (A n) (A (n + 1))) : IsOpen (⋃ n, A n) := by
  have mono : Monotone A := monotone_nat_of_le_succ fun n ↦ (step n).1
  apply hc.isOpen_iff.mpr; rintro _ ⟨m, rfl⟩
  apply isOpen_iff_mem_nhds.mpr; intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  let k := max m n
  obtain ⟨U, hU, hAU, hUK⟩ := (step k).2
  apply Filter.mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds
    (hAU (mono (le_max_right m n) hn) : x.val ∈ U))
  intro y hy
  exact mem_iUnion.mpr ⟨k + 1, hUK ⟨hy, hm (show m ≤ q + (k + 1) by dsimp [k]; omega) y.2⟩⟩

/-- **Products of countable compact presentations.** Suppose two Hausdorff spaces are covered
by increasing sequences of compact subspaces $K_n$ and $L_n$. If each space has the final
topology for its sequence, then the ordinary product topology is final for the diagonal
sequence of subspaces $K_n\times L_n$. The compact stages need not be neighbourhoods.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, proof of Theorem A.6, p. 524, for the increasing compact stages
of two countable CW complexes. The result here uses the compact presentations alone. -/
theorem prod_of_compact_stages {K : ℕ → Set X} {L : ℕ → Set Y}
    (hX : IsCoherentWith (range K)) (hY : IsCoherentWith (range L))
    (hK : ∀ n, IsCompact (K n)) (hL : ∀ n, IsCompact (L n)) (mK : Monotone K) (mL : Monotone L)
    (cK : ⋃ n, K n = univ) (cL : ⋃ n, L n = univ) :
    IsCoherentWith (range (fun n ↦ K n ×ˢ L n)) := by
  classical
  constructor; intro W hW
  apply isOpen_iff_mem_nhds.mpr; rintro ⟨x, y⟩ hxy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cK.ge (mem_univ x))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (cL.ge (mem_univ y))
  let q := max i j
  let init : Box (K (q + 0)) (L (q + 0)) W :=
    ⟨{x}, {y}, isCompact_singleton, isCompact_singleton,
      singleton_subset_iff.mpr (mK (le_max_left ..) hi),
      singleton_subset_iff.mpr (mL (le_max_right ..) hj),
      by simpa only [singleton_prod_singleton, singleton_subset_iff] using hxy⟩
  have step (n : ℕ) (b : Box (K (q + n)) (L (q + n)) W) :=
    nextBox b (mK (by omega : q + n ≤ q + (n + 1)))
      (mL (by omega : q + n ≤ q + (n + 1))) (hK _) (hL _) (hW _ ⟨_, rfl⟩)
  let B : (n : ℕ) → Box (K (q + n)) (L (q + n)) W := Nat.rec init (fun n b ↦ (step n b).choose)
  have inc (n : ℕ) := (step n (B n)).choose_spec
  have ol := open_union hX mK q (A := fun n ↦ (B n).left) (fun n ↦ (inc n).1)
  have or := open_union hY mL q (A := fun n ↦ (B n).right) (fun n ↦ (inc n).2)
  refine mem_nhds_prod_iff.mpr ⟨_, ol.mem_nhds (mem_iUnion.mpr ⟨0, mem_singleton x⟩),
    _, or.mem_nhds (mem_iUnion.mpr ⟨0, mem_singleton y⟩), ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  obtain ⟨m, hm⟩ := mem_iUnion.mp ha; obtain ⟨n, hn⟩ := mem_iUnion.mp hb
  have ml : Monotone (fun n ↦ (B n).left) := monotone_nat_of_le_succ fun n ↦ (inc n).1.1
  have mr : Monotone (fun n ↦ (B n).right) := monotone_nat_of_le_succ fun n ↦ (inc n).2.1
  exact (B (max m n)).rect ⟨ml (le_max_left ..) hm, mr (le_max_right ..) hn⟩

end Topology.IsCoherentWith

namespace Topology.IsCoherentWith

open Set
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

private def stages {ι : Type*} [Countable ι] (s : ι → Set X) (n : ℕ) : Set X :=
  ⋃ i ∈ (countable_univ (α := ι)).finiteExhaustion n, s i

omit [TopologicalSpace X] [T2Space X] in
private theorem stages_mono {ι : Type*} [Countable ι] (s : ι → Set X) : Monotone (stages s) := by
  intro m n h; apply biUnion_mono (Set.Countable.finiteExhaustion _ |>.mono h); intro _ _; rfl

omit [TopologicalSpace X] [T2Space X] in
private theorem in_stage {ι : Type*} [Countable ι] (s : ι → Set X) (i : ι) :
    ∃ n, s i ⊆ stages s n := by
  let E := (countable_univ (α := ι)).finiteExhaustion
  obtain ⟨n, hn⟩ := mem_iUnion.mp (E.iUnion_eq.ge (mem_univ i))
  exact ⟨n, subset_biUnion_of_mem hn⟩

omit [TopologicalSpace X] [T2Space X] in
private theorem stages_cover {ι : Type*} [Countable ι] {s : ι → Set X} (h : ⋃ i, s i = univ) :
    ⋃ n, stages s n = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h.ge (mem_univ x))
  obtain ⟨n, hn⟩ := in_stage s i; exact mem_iUnion.mpr ⟨n, hn hi⟩

omit [T2Space X] in
private theorem stage_compact {ι : Type*} [Countable ι] {s : ι → Set X} (h : ∀ i, IsCompact (s i))
    (n : ℕ) : IsCompact (stages s n) :=
  ((countable_univ (α := ι)).finiteExhaustion.finite n).isCompact_biUnion fun i _ ↦ h i

omit [T2Space X] in
private theorem stages_coherent {β : Type*} [Countable β] {a : β → Set X}
    (h : IsCoherentWith (range a)) : IsCoherentWith (range (stages a)) :=
  h.enlarge (by rintro _ ⟨i, rfl⟩; obtain ⟨n, hn⟩ := in_stage a i; exact ⟨_, ⟨n, rfl⟩, hn⟩)

-- Pass from individual compact rectangles to finite unions in each countable family.
theorem prod_of_countable_compact_cover {ι κ : Type*} [Countable ι] [Countable κ]
    {s : ι → Set X} {t : κ → Set Y} (hX : IsCoherentWith (range s)) (hY : IsCoherentWith (range t))
    (hs : ∀ i, IsCompact (s i)) (ht : ∀ j, IsCompact (t j))
    (cs : ⋃ i, s i = univ) (ct : ⋃ j, t j = univ) :
    IsCoherentWith (range (fun p : ι × κ ↦ s p.1 ×ˢ t p.2)) := by
  classical
  have hc := prod_of_compact_stages (stages_coherent hX) (stages_coherent hY)
    (stage_compact hs) (stage_compact ht) (stages_mono s) (stages_mono t) (stages_cover cs)
    (stages_cover ct)
  apply IsCoherentWith.of_isClosed; intro F hF
  apply hc.isClosed_iff.mpr; rintro _ ⟨n, rfl⟩
  have closed (i : ι) (j : κ) : IsClosed (F ∩ (s i ×ˢ t j)) := by
    rw [inter_comm, ← Subtype.image_preimage_coe]
    exact ((hs i).prod (ht j)).isClosed.isClosedMap_subtype_val _ (hF _ ⟨(i, j), rfl⟩)
  let S := (countable_univ (α := ι)).finiteExhaustion
  let T := (countable_univ (α := κ)).finiteExhaustion
  have he : F ∩ (stages s n ×ˢ stages t n) = ⋃ i ∈ S n, ⋃ j ∈ T n, F ∩ (s i ×ˢ t j) := by
    ext ⟨x, y⟩; simp only [stages, mem_inter_iff, mem_prod, mem_iUnion, exists_prop, S, T]
    aesop
  have hclosed : IsClosed (F ∩ (stages s n ×ˢ stages t n)) := he ▸
    (S.finite n).isClosed_biUnion fun i _ ↦ (T.finite n).isClosed_biUnion fun j _ ↦ closed i j
  rw [← Subtype.preimage_coe_inter_self (stages s n ×ˢ stages t n) F]
  exact hclosed.preimage continuous_subtype_val

end Topology.IsCoherentWith

namespace Topology.CWComplex

universe u

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]

private abbrev Labels (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ n, RelCWComplex.cell (univ : Set X) n
private abbrev closureOf (p : Labels X) : Set X := closedCell p.1 p.2
omit [T2Space X] in
private theorem cellCover : ⋃ p : Labels X, closureOf p = univ := by
  simpa only [iUnion_sigma] using (union (C := (univ : Set X)))
private theorem cellCoherent : IsCoherentWith (range (closureOf (X := X))) := by
  apply IsCoherentWith.of_isClosed; intro F hF; apply (closed univ F (subset_univ _)).mpr
  intro n j
  have hc := (RelCWComplex.isClosed_closedCell (C := (univ : Set X)) (n := n) (i := j))
  rw [inter_comm, ← Subtype.image_preimage_coe]
  exact hc.isClosedMap_subtype_val _ (hF _ ⟨⟨n, j⟩, rfl⟩)

/-- **Products of countable CW complexes have the ordinary product topology.** Let $X,Y$ be
Hausdorff CW spaces with at most countably many cells each. A subset of their ordinary product
is closed if and only if its intersection with each product of two closed cells is closed.
There is no assumption of local finiteness or of finite dimension.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Theorem A.6, p. 524, for the countability clause. -/
theorem isClosed_prod_iff_of_countable
    [Countable (Σ n, RelCWComplex.cell (univ : Set X) n)]
    [Countable (Σ n, RelCWComplex.cell (univ : Set Y) n)] (F : Set (X × Y)) :
    IsClosed F ↔ ∀ n (i : RelCWComplex.cell (univ : Set X) n)
      m (j : RelCWComplex.cell (univ : Set Y) m),
      IsClosed (F ∩ (closedCell n i ×ˢ closedCell m j)) := by
  have h := IsCoherentWith.prod_of_countable_compact_cover (cellCoherent (X := X))
    (cellCoherent (X := Y))
    (fun i ↦ isCompact_closedCell (i := i.2))
    (fun j ↦ isCompact_closedCell (i := j.2))
    cellCover cellCover
  constructor
  · intro hf n i m j
    exact hf.inter ((isClosed_closedCell (i := i)).prod (isClosed_closedCell (i := j)))
  · intro hf; apply h.isClosed_iff.mpr; rintro _ ⟨⟨⟨n, i⟩, ⟨m, j⟩⟩, rfl⟩
    rw [← Subtype.preimage_coe_inter_self (closedCell n i ×ˢ closedCell m j) F]
    exact (hf n i m j).preimage continuous_subtype_val

/-- **Compact generation does not refine the product of two countable CW spaces.** For two
Hausdorff CW spaces with countably many cells, the topology on their ordinary product equals
its compactly generated refinement.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Theorem A.6, p. 524, for countable CW complexes. -/
theorem prod_eq_compactlyGenerated_of_countable
    {X Y : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
    [Countable (Σ n, RelCWComplex.cell (univ : Set X) n)]
    [Countable (Σ n, RelCWComplex.cell (univ : Set Y) n)] :
    (inferInstance : TopologicalSpace (X × Y)) =
      TopologicalSpace.compactlyGenerated.{u} (X × Y) := by
  have : UCompactlyGeneratedSpace.{u} (X × Y) :=
    compactlyGeneratedSpace_of_isClosed_of_t2 fun F hF ↦
      (isClosed_prod_iff_of_countable F).mpr fun n i m j ↦ hF _
        ((isCompact_closedCell (i := i)).prod (isCompact_closedCell (i := j)))
  exact eq_compactlyGenerated

end Topology.CWComplex

namespace Topology.CWComplex

open Metric

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]

-- The dimension is part of each label, so no choice of enumerations enters the cell maps.
abbrev ProdCell (X Y : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)]
    [TopologicalSpace Y] [CWComplex (univ : Set Y)] (n : ℕ) :=
  {z : (Σ p, RelCWComplex.cell (univ : Set X) p) × (Σ q, RelCWComplex.cell (univ : Set Y) q) //
    z.1.1 + z.2.1 = n}

namespace ProdCell

omit [T2Space X] [T2Space Y]

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev split {n : ℕ} (e : ProdCell X Y n) : V n ≃ᵢ (V e.val.1.1 × V e.val.2.1) :=
  (Fin.appendIsometryOfEq e.property).symm

private theorem split_zero {n : ℕ} (e : ProdCell X Y n) : split e 0 = (0, 0) := by
  obtain ⟨⟨⟨p, i⟩, ⟨q, j⟩⟩, rfl⟩ := e
  ext <;> rfl

private abbrev chart {n : ℕ} (e : ProdCell X Y n) : PartialEquiv (V n) (X × Y) :=
  (split e).toEquiv.transPartialEquiv
    ((RelCWComplex.map _ e.val.1.2).prod (RelCWComplex.map _ e.val.2.2))

private theorem image_ball {n : ℕ} (e : ProdCell X Y n) :
    chart e '' ball 0 1 = openCell _ e.val.1.2 ×ˢ openCell _ e.val.2.2 := by
  change (Prod.map _ _ ∘ split e) '' _ = _
  rw [Set.image_comp, (split e).image_ball, split_zero, ← ball_prod_same, prodMap_image_prod]; rfl

private theorem image_disk {n : ℕ} (e : ProdCell X Y n) :
    chart e '' closedBall 0 1 = closedCell _ e.val.1.2 ×ˢ closedCell _ e.val.2.2 := by
  change (Prod.map _ _ ∘ split e) '' _ = _
  rw [Set.image_comp, (split e).image_closedBall, split_zero, ← closedBall_prod_same,
    prodMap_image_prod]; rfl

private theorem image_boundary {n : ℕ} (e : ProdCell X Y n) : chart e '' sphere 0 1 =
    (cellFrontier _ e.val.1.2 ×ˢ closedCell _ e.val.2.2) ∪
    (closedCell _ e.val.1.2 ×ˢ cellFrontier _ e.val.2.2) := by
  change (Prod.map _ _ ∘ split e) '' _ = _
  rw [Set.image_comp, (split e).image_sphere, split_zero, sphere_prod, image_union,
    prodMap_image_prod, prodMap_image_prod]; rfl

private theorem boundary_finite {n : ℕ} (e : ProdCell X Y n) :
    ∃ J : ∀ m, Finset (ProdCell X Y m), MapsTo (chart e) (sphere 0 1)
      (⋃ (m < n) (j ∈ J m), chart j '' closedBall 0 1) := by
  classical
  obtain ⟨⟨a, b⟩, rfl⟩ := e
  obtain ⟨L, hL⟩ := cellFrontier_subset_finite_closedCell a.1 a.2
  obtain ⟨R, hR⟩ := cellFrontier_subset_finite_closedCell b.1 b.2
  let F : Finset (Labels X × Labels Y) := ((Finset.range a.1).sigma L ×ˢ {b}) ∪
    ({a} ×ˢ (Finset.range b.1).sigma R)
  let J (m : ℕ) := F.preimage (Subtype.val : ProdCell X Y m → _) Subtype.val_injective.injOn
  refine ⟨J, ?_⟩
  rw [mapsTo_iff_image_subset, image_boundary]; rintro ⟨x, y⟩ (h | h)
  · obtain ⟨p, hp, i, hi, hx⟩ := by simpa only [mem_iUnion, exists_prop] using hL h.1
    let j : ProdCell X Y (p + b.1) := ⟨(⟨p, i⟩, b), rfl⟩
    simp only [mem_iUnion, exists_prop]; refine ⟨_, Nat.add_lt_add_right hp _, j, ?_, ?_⟩
    · apply Finset.mem_preimage.mpr; apply Finset.mem_union_left; exact Finset.mem_product.mpr
        ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp, hi⟩, Finset.mem_singleton_self _⟩
    · rw [image_disk]; exact ⟨hx, h.2⟩
  · obtain ⟨q, hq, i, hi, hy⟩ := by simpa only [mem_iUnion, exists_prop] using hR h.2
    let j : ProdCell X Y (a.1 + q) := ⟨(a, ⟨q, i⟩), rfl⟩
    simp only [mem_iUnion, exists_prop]; refine ⟨_, Nat.add_lt_add_left hq _, j, ?_, ?_⟩
    · apply Finset.mem_preimage.mpr; apply Finset.mem_union_right; exact Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq, hi⟩⟩
    · rw [image_disk]; exact ⟨h.1, hy⟩

end ProdCell

open ProdCell

/-- **The product cell structure for two countable CW complexes.** Let $X$ and $Y$ be
Hausdorff CW spaces, each with at most countably many cells. Their ordinary product has a
CW structure with one $(p + q)$-cell for every pair of a $p$-cell of $X$ and a $q$-cell of $Y$.
Its characteristic map is the product of the given characteristic maps after splitting the
coordinates of the maximum-norm disk into blocks of lengths $p$ and $q$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Theorem A.6, p. 524, in the case of two countable CW complexes. -/
@[instance_reducible] noncomputable def countableProd
    [Countable (Σ n, RelCWComplex.cell (univ : Set X) n)]
    [Countable (Σ n, RelCWComplex.cell (univ : Set Y) n)] : CWComplex (univ : Set (X × Y)) where
  cell := ProdCell X Y
  map _ e := chart e
  source_eq _ e := by
    change split e ⁻¹' ((RelCWComplex.map _ e.val.1.2).source ×ˢ
      (RelCWComplex.map _ e.val.2.2).source) = _
    rw [RelCWComplex.source_eq, RelCWComplex.source_eq, ball_prod_same,
      ← split_zero e, (split e).isometry.preimage_ball]
  continuousOn _ e := by
    apply ((RelCWComplex.continuousOn _ e.val.1.2).prodMap
      (RelCWComplex.continuousOn _ e.val.2.2)).comp
      (split e).continuous.continuousOn
    rw [mapsTo_iff_image_subset, (split e).image_closedBall, split_zero, closedBall_prod_same]
  continuousOn_symm _ e := (split e).symm.continuous.comp_continuousOn
    ((RelCWComplex.continuousOn_symm _ e.val.1.2).prodMap
      (RelCWComplex.continuousOn_symm _ e.val.2.2))
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ _ ⟨m, j⟩ _ ne
    change Disjoint (chart i '' ball 0 1) (chart j '' ball 0 1)
    rw [image_ball, image_ball, Set.disjoint_prod]
    by_cases h : i.val.1 = j.val.1
    · right; apply RelCWComplex.disjoint_openCell_of_ne; intro he
      have eq := Prod.ext h he
      exact ne (by obtain ⟨i, rfl⟩ := i; obtain ⟨j, rfl⟩ := j; cases eq; rfl)
    · exact Or.inl (RelCWComplex.disjoint_openCell_of_ne h)
  mapsTo' _ e := boundary_finite e
  closed' F _ h := (isClosed_prod_iff_of_countable F).mpr (fun p i q j ↦ by
    let e : ProdCell X Y (p + q) := ⟨(⟨p, i⟩, ⟨q, j⟩), rfl⟩
    exact image_disk e ▸ h _ e)
  union' := by
    apply eq_univ_of_forall; rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp (cellCover.ge (mem_univ x))
    obtain ⟨b, hb⟩ := mem_iUnion.mp (cellCover.ge (mem_univ y))
    let e : ProdCell X Y (a.1 + b.1) := ⟨(a, b), rfl⟩
    refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨e, ?_⟩⟩
    rw [image_disk]; exact ⟨ha, hb⟩

section Readback

variable [Countable (Σ n, RelCWComplex.cell (univ : Set X) n)]
    [Countable (Σ n, RelCWComplex.cell (univ : Set Y) n)]

-- Installing the structure is always local; the label equivalence does not enumerate the cells.
noncomputable def prodCellEquiv (n : ℕ) :
    ProdCell X Y n ≃ (countableProd (X := X) (Y := Y)).cell n :=
  Equiv.refl _

theorem countableProd_map_append {n : ℕ} (e : ProdCell X Y n)
    (x : Fin e.val.1.1 → ℝ) (y : Fin e.val.2.1 → ℝ) :
    (countableProd (X := X) (Y := Y)).map n (prodCellEquiv n e)
      (Fin.appendIsometryOfEq e.2 (x, y)) =
      (RelCWComplex.map _ e.val.1.2 x, RelCWComplex.map _ e.val.2.2 y) := by
  change Prod.map _ _ ((split e) ((split e).symm (x, y))) = _
  rw [IsometryEquiv.apply_symm_apply]; rfl

theorem countableProd_closedCell {n : ℕ} (e : ProdCell X Y n) :
    letI := countableProd (X := X) (Y := Y)
    RelCWComplex.closedCell (C := (univ : Set (X × Y))) n (prodCellEquiv n e) =
      RelCWComplex.closedCell _ e.val.1.2 ×ˢ RelCWComplex.closedCell _ e.val.2.2 :=
  image_disk e

theorem countableProd_openCell {n : ℕ} (e : ProdCell X Y n) :
    letI := countableProd (X := X) (Y := Y)
    RelCWComplex.openCell (C := (univ : Set (X × Y))) n (prodCellEquiv n e) =
      RelCWComplex.openCell _ e.val.1.2 ×ˢ RelCWComplex.openCell _ e.val.2.2 := image_ball e

theorem countableProd_cellFrontier {n : ℕ} (e : ProdCell X Y n) :
    letI := countableProd (X := X) (Y := Y)
    RelCWComplex.cellFrontier (C := (univ : Set (X × Y))) n (prodCellEquiv n e) =
      (RelCWComplex.cellFrontier _ e.val.1.2 ×ˢ RelCWComplex.closedCell _ e.val.2.2) ∪
      (RelCWComplex.closedCell _ e.val.1.2 ×ˢ RelCWComplex.cellFrontier _ e.val.2.2) :=
  image_boundary e

theorem countableProd_countableCells :
    Countable (Σ n, (countableProd (X := X) (Y := Y)).cell n) := by
  have (n : ℕ) : Countable ((countableProd (X := X) (Y := Y)).cell n) :=
    Countable.of_equiv (ProdCell X Y n) (prodCellEquiv n)
  infer_instance

end Readback
end Topology.CWComplex
