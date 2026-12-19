/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Recognizing characteristic maps of a CW complex

Start with continuous maps on actual closed disks, not partial equivalences or an existing
CW instance. The interior need only embed in the whole space: two points on the attaching
sphere may have the same image. The disks use the maximum norm, as in Mathlib's classical
CW complexes.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  Proposition A.2, p. 521. Page numbers here are those of that edition.
-/

public noncomputable section
open Set Function Metric Topology

universe u
namespace Topology.CWComplex.Characteristic
variable {X : Type u} [TopologicalSpace X] {J : ℕ → Type u}

abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
abbrev Interior (n : ℕ) := ball (0 : Fin n → ℝ) 1
abbrev interiorMap {n : ℕ} (f : C(Disk n, X)) (x : Interior n) : X :=
  f ⟨x.val, ball_subset_closedBall x.2⟩

-- The value outside the closed disk is irrelevant to Mathlib's characteristic maps.
private def total {n : ℕ} (f : C(Disk n, X)) (x : Fin n → ℝ) : X := by
  classical
  exact if h : x ∈ closedBall 0 1 then f ⟨x, h⟩ else f ⟨0, by simp⟩
private theorem total_apply {n : ℕ} (f : C(Disk n, X)) (x : Disk n) : total f x.val = f x := by
  simp [total, x.2]
private theorem total_cont {n : ℕ} (f : C(Disk n, X)) : ContinuousOn (total f) (closedBall 0 1) :=
  continuousOn_iff_continuous_domRestrict.mpr (by
    convert f.continuous using 1; ext x; exact total_apply f x)
private theorem image_ball {n : ℕ} (f : C(Disk n, X)) :
    total f '' ball 0 1 = range (interiorMap f) := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (total_apply f ⟨z, ball_subset_closedBall hz⟩).symm⟩
  · rintro ⟨z, rfl⟩; exact ⟨z.val, z.2, total_apply f ⟨_, ball_subset_closedBall z.2⟩⟩
private theorem image_disk {n : ℕ} (f : C(Disk n, X)) :
    total f '' closedBall 0 1 = range f := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (total_apply f ⟨z, hz⟩).symm⟩
  · rintro ⟨z, rfl⟩; exact ⟨z.val, z.2, total_apply f z⟩

variable [T2Space X]

theorem closure_interiorImage {n : ℕ} (f : C(Disk n, X)) :
    closure (range (interiorMap f)) = range f := by
  rw [← image_ball, ← image_disk]
  have hc := isCompact_closedBall (0 : Fin n → ℝ) 1 |>.image_of_continuousOn (total_cont f)
  refine le_antisymm (closure_minimal (image_mono ball_subset_closedBall) hc.isClosed) ?_
  rw [← closure_ball _ one_ne_zero]; apply ContinuousOn.image_closure
  rw [closure_ball _ one_ne_zero]; exact total_cont f

variable (φ : ∀ n, J n → C(Disk n, X))

-- The three tests concern the given disk maps, independently of any putative CW structure.
structure CellConditions : Prop where
  embedding : ∀ n i, IsEmbedding (interiorMap (φ n i))
  disjoint : (univ : Set (Σ n, J n)).PairwiseDisjoint fun k ↦ range (interiorMap (φ k.1 k.2))
  cover : ∀ x, ∃ n i, x ∈ range (interiorMap (φ n i))
  boundary : ∀ n i, ∃ S : ∀ m, Finset (J m), ∀ z : Disk n, z.val ∈ sphere 0 1 →
    ∃ m < n, ∃ j ∈ S m, φ n i z ∈ range (interiorMap (φ m j))

structure Conditions : Prop extends CellConditions φ where
  weak : ∀ F : Set X, (∀ n i, IsClosed (F ∩ closure (range (interiorMap (φ n i))))) → IsClosed F

-- A realization remembers the parameterizations on the entire closed disks, up to a
-- bijection in each index set (not a reparameterization of the disks).
def Realized : Prop := ∃ c : CWComplex (univ : Set X), ∃ e : ∀ n, J n ≃ c.cell n,
  ∀ n i (z : Disk n), c.map n (e n i) z.val = φ n i z

private def chart {n : ℕ} (f : C(Disk n, X)) (h : IsEmbedding (interiorMap f)) :
    PartialEquiv (Fin n → ℝ) X :=
  Set.InjOn.toPartialEquiv (total f) (ball 0 1) (by
    intro x hx y hy e
    exact congrArg Subtype.val <| @h.injective ⟨x, hx⟩ ⟨y, hy⟩ <|
      (total_apply f ⟨x, ball_subset_closedBall hx⟩).symm.trans
        (e.trans (total_apply f ⟨y, ball_subset_closedBall hy⟩)))

omit [T2Space X] in
private theorem chart_symm_cont {n : ℕ} (f : C(Disk n, X)) (h : IsEmbedding (interiorMap f)) :
    ContinuousOn (chart f h).symm (chart f h).target := by
  let e := chart f h
  have ht : e.target = range (interiorMap f) := image_ball f
  let g : e.target → range (interiorMap f) := fun z ↦ ⟨z.val, ht ▸ z.2⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (continuous_subtype_val.comp (h.toHomeomorph.symm.continuous.comp hg)).congr
  intro z
  let x : Interior n := ⟨e.symm z.val, e.map_target z.2⟩
  exact congrArg Subtype.val (h.injective (show interiorMap f (h.toHomeomorph.symm (g z)) =
    interiorMap f x from (congrArg Subtype.val (h.toHomeomorph.apply_symm_apply (g z))).trans <|
    (e.right_inv z.2).symm.trans (total_apply f ⟨_, ball_subset_closedBall x.2⟩)))

-- Build the classical instance with literally the prescribed indices. Its characteristic maps
-- agree on the closed disks regardless of the arbitrary extension outside them.
@[implicit_reducible] def ofConditions (h : Conditions φ) : CWComplex (univ : Set X) where
  cell := J
  map n i := chart (φ n i) (h.embedding n i)
  source_eq _ _ := rfl
  continuousOn n i := total_cont (φ n i)
  continuousOn_symm n i := chart_symm_cont (φ n i) (h.embedding n i)
  pairwiseDisjoint' := by
    change univ.PairwiseDisjoint (fun k : Σ n, J n ↦ total (φ k.1 k.2) '' ball 0 1)
    simpa only [image_ball] using h.disjoint
  mapsTo' := by
    intro n i; obtain ⟨S, hS⟩ := h.boundary n i; refine ⟨S, ?_⟩
    intro z hz; obtain ⟨m, hm, j, hj, u, hu⟩ := hS ⟨z, sphere_subset_closedBall hz⟩ hz
    simp only [mem_iUnion, exists_prop]
    refine ⟨m, hm, j, hj, u.val, ball_subset_closedBall u.2, ?_⟩
    exact (total_apply (φ m j) ⟨_, ball_subset_closedBall u.2⟩).trans
      (hu.trans (total_apply (φ n i) ⟨_, sphere_subset_closedBall hz⟩).symm)
  closed' F _ hf := h.weak F fun n i ↦ by
    rw [closure_interiorImage, ← image_disk]; exact hf n i
  union' := by
    apply eq_univ_of_forall; intro x; obtain ⟨n, i, u, rfl⟩ := h.cover x
    exact mem_iUnion₂.mpr ⟨n, i, u.val, ball_subset_closedBall u.2,
      total_apply (φ n i) ⟨_, ball_subset_closedBall u.2⟩⟩

def indexEquiv (h : Conditions φ) (n : ℕ) : J n ≃ (ofConditions φ h).cell n := by
  exact Equiv.refl _

-- This readback is on the whole disk, including the attaching map on its boundary.
theorem ofConditions_map (h : Conditions φ) (n : ℕ) (i : J n) (z : Disk n) :
    (ofConditions φ h).map n (indexEquiv φ h n i) z.val = φ n i z := by
  exact total_apply (φ n i) z

private theorem necessary (h : Realized φ) : Conditions φ := by
  classical
  obtain ⟨c, e, he⟩ := h
  let : CWComplex (univ : Set X) := c
  have openEq (n : ℕ) (i : J n) :
      RelCWComplex.openCell (C := (univ : Set X)) n (e n i) = range (interiorMap (φ n i)) := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (he n i ⟨_, ball_subset_closedBall hz⟩).symm⟩
    · rintro ⟨z, rfl⟩; exact ⟨z.val, z.2, he n i ⟨_, ball_subset_closedBall z.2⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n i
    let m := c.map n (e n i)
    let g : PartialHomeomorph (Fin n → ℝ) X := ⟨m, (c.continuousOn n _).mono
      (by rw [c.source_eq]; exact ball_subset_closedBall), c.continuousOn_symm n _⟩
    let k : Interior n ≃ₜ g.source := Homeomorph.setCongr (c.source_eq n _).symm
    have eq : interiorMap (φ n i) = Subtype.val ∘ g.toHomeomorphSourceTarget ∘ k :=
      funext fun z ↦ (he n i ⟨_, ball_subset_closedBall z.2⟩).symm
    rw [eq]
    exact IsEmbedding.subtypeVal.comp (g.toHomeomorphSourceTarget.isEmbedding.comp k.isEmbedding)
  · rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hij
    change Disjoint (range (interiorMap (φ n i))) (range (interiorMap (φ m j)))
    rw [← openEq, ← openEq]; apply RelCWComplex.disjoint_openCell_of_ne
    exact fun eq ↦ hij ((Equiv.sigmaCongrRight e).injective eq)
  · intro x; have hx : x ∈ ⋃ n, ⋃ j, RelCWComplex.openCell (C := (univ : Set X)) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; trivial
    obtain ⟨n, j, h⟩ := mem_iUnion₂.mp hx
    refine ⟨n, (e n).symm j, ?_⟩; rwa [← openEq, Equiv.apply_symm_apply]
  · intro n i
    obtain ⟨S, hS⟩ := CWComplex.cellFrontier_subset_finite_openCell n (e n i)
    refine ⟨fun m ↦ (S m).map (e m).symm.toEmbedding, ?_⟩
    intro z hz
    have h := hS (mem_image_of_mem (c.map n _) hz)
    simp only [mem_iUnion, exists_prop] at h
    obtain ⟨m, hm, j, hj, hc⟩ := h
    refine ⟨m, hm, (e m).symm j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
    rwa [← openEq, Equiv.apply_symm_apply, ← he n i z]
  · intro F hF; apply c.closed' F (subset_univ _); intro n j
    obtain ⟨i, rfl⟩ := (e n).surjective j
    have h := hF n i; rw [← openEq, RelCWComplex.closure_openCell_eq_closedCell] at h; exact h

/-- **Recognition of a CW structure from characteristic disks.** Continuous disk maps into a
Hausdorff space are the characteristic maps of a CW structure exactly when their interiors
embed with disjoint images covering the space, each attaching sphere maps into finitely many
lower-dimensional open cells, and closed sets are detected on the closures of the cells.
The realization uses the given disk maps, including their boundary values, up to relabeling
the cells in each dimension. No injectivity on the attaching spheres is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Proposition A.2, p. 521. Here each parameter disk is the closed
unit ball for the maximum norm on $\mathbb R^n$. -/
theorem realized_iff : Realized φ ↔ Conditions φ :=
  ⟨necessary φ, fun h ↦ ⟨ofConditions φ h, indexEquiv φ h, ofConditions_map φ h⟩⟩

/-- **Weak topology can be tested on the parameter disks.** In a Hausdorff space the
intersection of a set with the closure of a disk's interior image is closed exactly when
its inverse image on the full closed disk is closed. This applies separately to every
characteristic map, including those which identify points of the attaching sphere.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, paragraph after Proposition A.2, p. 521, for the equivalent weak
topology tests. The single-map equivalence here needs only continuity of the disk map. -/
theorem isClosed_inter_iff {n : ℕ} (f : C(Disk n, X)) (F : Set X) :
    IsClosed (F ∩ closure (range (interiorMap f))) ↔ IsClosed (f ⁻¹' F) := by
  rw [closure_interiorImage]
  constructor
  · intro h; simpa [preimage_inter] using h.preimage f.continuous
  · intro h
    have : IsCompact (f ⁻¹' F) := h.isCompact
    rw [← image_preimage_eq_inter_range]; exact (this.image f.continuous).isClosed

-- A finite union of closed cell images detects closed sets as soon as the interiors cover.
omit [T2Space X] in
private theorem weak_of_finite [_root_.Finite (Σ n, J n)]
    (cover : ∀ x, ∃ n i, x ∈ range (interiorMap (φ n i)))
    (F : Set X) (hF : ∀ n i, IsClosed (F ∩ closure (range (interiorMap (φ n i))))) :
    IsClosed F := by
  have eq : F = ⋃ k : Σ n, J n, F ∩ closure (range (interiorMap (φ k.1 k.2))) := by
    ext x; constructor
    · intro hx; obtain ⟨n, i, hi⟩ := cover x; exact mem_iUnion.mpr ⟨⟨n, i⟩, hx, subset_closure hi⟩
    · intro h; obtain ⟨_, hx, _⟩ := mem_iUnion.mp h; exact hx
  rw [eq]; exact isClosed_iUnion_of_finite fun k ↦ hF k.1 k.2

/-- **Finite characteristic families need no weak topology test.** A finite family of
continuous disk maps into a Hausdorff space gives the characteristic maps of a CW structure
if and only if the disk interiors embed with pairwise disjoint images covering the space and
each attaching sphere maps into a finite union of lower-dimensional open cells. No separate
closed-set test is needed, and the given maps are retained on the entire closed disks.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, paragraph following Proposition A.2, p. 521. -/
theorem realized_iff_of_finite [_root_.Finite (Σ n, J n)] : Realized φ ↔ CellConditions φ :=
  ⟨fun h ↦ ((realized_iff φ).mp h).toCellConditions, fun h ↦
    (realized_iff φ).mpr ⟨h, weak_of_finite φ h.cover⟩⟩

-- Finiteness refers to the newly constructed structure, not some prior instance on X.
theorem finite_ofConditions (h : Conditions φ) [_root_.Finite (Σ n, J n)] :
    letI := ofConditions φ h
    RelCWComplex.Finite (univ : Set X) := by
  let := ofConditions φ h
  exact RelCWComplex.finite_of_finite_cells ((Equiv.sigmaCongrRight (indexEquiv φ h)).finite_iff.mp
    (inferInstance : _root_.Finite (Σ n, J n)))

end Topology.CWComplex.Characteristic
